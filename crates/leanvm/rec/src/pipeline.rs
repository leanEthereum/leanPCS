// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The pipeline proves a prepared guest execution with U, checks U inside M and proves M's recorded verifier inside
//! π2. Each recursive proof supplies three openings.
//!
//! [`Pipeline::new`] prepares both setups and the witness plan for one program and each run up to a capacity.
//! [`Pipeline::prove`] replays M's stream on a separate thread while M opens its commitments. [`Pipeline::new_proving`]
//! proves U and M while π2's setup is made.

use std::path::Path;
use std::sync::{Arc, Mutex, mpsc};
use std::time::Instant;
use std::{env, fs, io, thread};

use dispatch::TieredProver;
use isa::Program;
use tracing::{Subscriber, span::Id};
use tracing_subscriber::layer::{Context, Layer, SubscriberExt};
use tracing_subscriber::registry::LookupSpan;

use leanvm_middle::circuit::Cell;
use leanvm_middle::prover::tables::Tables;
use leanvm_middle::prover::{Memory, Phases};
use leanvm_middle::setup::Setup as MiddleSetup;
use leanvm_middle::verifier as middle;
use leanvm_statement::field::E;
use leanvm_statement::transcript::Iv;
use leanvm_verifier::layout::table_log_heights;
use leanvm_verifier::{Bytecode, E as StockElement, VerifierError};
use leanvm_verifier_circuit::{Range, Shape, circuit, witness};
use pcs_claim::lean_pcs::{PcsClaim, Proof, Root as Hash, verify_claim};
use primitives::field::F64;

use crate::circuit::compile::{Inputs, pi2};
use crate::circuit::layout::Stats;
use crate::circuit::plan::WitnessPlan;
use crate::circuit::spec::{CallWord, PublicInputs};
use crate::guest::{self, Witness};
use crate::inner::Recording;
use crate::pi2::adapt;
use crate::pi2::circuit::Circuit;
use crate::pi2::contract::{self, Instance};
use crate::pi2::prover::{self, Openings, Setup, open, prove};
use crate::pi2::verifier::{Reduced, Spec};

/// The capacity of the deployment is the largest stack log of a run that it proves.
pub const CAPACITY: usize = leanvm_verifier::MAX_STACKED_LOG;

/// How the pipeline proves.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// π2's rows: `compile::LOG_WIDTH` (D8t's rows of 8) or `compile::S32_LOG_WIDTH` (S32's rows of 32, with the
    /// block fold).
    pub log_width: u8,
    /// The fast provers (the first commitments' codewords kept for their openings, π2's `Q` stack kept between
    /// proofs) rather than the low-memory ones (`docs/prover.md`).
    pub fast: bool,
    /// The low-memory provers can map their large tables into temporary files.
    pub files: bool,
}

impl From<Options> for Memory {
    fn from(options: Options) -> Self {
        match (options.fast, options.files) {
            (true, true) => panic!("fast and file-backed proving are mutually exclusive"),
            (true, false) => Memory::Fast,
            (false, false) => Memory::Low,
            (false, true) => Memory::Files,
        }
    }
}

/// A prepared guest includes the program, execution witness and public input.
pub struct Guest {
    pub program: Program,
    witness: Witness,
    input: [StockElement; 2],
    class: guest::Class,
}

impl Guest {
    pub fn load(file: &Path) -> io::Result<Self> {
        let (program, witness, input, class) = guest::read(&fs::read_to_string(file)?).map_err(io::Error::other)?;
        if input.iter().any(|word| word.c2 != 0) {
            return Err(io::Error::other("a public input word of two limbs"));
        }
        Ok(Self {
            program: Program::from(program),
            witness,
            input,
            class,
        })
    }

    /// The class of the prepared run: its stock rate and the sizes of its execution.
    pub fn class(&self) -> Shape {
        let (log_inv_rate, log_memory, rows) = self.class;
        Shape {
            log_memory,
            table_log_heights: table_log_heights(&rows),
            log_inv_rate,
        }
    }

    /// Each public input word supplies two little-endian limbs.
    fn public(&self) -> [u8; 32] {
        let limbs = self.input.map(|word| {
            assert_eq!(word.c2, 0, "a public input word of two limbs");
            [word.c0, word.c1]
        });
        let mut bytes = [0u8; 32];
        for (chunk, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(limbs.as_flattened()) {
            *chunk = limb.to_le_bytes();
        }
        bytes
    }
}

/// Records the start and elapsed time of the stock prover's execution span.
#[derive(Clone, Default)]
struct Execution(Arc<Mutex<(Option<Instant>, f64)>>);

impl<S: Subscriber + for<'a> LookupSpan<'a>> Layer<S> for Execution {
    fn on_enter(&self, id: &Id, context: Context<'_, S>) {
        if context.span(id).is_some_and(|span| span.name() == "Execute program") {
            self.0.lock().expect("the execution's time").0 = Some(Instant::now());
        }
    }

    fn on_exit(&self, id: &Id, context: Context<'_, S>) {
        if context.span(id).is_some_and(|span| span.name() == "Execute program") {
            let mut time = self.0.lock().expect("the execution's time");
            time.1 += time.0.take().expect("entered").elapsed().as_secs_f64();
        }
    }
}

/// The classes that the stock verifier admits for `program` with a stack log at most `capacity`.
fn capacity_range(program: &Program, capacity: usize) -> io::Result<Range> {
    if program.stacked_bytecode().len() > 1 << 31 {
        return Err(io::Error::other("a program of at most 2^27 instructions"));
    }
    Range::capacity(program.bytecode(), capacity)
        .map_err(|e| io::Error::other(format!("the capacity {capacity}: {e:?}")))
}

/// The class of the prepared run of `bytecode`'s program, if the stock verifier admits it with a stack log at most
/// `range`'s capacity.
fn class_in(bytecode: &Bytecode, range: &Range, guest: &Guest) -> io::Result<Shape> {
    if bytecode.fiat_shamir_iv() != guest.program.bytecode().fiat_shamir_iv() {
        return Err(io::Error::other("a guest of another program than the deployment's"));
    }
    let class = guest.class();
    let layout = class
        .layout(bytecode)
        .map_err(|e| io::Error::other(format!("the run's class {class:?}: {e:?}")))?;
    if layout.stack_log > range.capacity {
        return Err(io::Error::other(format!(
            "the run's class {class:?} has stack log {}, above the capacity {}",
            layout.stack_log, range.capacity
        )));
    }
    assert!(range.has(&class), "a class within the capacity is in the range");
    Ok(class)
}

/// Proves the prepared run at the rate of its class and checks that the proof has that class.
fn prove_stock(class: &Shape, memory: Memory, guest: &Guest) -> io::Result<(Vec<u8>, f64)> {
    TieredProver::set_memory(if memory == Memory::Fast {
        dispatch::Memory::Full
    } else {
        dispatch::Memory::Low
    });
    let execution = Execution::default();
    let subscriber = tracing_subscriber::registry().with(execution.clone());
    let (proof, stats) = tracing::subscriber::with_default(subscriber, || {
        TieredProver::prove(&guest.program, &guest.witness, guest.input, class.log_inv_rate as usize)
    })
    .map_err(|e| io::Error::other(format!("the guest's execution: {e:?}")))?;
    let proved = Shape {
        log_memory: u64::from(stats.memory_used.next_power_of_two().ilog2()),
        table_log_heights: table_log_heights(&stats.table_heights.map(|n| n as u64)),
        log_inv_rate: class.log_inv_rate,
    };
    if &proved != class {
        return Err(io::Error::other(format!(
            "the prepared run has the class {class:?}, its execution {proved:?}"
        )));
    }
    let seconds = execution.0.lock().expect("the execution's time").1;
    Ok((proof, seconds))
}

/// U, the stock prover's proof of the prepared run, with its laps.
fn stock(
    class: &Shape,
    memory: Memory,
    guest: &Guest,
    mark: &(dyn Fn(&'static str) + Sync),
) -> io::Result<(Vec<u8>, Laps)> {
    let started = Instant::now();
    let (u, execution) = prove_stock(class, memory, guest)?;
    let stock = started.elapsed().as_secs_f64();
    mark("U");
    let laps = Laps {
        stock,
        execution,
        ..Laps::default()
    };
    Ok((u, laps))
}

/// M's witness tables from the circuit's `cells` on U for `public`, with `release` returning the freed pages before M
/// allocates, and the seconds they take.
fn middle_tables(
    bytecode: &Bytecode,
    range: &Range,
    cells: &[Cell],
    middle: &MiddleSetup,
    public: &[u8; 32],
    u: Vec<u8>,
    release: bool,
    mark: &(dyn Fn(&'static str) + Sync),
) -> Result<(Tables, f64), VerifierError> {
    let clock = Instant::now();
    let witness = witness(bytecode, range, public, &u, cells)?;
    drop(u);
    let tables = Tables::new(middle, &witness);
    drop(witness);
    if release {
        prover_alloc::release();
    }
    let seconds = clock.elapsed().as_secs_f64();
    mark("M's circuit and witness");
    Ok((tables, seconds))
}

/// Times the setup phases in seconds. The π2 total includes the time to build its circuit and witness plan.
#[derive(Clone, Copy, Debug)]
pub struct SetupTimes {
    pub middle: f64,
    pub pi2: f64,
    pub planned: f64,
}

/// The deployment of one program: both setups for each run up to the capacity of `range`.
pub struct Pipeline {
    bytecode: Bytecode,
    pub range: Range,
    pub middle: MiddleSetup,
    /// The recorded cell of each word of M's witness.
    cells: Vec<Cell>,
    recorded: Recording,
    pub pi2: Pi2Setup,
    /// Describes π2's row width, capacity, used positions and hashed claims.
    pub described: String,
    pub times: SetupTimes,
}

/// One proof's steps, in seconds.
#[derive(Clone, Copy, Debug, Default)]
pub struct Laps {
    /// U, the stock prover's proof, with its execution (`execution`).
    pub stock: f64,
    pub execution: f64,
    /// M's circuit and its witness, from U.
    pub circuit: f64,
    /// M's proof to its stream.
    pub middle: f64,
    /// M's openings (π2's witness replayed meanwhile, `replayed`).
    pub middle_openings: f64,
    pub replayed: f64,
    pub proving: f64,
    pub opening: f64,
    pub total: f64,
}

/// A proof pass contains both recursive proofs and their prover timings.
pub struct Pass {
    pub public: [u8; 32],
    pub middle: middle::Proof,
    pub middle_phases: Phases,
    /// π2's witness, if [`Pipeline::prove`] was asked to keep it (otherwise freed after π2's proof).
    pub witness: Option<Vec<F64>>,
    pub public2: PublicInputs,
    pub stream2: Vec<u8>,
    pub reduced: Reduced<E>,
    pub roots2: [Hash; 2],
    pub openings: Openings,
    /// π2's prover's phases.
    pub pi2_timings: Vec<(&'static str, f64)>,
    pub laps: Laps,
}

/// Stores the streams and openings for comparison between proof runs. The π2 openings use their debug encoding.
#[derive(PartialEq, Eq)]
pub struct Proofs {
    pub middle_stream: Vec<u8>,
    pub middle_openings: Vec<u8>,
    pub pi2_stream: Vec<u8>,
    pub pi2_openings: Vec<u8>,
}

/// The Keccak-256 of `bytes`, in hex.
fn hex(bytes: &[u8]) -> String {
    primitives::hash::hash(bytes)
        .iter()
        .map(|x| format!("{x:02x}"))
        .collect()
}

impl Proofs {
    /// The Keccak-256s of the four, in hex: the proofs' fingerprints (the provers are deterministic).
    pub fn prints(&self) -> [(&'static str, String); 4] {
        [
            ("M stream", hex(&self.middle_stream)),
            ("M openings", hex(&self.middle_openings)),
            ("pi2 stream", hex(&self.pi2_stream)),
            ("pi2 openings", hex(&self.pi2_openings)),
        ]
    }
}

impl Pass {
    pub fn proofs(&self) -> Proofs {
        Proofs {
            middle_stream: self.middle.stream.clone(),
            middle_openings: self.middle.openings.concat(),
            pi2_stream: self.stream2.clone(),
            pi2_openings: format!("{:?}", self.openings.proofs).into_bytes(),
        }
    }
}

/// The reusable π2 setup for one recorded inner verifier and row width.
pub struct Pi2Setup {
    pub plan: WitnessPlan,
    pub circuit: Circuit,
    pub spec: Spec,
    pub setup: Setup,
    pub stats: Stats,
    pub permutations: usize,
    iv: Iv,
    inner_iv: Iv,
    calls: Vec<Vec<CallWord>>,
    digest: [u8; 32],
}

impl Pi2Setup {
    pub fn instance(&self) -> Instance<'_> {
        Instance::new(
            &self.circuit,
            &self.spec,
            self.setup.root(),
            &self.inner_iv,
            &self.calls,
        )
    }

    /// Compiles the verifier on a zero stream and commits its wiring.
    fn compile(recorded: &Recording, log_width: u8, memory: Memory) -> io::Result<(Self, String, f64)> {
        let started = Instant::now();
        let stream = vec![0; recorded.stream_len];
        let inputs = Inputs {
            public: [0; 32],
            stream: &stream,
        };
        let (compiled, plan) = WitnessPlan::compile(recorded, &inputs, log_width);
        let planned = started.elapsed().as_secs_f64();
        let circuit = adapt::adapt(&compiled.finished.circuit);
        let spec = Spec::of(&circuit);
        let profile = match memory {
            Memory::Fast => prover::Memory::Fast,
            Memory::Low | Memory::Files => prover::Memory::Low,
        };
        let mut setup = Setup::with_memory(&circuit, profile);
        if memory == Memory::Files {
            setup.map_files(&env::temp_dir())?;
            pcs_claim::lean_pcs::hold_one_coset(true);
        }
        let digest = circuit.digest();
        let iv = prover::iv(&compiled.inner_iv, &digest, &setup.root(), circuit.log_n);
        let described = format!(
            "π2's circuit: rows of {}, 2^{} positions ({} used), inner claims hashed {:?}",
            1 << log_width,
            compiled.finished.stats.log_n,
            compiled.finished.stats.positions_used,
            compiled.finished.circuit.hashed
        );
        Ok((
            Self {
                plan,
                circuit,
                spec,
                setup,
                iv,
                inner_iv: compiled.inner_iv,
                stats: compiled.finished.stats,
                permutations: compiled.permutations,
                calls: compiled.finished.circuit.calls,
                digest,
            },
            described,
            planned,
        ))
    }
}

impl Pipeline {
    /// Prepares both setups of `program` for each run with a stack log at most `capacity`. Run it on a thread with a
    /// deep stack.
    pub fn new(program: &Program, capacity: usize, options: Options) -> io::Result<Self> {
        let range = capacity_range(program, capacity)?;
        Self::new_with(program, range, options, |_, _, _| ()).map(|(pipeline, ())| pipeline)
    }

    /// [`Pipeline::new`] and a first proof with the bytes of [`Pipeline::prove`]. U and M's proof run while π2's setup
    /// is made on another thread, for a process that proves once. Run it on a thread with a deep stack.
    pub fn new_proving(guest: &Guest, capacity: usize, options: Options) -> io::Result<(Self, Pass)> {
        let started = Instant::now();
        let mark = &|_| {};
        let range = capacity_range(&guest.program, capacity)?;
        let class = class_in(guest.program.bytecode(), &range, guest)?;
        let (pipeline, proved) =
            Self::new_with(&guest.program, range, options, |range, cells, setup| -> io::Result<_> {
                let files = setup.memory == Memory::Files;
                let public = guest.public();
                let (u, mut laps) = stock(&class, setup.memory, guest, mark)?;
                let (tables, circuit) =
                    middle_tables(guest.program.bytecode(), range, cells, setup, &public, u, files, mark)
                        .expect("U of a class of the range");
                laps.circuit = circuit;
                let clock = Instant::now();
                let middle =
                    leanvm_middle::prover::prove(setup, tables, |_| laps.middle = clock.elapsed().as_secs_f64());
                laps.middle_openings = clock.elapsed().as_secs_f64() - laps.middle;
                Ok((public, middle, laps))
            })?;
        let (public, (proof, phases), mut laps) = proved?;
        let clock = Instant::now();
        let inputs = Inputs {
            public,
            stream: &proof.stream,
        };
        let (witness, public2) = adapt::replay(&pipeline.pi2.plan, &inputs);
        laps.replayed = clock.elapsed().as_secs_f64();
        let pass = pipeline.prove_pi2(started, public, (proof, phases, witness, public2), false, mark, laps);
        Ok((pipeline, pass))
    }

    /// Both setups, with `meanwhile` run on the range, its cells and M's setup on another thread while π2's setup is
    /// made.
    fn new_with<T: Send>(
        program: &Program,
        range: Range,
        options: Options,
        meanwhile: impl FnOnce(&Range, &[Cell], &MiddleSetup) -> T + Send,
    ) -> io::Result<(Self, T)> {
        TieredProver::init();
        let memory = Memory::from(options);
        let started = Instant::now();
        let bytecode = program.bytecode();
        let (circuit, cells) = circuit(bytecode, &range).map_err(|e| io::Error::other(format!("the range: {e:?}")))?;
        let middle = MiddleSetup::new(&circuit, program.stacked_bytecode(), &range.bytes(), memory);
        let recorded = Recording::middle(&middle.layout, middle.iv);
        let middle_secs = started.elapsed().as_secs_f64();
        let (compiled, pi2_secs, other) = thread::scope(|scope| {
            let other = thread::Builder::new()
                .stack_size(1 << 28)
                .spawn_scoped(scope, || meanwhile(&range, &cells, &middle))
                .expect("a thread");
            let started = Instant::now();
            let compiled = Pi2Setup::compile(&recorded, options.log_width, memory);
            let seconds = started.elapsed().as_secs_f64();
            (compiled, seconds, other.join().expect("no panic"))
        });
        let (pi2, described, planned) = compiled?;
        Ok((
            Self {
                bytecode: bytecode.clone(),
                range,
                middle,
                cells,
                recorded,
                described,
                times: SetupTimes {
                    middle: middle_secs,
                    pi2: pi2_secs,
                    planned,
                },
                pi2,
            },
            other,
        ))
    }

    /// Proves the prepared run, if its class is within the capacity.
    pub fn prove_stock(&self, guest: &Guest) -> io::Result<(Vec<u8>, f64)> {
        let class = class_in(&self.bytecode, &self.range, guest)?;
        prove_stock(&class, self.middle.memory, guest)
    }

    /// Proves U, M and π2 if the run's class is within the capacity. Each worker calls `mark` after its steps.
    pub fn prove(&self, guest: &Guest, keep_witness: bool, mark: &(dyn Fn(&'static str) + Sync)) -> io::Result<Pass> {
        let started = Instant::now();
        let class = class_in(&self.bytecode, &self.range, guest)?;
        let (u, laps) = stock(&class, self.middle.memory, guest, mark)?;
        let pass = self.prove_recursive(started, &class, guest.public(), u, keep_witness, mark, laps);
        Ok(pass.expect("U of a class of the range"))
    }

    /// Proves M and π2 on a U made elsewhere, if the stock verifier accepts it for `public` and its class is within the
    /// capacity.
    pub fn prove_from_stock(
        &self,
        public: [u8; 32],
        u: Vec<u8>,
        keep_witness: bool,
        mark: &(dyn Fn(&'static str) + Sync),
    ) -> io::Result<Pass> {
        let started = Instant::now();
        let summary = leanvm_verifier::verify_execution(&self.bytecode, &public, &u)
            .map_err(|e| io::Error::other(format!("U: {e:?}")))?;
        let class = Shape::of(&summary);
        self.prove_recursive(started, &class, public, u, keep_witness, mark, Laps::default())
            .map_err(|e| io::Error::other(format!("U of the class {class:?}: {e:?}")))
    }

    /// M's witness tables from U of `class`, then M's and π2's proofs, with the laps of U.
    fn prove_recursive(
        &self,
        started: Instant,
        class: &Shape,
        public: [u8; 32],
        u: Vec<u8>,
        keep_witness: bool,
        mark: &(dyn Fn(&'static str) + Sync),
        mut laps: Laps,
    ) -> Result<Pass, VerifierError> {
        // When the stock trace reaches the size of π2, return its freed scratch before M and π2 allocate.
        let large_stock_trace = class.log_memory >= self.pi2.circuit.log_n as u64;
        let release = self.pi2.setup.has_files() || (self.middle.memory == Memory::Low && large_stock_trace);
        let (tables, circuit) = middle_tables(
            &self.bytecode,
            &self.range,
            &self.cells,
            &self.middle,
            &public,
            u,
            release,
            mark,
        )?;
        laps.circuit = circuit;
        let middle = self.prove_middle(&public, tables, mark, &mut laps);
        Ok(self.prove_pi2(started, public, middle, keep_witness, mark, laps))
    }

    /// π2's proof and openings, from M's proof with π2's witness and public inputs replayed on its stream.
    fn prove_pi2(
        &self,
        started: Instant,
        public: [u8; 32],
        (middle, middle_phases, witness, public2): (middle::Proof, Phases, Vec<F64>, PublicInputs),
        keep_witness: bool,
        mark: &(dyn Fn(&'static str) + Sync),
        mut laps: Laps,
    ) -> Pass {
        // With files, M's freed pages returned (and π2's before its openings, below).
        if self.pi2.setup.has_files() {
            prover_alloc::release();
        }
        let clock = Instant::now();
        let (public_input, values) = adapt::public_values(&public2);
        let claim = contract::claim_of(&public_input);
        let pi2 = &self.pi2;
        let (c, sp, st, iv) = (&pi2.circuit, &pi2.spec, &pi2.setup, &pi2.iv);
        // Unless kept, the witness is the prover's, which frees it once read.
        let (proved, witness) = tracing::info_span!("π2: proof").in_scope(|| {
            if keep_witness {
                (prove(c, sp, st, iv, &claim, &values, &witness), Some(witness))
            } else {
                (prover::prove_owned(c, sp, st, iv, &claim, &values, witness), None)
            }
        });
        laps.proving = clock.elapsed().as_secs_f64();
        mark("π2's proof");
        let pi2_timings = proved.timings.clone();
        let clock = Instant::now();
        if self.pi2.setup.has_files() {
            prover_alloc::release();
        }
        let stream2 = proved.stream.clone();
        let (reduced, roots2, openings) =
            tracing::info_span!("π2: openings").in_scope(|| open(proved, &self.pi2.setup));
        laps.opening = clock.elapsed().as_secs_f64();
        mark("π2's openings");
        laps.total = started.elapsed().as_secs_f64();
        Pass {
            public,
            middle,
            middle_phases,
            witness,
            public2,
            stream2,
            reduced,
            roots2,
            openings,
            pi2_timings,
            laps,
        }
    }

    /// Replays M's stream on π2's witness plan while M opens its commitments.
    fn prove_middle(
        &self,
        public: &[u8; 32],
        tables: Tables,
        mark: &(dyn Fn(&'static str) + Sync),
        laps: &mut Laps,
    ) -> (middle::Proof, Phases, Vec<F64>, PublicInputs) {
        let clock = Instant::now();
        let (send, receive) = mpsc::channel::<Vec<u8>>();
        thread::scope(|scope| {
            // A prover panic drops the sender before the scope waits for the replay.
            let send = send;
            let replay = scope.spawn(move || {
                let stream = receive.recv().expect("M produces its stream");
                let started = Instant::now();
                let inputs = Inputs {
                    public: *public,
                    stream: &stream,
                };
                let (witness, ports) = adapt::replay(&self.pi2.plan, &inputs);
                let seconds = started.elapsed().as_secs_f64();
                mark("π2's witness replayed");
                (witness, ports, seconds)
            });
            let (proof, phases) = leanvm_middle::prover::prove(&self.middle, tables, |stream| {
                laps.middle = clock.elapsed().as_secs_f64();
                mark("M's proof to its stream");
                send.send(stream.to_vec()).expect("π2 waits");
            });
            laps.middle_openings = clock.elapsed().as_secs_f64() - laps.middle;
            mark("M's openings");
            let (witness, ports, seconds) = replay.join().expect("π2 replays the stream");
            laps.replayed = seconds;
            (proof, phases, witness, ports)
        })
    }

    /// That `pass`'s π2 witness (kept) and public inputs are those of the circuit compiled on its M stream
    /// (`circuit::compile::pi2`), and that circuit the cached one. Run it on a thread with a deep stack.
    pub fn check_replay(&self, pass: &Pass) {
        let inputs = Inputs {
            public: pass.public,
            stream: &pass.middle.stream,
        };
        let compiled = pi2(&self.recorded, &inputs, self.pi2.stats.log_width);
        assert!(
            adapt::adapt(&compiled.finished.circuit).digest() == self.pi2.digest,
            "the circuit is the cached one"
        );
        assert!(
            pass.witness.as_ref().expect("the pass's witness, kept") == &adapt::witness(&compiled.finished.witness)
                && pass.public2 == compiled.public,
            "the replayed witness is the compiler's"
        );
    }

    /// The Keccak-256s of M's IV, which binds M's setup, and of π2's contract, in hex: the deployment's fingerprints.
    pub fn prints(&self) -> [(&'static str, String); 2] {
        let contract =
            contract::compile_verifier(&self.pi2.instance(), &contract::record_verifier(&self.pi2.spec), false);
        [("M setup", hex(&self.middle.iv)), ("pi2 contract", hex(&contract.code))]
    }

    /// The six claims of `pass` in statement order, each with its opening.
    pub fn opened(&self, pass: &Pass) -> Vec<(PcsClaim, Proof)> {
        let layout = &self.middle.layout;
        let inner = middle::claims(layout, &self.middle.iv, &pass.public, &pass.middle.stream).expect("M's stream");
        let pi2 = &self.pi2;
        let claims = prover::claims(pi2.circuit.log_n, &pass.reduced, &pass.roots2, &pi2.setup.root());
        (inner.into_iter().zip(pass.middle.openings.iter().cloned()))
            .chain(claims.into_iter().zip(pass.openings.proofs.iter().cloned()))
            .collect()
    }

    /// The statement π2's contract returns on `pass`'s input (its resolved claim, then π2's transcript) in EIP-8141's
    /// pure context, or `None` if it reverts. Run it on a thread with a deep stack.
    pub fn contract_statement(&self, pass: &Pass) -> Option<[u8; 40]> {
        let (public_input, _) = adapt::public_values(&pass.public2);
        let input = contract::calldata(&contract::claim_of(&public_input), &pass.stream2);
        contract::run(&self.pi2.instance(), &contract::record_verifier(&self.pi2.spec), &input)
    }

    /// The proof frame of `pass` with the statement of its six claims, whether `LEANPCS_VERIFIER` accepts it with the
    /// execution gas it needs, and that gas. Run it on a thread with a deep stack.
    pub fn frame(&self, pass: &Pass) -> (Vec<u8>, bool, u64) {
        let (public_input, _) = adapt::public_values(&pass.public2);
        let input = contract::calldata(&contract::claim_of(&public_input), &pass.stream2);
        let claims: Vec<PcsClaim> = self.opened(pass).into_iter().map(|(claim, _)| claim).collect();
        let data = contract::frame(&input, &pcs_claim::lean_pcs::pcs_statement(&claims));
        let contract = contract::record_verifier(&self.pi2.spec);
        let (accepted, execution) = contract::frame_execution(&self.pi2.instance(), &contract, &data);
        (data, accepted, execution)
    }

    /// Whether each opening of `pass` proves its claim.
    pub fn verify_openings(&self, pass: &Pass) -> Result<(), VerifierError> {
        self.opened(pass)
            .iter()
            .try_for_each(|(claim, opening)| verify_claim(claim, opening))
    }
}
