// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The recursion end to end, from a Keccak VM trace (leanVM 9d50c92a3, `crates/leanvm/univariate/src/prover/
//! dump_keccak`) to π2's proof and openings: π1-rec4's proof (with its three openings), π2's witness (replayed on π1's
//! stream from the circuit's witness plan, `circuit::plan`), π2's proof and its three openings. `tests/pipeline.rs`
//! times it (hosts, Android); `crates/membership/ios_bench` runs it on iOS.
//!
//! [`Pipeline::new`] makes what depends on the program and the shape only (the per-circuit setup): π1's setup
//! commitment (its `F`), π1's recorded verifier, π2's circuit (adapted) and its witness plan, its spec, its setup
//! commitment (`σ`, `κ`) and its IV. [`Pipeline::prove`] is one proof: π2 runs on its own thread from π1's stream on,
//! its witness replayed while π1's openings run, then its proof waits for them (overlapping them was no faster, on x86
//! and on phones: `docs/prover.md`). [`Pipeline::opened`] lists a proof's six
//! claims with their openings, [`Pipeline::contract_statement`] runs π2's contract on it (`examples/recursion_statement.rs`).
//!
//! With `PI2_PIOP=sumcheck` ([`crate::pi2z::from_env`]), π2 is the sumcheck π2 (`crate::pi2z`, `docs/pi2z.md`) on the
//! same circuit: its setup, proof and openings ([`Pi2Setup::Sumcheck`]); the contract is `pi2::contract`'s.

use leanvm_statement::transcript::Iv;
use std::path::Path;
use std::time::Instant;

use leanvm_statement::field::E;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_univariate::Shape;
use leanvm_univariate::contract::{Recorded, record_verifier_with};
use leanvm_univariate::prover::prove::{Config, Proof, Report, prove_streaming_opening};
use leanvm_univariate::prover::setup::SetupCommitment;
use leanvm_univariate::prover::trace::Trace;
use leanvm_verifier::VerifierError;
use pcs_claim::lean_pcs::{PcsClaim, Root as Hash};
use primitives::field::F64;

use crate::circuit::compile::{Compiled, Inputs, pi2};
use crate::circuit::plan::WitnessPlan;
use crate::circuit::spec::{CallWord, PublicInputs};
use crate::pi2::adapt;
use crate::pi2::circuit::Circuit;
use crate::pi2::contract::{self, Instance};
use crate::pi2::one_setup::{self, GSetup, ReducedOne};
use crate::pi2::prover::{self, Openings, Setup, open, prove, verify_openings};
use crate::pi2::verifier::{Reduced, Spec};

/// How the pipeline proves.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// π2's rows: `compile::LOG_WIDTH` (D8t's rows of 8) or `compile::S32_LOG_WIDTH` (S32's rows of 32, with the
    /// block fold).
    pub log_width: u8,
    /// The fast provers (π1's `C1` codeword and π2's `Q` codeword kept for their openings, `Q`'s stack kept between
    /// proofs) rather than the low-memory ones (`docs/prover.md`).
    pub fast: bool,
    /// With the low-memory provers, π2's big tables in files in the system's temporary directory
    /// (`prover::Setup::map_files`: file pages, which iOS does not count and Android can drop; for phones of 4 GB).
    pub files: bool,
    /// A hybrid cut (`crate::side`, docs/pareto.md p2 and p5), or none (the deployed recursion).
    pub cut: Option<crate::side::Cut>,
    /// One setup commitment `G` for π1's `F` and π2's setup (`pi2::one_setup`, `PI2_SETUP=one`): five claims, not six.
    pub one_setup: bool,
}

/// The per-circuit setup's times, in seconds: the trace loaded and placed; π1's setup root and recorded verifier;
/// π2's circuit, witness plan, spec, setup commitment and IV (`pi2`), of which the circuit and plan (`planned`).
#[derive(Clone, Copy, Debug)]
pub struct SetupTimes {
    pub loaded: f64,
    pub pi1: f64,
    pub pi2: f64,
    pub planned: f64,
}

/// π2's setup commitment and what its prover keeps: the quotient π2's (`pi2::prover`) or the sumcheck π2's
/// (`pi2z::prover`).
pub enum Pi2Setup {
    Quotient(Setup),
    Sumcheck(crate::pi2z::prover::Setup),
}

impl Pi2Setup {
    /// π2's own setup commitment's root. **Panics with one setup commitment** ([`Options::one_setup`]: p3, and p6 with
    /// the sumcheck π2): π2's setup is then `G`'s stack, whose commitment is [`Pipeline::g`]'s (`GSetup::root`).
    pub fn root(&self) -> Hash {
        match self {
            Self::Quotient(s) => s.root(),
            Self::Sumcheck(s) => s.root(),
        }
    }

    /// π2's own setup commitment's out-of-domain answer. Panics with one setup commitment, as [`Pi2Setup::root`].
    pub fn ood(&self) -> primitives::field::F192 {
        match self {
            Self::Quotient(s) => s.ood(),
            Self::Sumcheck(s) => s.ood(),
        }
    }

    fn has_files(&self) -> bool {
        matches!(self, Self::Quotient(s) if s.has_files())
    }
}

/// The per-circuit setup, and the trace it proves.
pub struct Pipeline {
    pub trace: Trace,
    pub shape: Shape,
    /// π1's public input.
    pub public: [u8; 32],
    pub options: Options,
    pub recorded: Recorded,
    pi1_f: SetupCommitment,
    config: Config,
    plan: WitnessPlan,
    pub circuit: Circuit,
    spec: Spec,
    pub setup: Pi2Setup,
    /// With [`Options::one_setup`], `G` (`F`'s stack and `σ`'s, committed once).
    pub g: Option<GSetup>,
    iv: Iv,
    /// π1's contract IV and its calls, which π2's contract is built from (`contract::Instance`).
    pi1_iv: Iv,
    calls: Vec<Vec<CallWord>>,
    /// The adapted circuit's digest.
    pub digest: [u8; 32],
    /// π2's circuit: its rows, positions, the positions used and π1's claims it hashes.
    pub described: String,
    pub times: SetupTimes,
    /// The hybrid cut's plan, if any.
    pub cut: Option<crate::side::CutPlan>,
}

/// One proof's times, in seconds from its start (`streamed`, `pi1_done`, `total`) or of π2's steps.
#[derive(Clone, Copy, Debug)]
pub struct Laps {
    /// π1-rec4's proof to its stream.
    pub streamed: f64,
    /// π1-rec4 done: its openings too (π2's witness replayed meanwhile).
    pub pi1_done: f64,
    pub replayed: f64,
    pub proving: f64,
    pub opening: f64,
    pub total: f64,
}

/// One proof: π1-rec4's, with its prover's report, and π2's stream, claims and openings.
pub struct Pass {
    pub pi1: Proof,
    pub report: Report,
    /// π2's witness, if [`Pipeline::prove`] was asked to keep it (otherwise freed after π2's proof).
    pub witness: Option<Vec<F64>>,
    pub public2: PublicInputs,
    pub stream2: Vec<u8>,
    pub reduced: Reduced<E>,
    /// With [`Options::one_setup`], the verifier's reduction with `G`'s claim.
    pub one: Option<ReducedOne<E>>,
    pub roots2: [Hash; 2],
    /// π2's openings: `W`'s, the setup's, `Q`'s; with [`Options::one_setup`], `G`'s, `W`'s, `Q`'s.
    pub openings: Openings,
    /// π2's prover's phases.
    pub pi2_timings: Vec<(&'static str, f64)>,
    pub laps: Laps,
}

/// A proof's bytes, to compare passes: π1's stream and openings, π2's stream and openings (the openings as their
/// `Debug` text).
#[derive(PartialEq, Eq)]
pub struct Proofs {
    pub pi1_stream: Vec<u8>,
    pub pi1_openings: Vec<u8>,
    pub pi2_stream: Vec<u8>,
    pub pi2_openings: Vec<u8>,
}

impl Proofs {
    /// The Keccak-256s of the four, in hex: the proofs' fingerprints (the provers are deterministic).
    pub fn prints(&self) -> [(&'static str, String); 4] {
        let hex = |b: &[u8]| -> String { primitives::hash::hash(b).iter().map(|x| format!("{x:02x}")).collect() };
        [
            ("pi1 stream", hex(&self.pi1_stream)),
            ("pi1 openings", hex(&self.pi1_openings)),
            ("pi2 stream", hex(&self.pi2_stream)),
            ("pi2 openings", hex(&self.pi2_openings)),
        ]
    }
}

impl Pass {
    pub fn proofs(&self) -> Proofs {
        Proofs {
            pi1_stream: self.pi1.stream.clone(),
            pi1_openings: format!("{:?}", self.pi1.openings.iter().map(|o| &o.proof).collect::<Vec<_>>()).into_bytes(),
            pi2_stream: self.stream2.clone(),
            pi2_openings: format!("{:?}", self.openings.proofs).into_bytes(),
        }
    }
}

/// π1's side of the per-circuit setup: the trace placed, π1's setup commitment (its `F`) and its recorded verifier.
struct Pi1Side {
    trace: Trace,
    shape: Shape,
    public: [u8; 32],
    pi1_f: SetupCommitment,
    config: Config,
    recorded: Recorded,
    /// Seconds: the trace loaded and placed; the rest.
    loaded: f64,
    secs: f64,
}

impl Pi1Side {
    fn new(dir: &Path, options: Options) -> std::io::Result<Self> {
        let started = Instant::now();
        let mut trace = Trace::load(dir)?;
        trace.place();
        let loaded = started.elapsed().as_secs_f64();
        let started = Instant::now();
        let shape = trace.shape();
        // π1's setup commitment `F`, made once (its root the contract's), for every proof's opening of it.
        let pi1_f = SetupCommitment::new(&shape, &leanvm_univariate::prover::columns::setup_polys(&trace));
        let roots = pi1_f.roots();
        let config = Config {
            variant: crate::PI1,
            low_memory: !options.fast,
            check: false,
            garbage: false,
            roots,
        };
        let recorded = record_verifier_with(&shape, crate::PI1, &roots);
        let secs = started.elapsed().as_secs_f64();
        let public = trace.public_input();
        Ok(Self {
            trace,
            shape,
            public,
            pi1_f,
            config,
            recorded,
            loaded,
            secs,
        })
    }

    fn prove(&self, open_setup: bool, on_stream: impl FnOnce(&[u8])) -> (Proof, Report) {
        prove1(&self.trace, self.config, &self.pi1_f, open_setup, on_stream)
    }
}

/// π1-rec4's proof with its openings (`F`'s if `open_setup`); `on_stream` is called with its stream, before the
/// openings.
fn prove1(
    trace: &Trace,
    config: Config,
    pi1_f: &SetupCommitment,
    open_setup: bool,
    on_stream: impl FnOnce(&[u8]),
) -> (Proof, Report) {
    tracing::info_span!("π1-rec4").in_scope(|| {
        prove_streaming_opening(
            trace,
            trace.keccak_flock(),
            &PROGRAM_IV,
            config,
            Some(pi1_f),
            open_setup,
            on_stream,
        )
        .expect("π1's proof")
    })
}

/// π2's side of the per-circuit setup: its circuit (adapted) and witness plan, its spec, its setup commitment and IV.
struct Pi2Side {
    plan: WitnessPlan,
    circuit: Circuit,
    spec: Spec,
    setup: Pi2Setup,
    g: Option<GSetup>,
    iv: Iv,
    pi1_iv: Iv,
    calls: Vec<Vec<CallWord>>,
    digest: [u8; 32],
    described: String,
    /// Seconds: all of it; the circuit and plan.
    secs: f64,
    planned: f64,
    cut: Option<crate::side::CutPlan>,
}

/// What π2's setup makes of the compiled circuit, its witness plan apart: the adapted circuit, its spec, the setup
/// commitment, the circuit's digest, the IV, and with one setup commitment `G`.
type Made = (Circuit, Spec, Pi2Setup, [u8; 32], Iv, Option<GSetup>);

impl Pi2Side {
    /// `overlapped`: the witness plan made while the rest is made of the compiled circuit (its adapted form, spec,
    /// setup commitment and IV), on two threads; the same setup.
    fn new(
        recorded: &Recorded,
        public: [u8; 32],
        options: Options,
        overlapped: bool,
        pi1_f: &SetupCommitment,
    ) -> std::io::Result<Self> {
        // π2's circuit and its witness plan depend on π1's verifier only: compiled on a zero stream.
        let started = Instant::now();
        let cut = options
            .cut
            .map(|c| crate::circuit::compile::cut_plan(recorded, &PROGRAM_IV, c));
        let zeros = vec![0u8; cut.as_ref().map_or(recorded.stream_len, |c| c.stream_len)];
        let inputs = Inputs {
            program_iv: PROGRAM_IV,
            public,
            stream: &zeros,
        };
        // What the setup makes of the compiled circuit, its witness plan apart.
        let rest = |compiled: &Compiled| -> std::io::Result<Made> {
            let circuit = adapt::adapt(&compiled.finished.circuit);
            if crate::pi2z::from_env() {
                let spec = Spec::of(&circuit).with_sumcheck(&circuit);
                let digest = circuit.digest();
                if options.one_setup {
                    // p6: `G` is `F`'s stack and σ's table (not committed alone), as p3's with the quotient π2.
                    assert_eq!(
                        compiled.finished.circuit.hashed,
                        [0, 1],
                        "F's claim (π1's third) is the encoded one"
                    );
                    let mut setup = crate::pi2z::prover::Setup::uncommitted(&circuit);
                    let roots = pi1_f.roots();
                    let g = GSetup::new(roots.f, roots.f_ood.into(), &pi1_f.stack.words, &mut setup);
                    let iv = one_setup::iv(&compiled.pi1_iv, &digest, &g.root(), g.ood(), circuit.log_n);
                    return Ok((circuit, spec, Pi2Setup::Sumcheck(setup), digest, iv, Some(g)));
                }
                let setup = crate::pi2z::prover::Setup::new(&circuit);
                let iv = prover::iv(&compiled.pi1_iv, &digest, &setup.root(), setup.ood(), circuit.log_n);
                return Ok((circuit, spec, Pi2Setup::Sumcheck(setup), digest, iv, None));
            }
            let spec = Spec::of(&circuit);
            let memory = if options.fast {
                prover::Memory::Fast
            } else {
                prover::Memory::Low
            };
            // With one setup commitment, `σ` not committed alone: `G` (`F`'s stack and `σ`'s) holds its words.
            let (mut setup, g) = if options.one_setup {
                assert_eq!(
                    compiled.finished.circuit.hashed,
                    [0, 1],
                    "F's claim (π1's third) is the encoded one"
                );
                let mut setup = Setup::uncommitted(&circuit, memory);
                let roots = pi1_f.roots();
                let g = GSetup::new(roots.f, roots.f_ood.into(), &pi1_f.stack.words, &mut setup);
                (setup, Some(g))
            } else {
                (Setup::with_memory(&circuit, memory), None)
            };
            if options.files && !options.fast {
                setup.map_files(&std::env::temp_dir())?;
                // The openings' deeper commitments a coset at a time (process-wide).
                pcs_claim::lean_pcs::hold_one_coset(true);
            }
            let digest = circuit.digest();
            if let Some(g) = g {
                let iv = one_setup::iv(&compiled.pi1_iv, &digest, &g.root(), g.ood(), circuit.log_n);
                return Ok((circuit, spec, Pi2Setup::Quotient(setup), digest, iv, Some(g)));
            }
            let iv = prover::iv(&compiled.pi1_iv, &digest, &setup.root(), setup.ood(), circuit.log_n);
            Ok((circuit, spec, Pi2Setup::Quotient(setup), digest, iv, None))
        };
        let hashed = options.one_setup.then_some(&one_setup::HASHED[..]);
        let (compiled, plan, planned, rest) = if overlapped {
            let (compiled, plan, rest) =
                WitnessPlan::compile_variant_with(recorded, &inputs, hashed, cut.as_ref(), options.log_width, rest);
            (compiled, plan, started.elapsed().as_secs_f64(), rest)
        } else {
            let (compiled, plan, ()) =
                WitnessPlan::compile_variant_with(recorded, &inputs, hashed, cut.as_ref(), options.log_width, |_| ());
            let planned = started.elapsed().as_secs_f64();
            let rest = rest(&compiled);
            (compiled, plan, planned, rest)
        };
        let (circuit, spec, setup, digest, iv, g) = rest?;
        let described = format!(
            "π2's circuit{}: rows of {}, 2^{} positions ({} used), π1's claims hashed {:?}",
            cut.as_ref().map_or(String::new(), |c| format!(" ({})", c.cut.name())),
            1 << options.log_width,
            compiled.finished.stats.log_n,
            compiled.finished.stats.positions_used,
            compiled.finished.circuit.hashed
        );
        let secs = started.elapsed().as_secs_f64();
        Ok(Self {
            plan,
            circuit,
            spec,
            setup,
            g,
            iv,
            pi1_iv: compiled.pi1_iv,
            calls: compiled.finished.circuit.calls,
            digest,
            described,
            secs,
            planned,
            cut,
        })
    }
}

/// π2's part of a proof ([`Pipeline::prove2`]); `laps`: its witness replayed, its proof, its openings, in seconds.
struct Out2 {
    witness: Option<Vec<F64>>,
    public2: PublicInputs,
    stream2: Vec<u8>,
    reduced: Reduced<E>,
    one: Option<ReducedOne<E>>,
    roots2: [Hash; 2],
    openings: Openings,
    timings: Vec<(&'static str, f64)>,
    laps: [f64; 3],
}

impl Pass {
    fn of(proof: Proof, report: Report, out2: Out2, streamed: f64, pi1_done: f64, total: f64) -> Self {
        let [replayed, proving, opening] = out2.laps;
        Self {
            pi1: proof,
            report,
            witness: out2.witness,
            public2: out2.public2,
            stream2: out2.stream2,
            reduced: out2.reduced,
            one: out2.one,
            roots2: out2.roots2,
            openings: out2.openings,
            pi2_timings: out2.timings,
            laps: Laps {
                streamed,
                pi1_done,
                replayed,
                proving,
                opening,
                total,
            },
        }
    }
}

impl Pipeline {
    /// The per-circuit setup for the trace in `dir` (its rows placed). The recorder and the compiler recurse deeply:
    /// run it on a thread with a deep stack.
    pub fn new(dir: &Path, options: Options) -> std::io::Result<Self> {
        let pi1 = Pi1Side::new(dir, options)?;
        let pi2 = Pi2Side::new(&pi1.recorded, pi1.public, options, false, &pi1.pi1_f)?;
        Ok(Self::of(pi1, pi2, options))
    }

    /// [`Pipeline::new`] and a first proof ([`Pipeline::prove`]'s, the same bytes), overlapped: π1's proof runs on
    /// its own thread while π2's per-circuit setup is made (one thread's work for most of it: the compiler, then
    /// the witness plan while the setup commitment is made on another thread), and π2's proof follows on the calling
    /// thread. For a process that proves once: a warm proof
    /// waits for nothing of the setup. The pass's lap times are from π1's start; `total` includes the wait for π2's
    /// setup. The recorder and the compiler recurse deeply: run it on a thread with a deep stack.
    pub fn new_proving(
        dir: &Path,
        options: Options,
        keep_witness: bool,
        mark: &(dyn Fn(&'static str) + Sync),
    ) -> std::io::Result<(Self, Pass)> {
        let pi1 = Pi1Side::new(dir, options)?;
        let started = Instant::now();
        let (pi2, first) = std::thread::scope(|s| {
            let prover1 = std::thread::Builder::new()
                .stack_size(1 << 28)
                .spawn_scoped(s, || {
                    let mut streamed = (0.0, Vec::new());
                    let (proof, report) = pi1.prove(!options.one_setup, |stream| {
                        streamed = (started.elapsed().as_secs_f64(), stream.to_vec());
                        mark("π1's proof to its stream");
                    });
                    let pi1_done = started.elapsed().as_secs_f64();
                    mark("π1's openings");
                    (proof, report, streamed, pi1_done)
                })
                .expect("a thread");
            let pi2 = Pi2Side::new(&pi1.recorded, pi1.public, options, true, &pi1.pi1_f);
            (pi2, prover1.join().expect("π1's proof"))
        });
        let (proof, report, (streamed, stream), pi1_done) = first;
        let pipeline = Self::of(pi1, pi2?, options);
        let out2 = pipeline.prove2(&stream, || (), keep_witness, mark);
        let total = started.elapsed().as_secs_f64();
        Ok((pipeline, Pass::of(proof, report, out2, streamed, pi1_done, total)))
    }

    fn of(pi1: Pi1Side, pi2: Pi2Side, options: Options) -> Self {
        Self {
            trace: pi1.trace,
            shape: pi1.shape,
            public: pi1.public,
            options,
            recorded: pi1.recorded,
            pi1_f: pi1.pi1_f,
            config: pi1.config,
            plan: pi2.plan,
            circuit: pi2.circuit,
            spec: pi2.spec,
            setup: pi2.setup,
            g: pi2.g,
            iv: pi2.iv,
            pi1_iv: pi2.pi1_iv,
            calls: pi2.calls,
            digest: pi2.digest,
            described: pi2.described,
            cut: pi2.cut,
            times: SetupTimes {
                loaded: pi1.loaded,
                pi1: pi1.secs,
                pi2: pi2.secs,
                planned: pi2.planned,
            },
        }
    }

    /// One proof. `mark` is called at each step's end (on π1's thread or π2's): "π1's proof to its stream", "π2's
    /// witness replayed", "π1's openings", "π2's proof", "π2's openings". π2's witness is kept if `keep_witness`.
    pub fn prove(&self, keep_witness: bool, mark: &(dyn Fn(&'static str) + Sync)) -> Pass {
        let started = Instant::now();
        let (stream_tx, stream_rx) = std::sync::mpsc::channel::<Vec<u8>>();
        let (done_tx, done_rx) = std::sync::mpsc::channel::<()>();
        let (proof, report, streamed, pi1_done, out2) = std::thread::scope(|s| {
            // The senders moved in here, so that a failure of π1's proof drops them as it unwinds: π2's thread then
            // fails on its `recv` instead of waiting forever, and the scope's join reports both.
            let (stream_tx, done_tx) = (stream_tx, done_tx);
            let prover2 = s.spawn(move || {
                let stream = stream_rx.recv().expect("π1's stream: π1's proof failed before it");
                // π2's proof waits for π1's openings.
                let wait = || {
                    done_rx
                        .recv()
                        .expect("π1's openings: π1's proof failed after its stream")
                };
                self.prove2(&stream, wait, keep_witness, mark)
            });
            let mut streamed = 0.0;
            let (proof, report) = prove1(&self.trace, self.config, &self.pi1_f, self.g.is_none(), |stream| {
                streamed = started.elapsed().as_secs_f64();
                mark("π1's proof to its stream");
                stream_tx.send(stream.to_vec()).expect("π2 waits")
            });
            let pi1_done = started.elapsed().as_secs_f64();
            mark("π1's openings");
            // π2 may have failed: its `join` says so.
            let _ = done_tx.send(());
            (proof, report, streamed, pi1_done, prover2.join().expect("no panic"))
        });
        let total = started.elapsed().as_secs_f64();
        Pass::of(proof, report, out2, streamed, pi1_done, total)
    }

    /// π2's proof on π1's `stream`, not opened (its stacks kept, for the tests' evaluations): its witness replayed, its
    /// proof, and with one setup commitment the line ([`one_setup::extend`]).
    pub fn prove_pi2(&self, stream: &[u8]) -> (crate::pi2::prover::Proved, Option<ReducedOne<E>>) {
        let (witness, public2) = adapt::replay(
            &self.plan,
            &Inputs {
                program_iv: PROGRAM_IV,
                public: self.public,
                stream,
            },
        );
        let (public_input, values) = adapt::public_values(&public2);
        let claim = crate::pi2::contract::claim_of(&public_input);
        let Pi2Setup::Quotient(setup) = &self.setup else {
            panic!("the quotient π2's proof (p3)")
        };
        let proved = prove(
            &self.circuit,
            &self.spec,
            setup,
            &self.iv,
            &claim,
            &values,
            &witness,
        );
        match &self.g {
            None => (proved, None),
            Some(g) => {
                let inst = one_setup::Instance::with_iv(&self.spec, g, self.iv, &self.calls);
                let (proved, one) = one_setup::extend(proved, &inst, g, setup);
                (proved, Some(one))
            }
        }
    }

    /// The quotient π2's setup (`pi2::prover::Setup`; with one setup commitment its stack is `G`'s words). Panics for
    /// the sumcheck π2's.
    pub fn quotient_setup(&self) -> &Setup {
        match &self.setup {
            Pi2Setup::Quotient(setup) => setup,
            Pi2Setup::Sumcheck(_) => panic!("the quotient π2's setup"),
        }
    }

    /// The sumcheck π2's setup (`pi2z::prover::Setup`; with one setup commitment its stack is `G`'s words). Panics for
    /// the quotient π2's.
    pub fn sumcheck_setup(&self) -> &crate::pi2z::prover::Setup {
        match &self.setup {
            Pi2Setup::Sumcheck(setup) => setup,
            Pi2Setup::Quotient(_) => panic!("the sumcheck π2's setup"),
        }
    }

    /// The sumcheck π2's proof (`crate::pi2z`) on π1's `stream`, not opened (its tables kept, for the tests'
    /// evaluations), with one setup commitment the line on `G` ending it (p6).
    pub fn prove_pi2z(&self, stream: &[u8]) -> crate::pi2z::prover::Proved {
        let (witness, public2) = adapt::replay(
            &self.plan,
            &Inputs {
                program_iv: PROGRAM_IV,
                public: self.public,
                stream,
            },
        );
        let (public_input, values) = adapt::public_values(&public2);
        let claim = crate::pi2::contract::claim_of(&public_input);
        let line = self.g.as_ref().map(|g| (g, &self.calls[0][..]));
        crate::pi2z::prover::prove_line(
            &self.circuit,
            &self.spec,
            self.sumcheck_setup(),
            &self.iv,
            &claim,
            &values,
            &witness,
            true,
            line,
        )
    }

    /// With one setup commitment, the contract's instance (its IV the pipeline's).
    pub fn one_setup_instance(&self) -> Option<one_setup::Instance<'_>> {
        self.g
            .as_ref()
            .map(|g| one_setup::Instance::with_iv(&self.spec, g, self.iv, &self.calls))
    }

    /// π2's part of a proof, on π1's `stream`: its witness replayed, then, after `wait` (for π1's openings), its proof
    /// and its openings.
    fn prove2(
        &self,
        stream: &[u8],
        wait: impl FnOnce(),
        keep_witness: bool,
        mark: &(dyn Fn(&'static str) + Sync),
    ) -> Out2 {
        let clock = Instant::now();
        let stream = &self.pi2_stream(stream);
        let (witness, public2) = adapt::replay(
            &self.plan,
            &Inputs {
                program_iv: PROGRAM_IV,
                public: self.public,
                stream,
            },
        );
        let (public_input, values) = self.public_values(&public2);
        let replayed = clock.elapsed().as_secs_f64();
        mark("π2's witness replayed");
        wait();
        // With files, π1's freed pages returned (and π2's before its openings, below).
        if self.setup.has_files() {
            prover_alloc::release();
        }
        let clock = Instant::now();
        let claim = crate::pi2::contract::claim_of(&public_input);
        if let Pi2Setup::Sumcheck(st) = &self.setup {
            return self.prove2_sumcheck(st, &claim, &values, witness, public2, keep_witness, replayed, mark);
        }
        let Pi2Setup::Quotient(st) = &self.setup else {
            unreachable!("the quotient π2's setup")
        };
        let (c, sp, iv) = (&self.circuit, &self.spec, &self.iv);
        // Unless kept, the witness is the prover's, which frees it once read (134 MB at `2^24` positions).
        let (proved, witness) = tracing::info_span!("π2: proof").in_scope(|| {
            if keep_witness {
                (prove(c, sp, st, iv, &claim, &values, &witness), Some(witness))
            } else {
                (prover::prove_owned(c, sp, st, iv, &claim, &values, witness), None)
            }
        });
        // With one setup commitment, the line through `F`'s claim and the setup's, on `G`.
        let (proved, one) = match &self.g {
            None => (proved, None),
            Some(g) => {
                let lap = Instant::now();
                let inst = one_setup::Instance::with_iv(sp, g, *iv, &self.calls);
                let (mut proved, one) = one_setup::extend(proved, &inst, g, st);
                proved.timings.push(("G: the line", lap.elapsed().as_secs_f64()));
                (proved, Some(one))
            }
        };
        let proving = clock.elapsed().as_secs_f64();
        mark("π2's proof");
        let timings = proved.timings.clone();
        let clock = Instant::now();
        if self.setup.has_files() {
            prover_alloc::release();
        }
        let stream2 = proved.stream.clone();
        let (reduced, roots2, openings) = tracing::info_span!("π2: openings").in_scope(|| match (&self.g, &one) {
            (Some(g), Some(one)) => {
                let reduced = proved.reduced.clone();
                let (roots, openings) = one_setup::open(proved, one, st, g);
                (reduced, roots, openings)
            }
            _ => open(proved, st),
        });
        let opening = clock.elapsed().as_secs_f64();
        mark("π2's openings");
        Out2 {
            witness,
            public2,
            stream2,
            reduced,
            one,
            roots2,
            openings,
            timings,
            laps: [replayed, proving, opening],
        }
    }

    /// The stream π2's witness is replayed on: π1's, or with a cut its extended stream (`side::CutPlan::extended`).
    pub fn pi2_stream(&self, stream: &[u8]) -> Vec<u8> {
        match &self.cut {
            None => stream.to_vec(),
            Some(cut) => {
                let seed = leanvm_statement::transcript::chain_seed(&[
                    &leanvm_univariate::contract::NAME,
                    &self.pi1_iv,
                    &self.public,
                ]);
                cut.extended(seed, stream)
            }
        }
    }

    /// [`Pipeline::prove2`] for the sumcheck π2 (`crate::pi2z`): its proof (unchecked, as the quotient π2's
    /// `prove_owned`: the witness is the replayed one) and its openings.
    #[allow(clippy::too_many_arguments)]
    fn prove2_sumcheck(
        &self,
        setup: &crate::pi2z::prover::Setup,
        claim: &[u8],
        values: &[prover::PublicValue],
        witness: Vec<F64>,
        public2: PublicInputs,
        keep_witness: bool,
        replayed: f64,
        mark: &(dyn Fn(&'static str) + Sync),
    ) -> Out2 {
        use crate::pi2z::prover as z;
        let clock = Instant::now();
        let (c, sp, iv) = (&self.circuit, &self.spec, &self.iv);
        // With one setup commitment (p6), the line through `F`'s claim and the setup's on `G` ends π2's stream.
        let line = self.g.as_ref().map(|g| (g, &self.calls[0][..]));
        let proved = tracing::info_span!("π2: proof")
            .in_scope(|| z::prove_line(c, sp, setup, iv, claim, values, &witness, false, line));
        let proving = clock.elapsed().as_secs_f64();
        mark("π2's proof");
        let timings = proved.timings.clone();
        let clock = Instant::now();
        let stream2 = proved.stream.clone();
        let zspec = sp.sumcheck.as_deref().expect("the sumcheck spec");
        let one = proved.g.clone().map(|g| ReducedOne {
            reduced: proved.reduced.clone(),
            g,
        });
        let (reduced, roots2, openings) = tracing::info_span!("π2: openings").in_scope(|| match &self.g {
            Some(g) => {
                let reduced = proved.reduced.clone();
                let (roots, openings) = z::open_line(proved, zspec, setup, g);
                (reduced, roots, openings)
            }
            None => z::open(proved, zspec, setup),
        });
        let opening = clock.elapsed().as_secs_f64();
        mark("π2's openings");
        Out2 {
            witness: keep_witness.then_some(witness),
            public2,
            stream2,
            reduced,
            one,
            roots2,
            openings,
            timings,
            laps: [replayed, proving, opening],
        }
    }

    /// π2's claims of `pass`, in the contract's order (`W`, the setup, `Q` or `H`; with one setup commitment `G`, `W`,
    /// `Q`).
    fn claims2(&self, pass: &Pass) -> Vec<PcsClaim> {
        if let (Some(g), Some(one)) = (&self.g, &pass.one) {
            // After π1's `C1` and `C2`: `G`, `W`, `Q` (p3) or `H` (p6).
            return match &self.setup {
                Pi2Setup::Quotient(_) => one_setup::claims(self.circuit.log_n, one, &pass.roots2, g),
                Pi2Setup::Sumcheck(_) => {
                    let z = self.spec.sumcheck.as_deref().expect("the sumcheck spec");
                    crate::pi2z::prover::claims_line(z, one, &pass.roots2, g)
                }
            };
        }
        let (root, ood) = (self.setup.root(), self.setup.ood());
        match &self.setup {
            Pi2Setup::Quotient(_) => prover::claims(self.circuit.log_n, &pass.reduced, &pass.roots2, &root, ood),
            Pi2Setup::Sumcheck(_) => {
                let z = self.spec.sumcheck.as_deref().expect("the sumcheck spec");
                crate::pi2z::prover::claims(z, &pass.reduced, &pass.roots2, &root, ood)
            }
        }
    }

    /// The public input and π2's public values of `public2` (with a cut, its side region's reads too).
    pub fn public_values(&self, public2: &PublicInputs) -> ([u8; 32], Vec<prover::PublicValue>) {
        adapt::public_values_with(public2, self.cut.as_ref().map_or(&[][..], |c| &c.side.reads[..]))
    }

    /// That `pass`'s π2 witness (kept) and public inputs are those of the circuit compiled on its π1 stream
    /// (`circuit::compile::pi2`), and that circuit the cached one. Run it on a thread with a deep stack.
    pub fn check_replay(&self, pass: &Pass) {
        let stream = self.pi2_stream(&pass.pi1.stream);
        let inputs = Inputs {
            program_iv: PROGRAM_IV,
            public: self.public,
            stream: &stream,
        };
        let compiled = match (&self.cut, &self.g) {
            (Some(cut), _) => crate::circuit::compile::pi2_cut(&self.recorded, &inputs, self.options.log_width, cut),
            (None, None) => pi2(&self.recorded, &inputs, self.options.log_width),
            (None, Some(_)) => {
                crate::circuit::compile::pi2_with(&self.recorded, &inputs, &one_setup::HASHED, self.options.log_width)
            }
        };
        assert!(
            adapt::adapt(&compiled.finished.circuit).digest() == self.digest,
            "the circuit is the cached one"
        );
        assert!(
            pass.witness.as_ref().expect("the pass's witness, kept") == &adapt::witness(&compiled.finished.witness)
                && pass.public2 == compiled.public,
            "the replayed witness is the compiler's"
        );
    }

    /// The PCS claims of `pass`, in the statement's order (π1's three, then π2's: three in D8t, four in S32),
    /// each with its opening.
    pub fn opened(&self, pass: &Pass) -> Vec<(PcsClaim, pcs_claim::lean_pcs::Proof)> {
        let pi1 = pass.pi1.openings.iter().map(|o| (o.claim(), o.proof.clone()));
        let pi2 = self.claims2(pass);
        pi1.chain(pi2.into_iter().zip(pass.openings.proofs.iter().cloned()))
            .collect()
    }

    /// The statement π2's contract returns on `pass`'s input (its resolved claim, then π2's transcript) in EIP-8141's
    /// pure context, or `None` if it reverts. The contract is compiled on the first call. Run it on a thread with a
    /// deep stack.
    pub fn contract_statement(&self, pass: &Pass) -> Option<[u8; 40]> {
        let (public_input, _) = adapt::public_values(&pass.public2);
        let input = contract::calldata(&contract::claim_of(&public_input), &pass.stream2);
        if let Some(g) = &self.g {
            let inst = one_setup::Instance::new(&self.circuit, &self.spec, g, &self.pi1_iv, &self.calls);
            assert_eq!(inst.iv, self.iv, "the pipeline's IV");
            let code = one_setup::compile_verifier(&inst, &one_setup::record_verifier(&inst), false).code;
            return one_setup::run(&code, &input);
        }
        let inst = Instance::new(
            &self.circuit,
            &self.spec,
            self.setup.root(),
            self.setup.ood(),
            &self.pi1_iv,
            &self.calls,
        );
        contract::run(&inst, &contract::record_verifier(&self.spec), &input)
    }

    /// What the block's openings prove of `pass`'s π2 claims (`prover::verify_openings`).
    pub fn verify_openings(&self, pass: &Pass) -> Result<(), VerifierError> {
        if self.g.is_some() {
            return one_setup::verify_openings(&self.claims2(pass), &pass.openings);
        }
        if let Pi2Setup::Sumcheck(_) = &self.setup {
            let z = self.spec.sumcheck.as_deref().expect("the sumcheck spec");
            let (root, ood) = (self.setup.root(), self.setup.ood());
            return crate::pi2z::prover::verify_openings(z, &pass.reduced, &pass.roots2, &root, ood, &pass.openings);
        }
        verify_openings(
            self.circuit.log_n,
            &pass.reduced,
            &pass.roots2,
            &self.setup.root(),
            self.setup.ood(),
            &pass.openings,
        )
    }
}
