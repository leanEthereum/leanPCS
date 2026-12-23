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
//! and on phones: `docs/PERF_PROVER.md`, "Rejected"; `docs/night/ppipe.md`). [`Pipeline::opened`] lists a proof's six
//! claims with their openings, [`Pipeline::contract_statement`] runs π2's contract on it (`examples/recursion_statement.rs`).

use std::path::Path;
use std::time::Instant;

use leanvm_statement::field::E;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_univariate::Shape;
use leanvm_univariate::contract::{Recorded, record_verifier_with};
use leanvm_univariate::prover::prove::{Config, Proof, Report, prove_streaming_with};
use leanvm_univariate::prover::setup::SetupCommitment;
use leanvm_univariate::prover::trace::Trace;
use leanvm_verifier::VerifierError;
use pcs_claim::lean_pcs::{PcsClaim, Root as Hash};
use primitives::field::F64;

use crate::circuit::compile::{Inputs, pi2};
use crate::circuit::plan::WitnessPlan;
use crate::circuit::spec::{CallWord, PublicInputs};
use crate::pi2::adapt;
use crate::pi2::circuit::Circuit;
use crate::pi2::contract::{self, Instance};
use crate::pi2::prover::{self, Openings, Setup, open, prove, verify_openings};
use crate::pi2::verifier::{Reduced, Spec};

/// How the pipeline proves.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// π2's rows: `compile::LOG_WIDTH` (D8t's rows of 8) or `compile::S32_LOG_WIDTH` (S32's rows of 32).
    pub log_width: u8,
    /// How π2's verifier learns the row's cells at `t` (`verifier::Fold`: the fold values, or the sumcheck).
    pub fold: crate::pi2::verifier::Fold,
    /// The fast provers (π1's `C1` codeword and π2's `Q` codeword kept for their openings, `Q`'s stack kept between
    /// proofs) rather than the low-memory ones (`docs/night/rprov.md`).
    pub fast: bool,
    /// Flock's lincheck stripe made from `z` after the zerocheck.
    pub late_stripe: bool,
    /// With the low-memory provers, π2's big tables in files in the system's temporary directory
    /// (`prover::Setup::map_files`: file pages, which iOS does not count and Android can drop; for phones of 4 GB).
    pub files: bool,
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
    pub setup: Setup,
    iv: [u8; 32],
    /// π1's contract IV and its calls, which π2's contract is built from (`contract::Instance`).
    pi1_iv: [u8; 32],
    calls: Vec<Vec<CallWord>>,
    /// The adapted circuit's digest.
    pub digest: [u8; 32],
    /// π2's circuit: its rows, positions, the positions used and π1's claims it hashes.
    pub described: String,
    pub times: SetupTimes,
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
    pub roots2: [Hash; 2],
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

impl Pipeline {
    /// The per-circuit setup for the trace in `dir` (its rows placed). The recorder and the compiler recurse deeply:
    /// run it on a thread with a deep stack.
    pub fn new(dir: &Path, options: Options) -> std::io::Result<Self> {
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
        let pi1 = started.elapsed().as_secs_f64();
        let public = trace.public_input();
        // π2's circuit and its witness plan depend on π1's verifier only: compiled on a zero stream.
        let started = Instant::now();
        let zeros = vec![0u8; recorded.stream_len];
        let (compiled, plan) = WitnessPlan::compile(
            &recorded,
            &Inputs {
                program_iv: PROGRAM_IV,
                public,
                stream: &zeros,
            },
            options.log_width,
        );
        let described = format!(
            "π2's circuit: rows of {}, 2^{} positions ({} used), π1's claims hashed {:?}",
            1 << options.log_width,
            compiled.finished.stats.log_n,
            compiled.finished.stats.positions_used,
            compiled.finished.circuit.hashed
        );
        let planned = started.elapsed().as_secs_f64();
        let circuit = adapt::adapt(&compiled.finished.circuit);
        let spec = Spec::of(&circuit).with_fold(&circuit, options.fold);
        let memory = if options.fast {
            prover::Memory::Fast
        } else {
            prover::Memory::Low
        };
        let mut setup = Setup::with_memory(&circuit, memory);
        if options.files && !options.fast {
            setup.map_files(&std::env::temp_dir())?;
            // The openings' deeper commitments a coset at a time (process-wide).
            pcs_claim::lean_pcs::hold_one_coset(true);
        }
        let digest = circuit.digest();
        let iv = prover::iv(&compiled.pi1_iv, &digest, &setup.root(), setup.ood(), circuit.log_n);
        let pi2 = started.elapsed().as_secs_f64();
        Ok(Self {
            trace,
            shape,
            public,
            options,
            recorded,
            pi1_f,
            config,
            plan,
            circuit,
            spec,
            setup,
            iv,
            pi1_iv: compiled.pi1_iv,
            calls: compiled.finished.circuit.calls,
            digest,
            described,
            times: SetupTimes {
                loaded,
                pi1,
                pi2,
                planned,
            },
        })
    }

    /// One proof. `mark` is called at each step's end (on π1's thread or π2's): "π1's proof to its stream", "π2's
    /// witness replayed", "π1's openings", "π2's proof", "π2's openings". π2's witness is kept if `keep_witness`.
    pub fn prove(&self, keep_witness: bool, mark: &(dyn Fn(&'static str) + Sync)) -> Pass {
        let started = Instant::now();
        let (stream_tx, stream_rx) = std::sync::mpsc::channel::<Vec<u8>>();
        let (done_tx, done_rx) = std::sync::mpsc::channel::<()>();
        let public = self.public;
        let (proof, report, streamed, pi1_done, out2) = std::thread::scope(|s| {
            // The senders moved in here, so that a failure of π1's proof drops them as it unwinds: π2's thread then
            // fails on its `recv` instead of waiting forever, and the scope's join reports both.
            let (stream_tx, done_tx) = (stream_tx, done_tx);
            let prover2 = s.spawn(move || {
                let stream = stream_rx.recv().expect("π1's stream: π1's proof failed before it");
                let clock = Instant::now();
                let (witness, public2) = adapt::replay(
                    &self.plan,
                    &Inputs {
                        program_iv: PROGRAM_IV,
                        public,
                        stream: &stream,
                    },
                );
                let (public_input, values) = adapt::public_values(&public2);
                let replayed = clock.elapsed().as_secs_f64();
                mark("π2's witness replayed");
                // π2's proof waits for π1's openings.
                done_rx
                    .recv()
                    .expect("π1's openings: π1's proof failed after its stream");
                // With files, π1's freed pages returned (and π2's before its openings, below).
                if self.setup.has_files() {
                    prover_alloc::release();
                }
                let clock = Instant::now();
                let claim = crate::pi2::contract::claim_of(&public_input);
                let (c, sp, st, iv) = (&self.circuit, &self.spec, &self.setup, &self.iv);
                // Unless kept, the witness is the prover's, which frees it once read (134 MB at `2^24` positions).
                let (proved, witness) = tracing::info_span!("π2: proof").in_scope(|| {
                    if keep_witness {
                        (prove(c, sp, st, iv, &claim, &values, &witness), Some(witness))
                    } else {
                        (prover::prove_owned(c, sp, st, iv, &claim, &values, witness), None)
                    }
                });
                let proving = clock.elapsed().as_secs_f64();
                mark("π2's proof");
                let timings = proved.timings.clone();
                let clock = Instant::now();
                if self.setup.has_files() {
                    prover_alloc::release();
                }
                let stream2 = proved.stream.clone();
                let (reduced, roots2, openings) =
                    tracing::info_span!("π2: openings").in_scope(|| open(proved, &self.setup));
                let opening = clock.elapsed().as_secs_f64();
                mark("π2's openings");
                (
                    witness,
                    public2,
                    stream2,
                    reduced,
                    roots2,
                    openings,
                    timings,
                    [replayed, proving, opening],
                )
            });
            let mut streamed = 0.0;
            let (proof, report) = tracing::info_span!("π1-rec4").in_scope(|| {
                prove_streaming_with(
                    &self.trace,
                    self.trace.keccak_flock_with(!self.options.late_stripe),
                    &PROGRAM_IV,
                    self.config,
                    Some(&self.pi1_f),
                    |stream| {
                        streamed = started.elapsed().as_secs_f64();
                        mark("π1's proof to its stream");
                        stream_tx.send(stream.to_vec()).expect("π2 waits")
                    },
                )
                .expect("π1's proof")
            });
            let pi1_done = started.elapsed().as_secs_f64();
            mark("π1's openings");
            // π2 may have failed: its `join` says so.
            let _ = done_tx.send(());
            (proof, report, streamed, pi1_done, prover2.join().expect("no panic"))
        });
        let total = started.elapsed().as_secs_f64();
        let (witness, public2, stream2, reduced, roots2, openings, pi2_timings, [replayed, proving, opening]) = out2;
        Pass {
            pi1: proof,
            report,
            witness,
            public2,
            stream2,
            reduced,
            roots2,
            openings,
            pi2_timings,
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

    /// That `pass`'s π2 witness (kept) and public inputs are those of the circuit compiled on its π1 stream
    /// (`circuit::compile::pi2`), and that circuit the cached one. Run it on a thread with a deep stack.
    pub fn check_replay(&self, pass: &Pass) {
        let compiled = pi2(
            &self.recorded,
            &Inputs {
                program_iv: PROGRAM_IV,
                public: self.public,
                stream: &pass.pi1.stream,
            },
            self.options.log_width,
        );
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

    /// The PCS claims of `pass`, in the statement's order (π1's three, then π2's three, four with the sumcheck fold),
    /// each with its opening.
    pub fn opened(&self, pass: &Pass) -> Vec<(PcsClaim, pcs_claim::lean_pcs::Proof)> {
        let pi1 = pass.pi1.openings.iter().map(|o| (o.claim(), o.proof.clone()));
        let pi2 = prover::claims(
            self.circuit.log_n,
            &pass.reduced,
            &pass.roots2,
            &self.setup.root(),
            self.setup.ood(),
        );
        pi1.chain(pi2.into_iter().zip(pass.openings.proofs.iter().cloned()))
            .collect()
    }

    /// The statement π2's contract returns on `pass`'s input (its resolved claim, then π2's transcript) in EIP-8141's
    /// pure context, or `None` if it reverts. The contract is compiled on the first call. Run it on a thread with a
    /// deep stack.
    pub fn contract_statement(&self, pass: &Pass) -> Option<[u8; 40]> {
        let inst = Instance::new(
            &self.circuit,
            &self.spec,
            self.setup.root(),
            self.setup.ood(),
            &self.pi1_iv,
            &self.calls,
        );
        let (public_input, _) = adapt::public_values(&pass.public2);
        let input = contract::calldata(&contract::claim_of(&public_input), &pass.stream2);
        contract::run(&inst, &contract::record_verifier(&self.spec), &input)
    }

    /// What the block's openings prove of `pass`'s π2 claims (`prover::verify_openings`).
    pub fn verify_openings(&self, pass: &Pass) -> Result<(), VerifierError> {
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
