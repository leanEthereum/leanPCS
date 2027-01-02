// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The default test runs π1 inside π2 on a small circuit. With prepared guests in `LEANVM_GUEST` (one file or a list of
//! files separated as in `PATH`), the chain tests set up one deployment, prove U, π1 and π2 of each guest in both folds,
//! verify all six openings and run each frame in the EVM.

mod support;

use std::fs;
use std::path::{Path, PathBuf};

use leanvm_rec_1::circuit::{Circuit, Gate};
use leanvm_rec_1::prover::{self as pi1, Memory, tables::Tables};
use leanvm_rec_1::setup::{F, Setup};
use leanvm_rec_1::verifier::{accepts, claims};
use leanvm_rec_2::circuit::compile::{Inputs, LOG_WIDTH, S32_LOG_WIDTH, pi2};
use leanvm_rec_2::inner::Recording;
use leanvm_rec_2::pi2::{adapt, contract, prover, verifier};
use leanvm_rec_2::pipeline::{CAPACITY, Guest, Options, Pipeline};
use leanvm_rec_2::statement::{CLAIM_TAG, tag32};
use leanvm_statement::evm::record::Node;
use leanvm_statement::transcript::{Checks, STATE_BYTES};
use leanvm_verifier::{MAX_TABLE_LOG, MIN_LOG_INV_RATE};
use leanvm_verifier_circuit::build;
use pcs_claim::lean_pcs::{block_proves, pcs_statement};
use primitives::field::F192;
use primitives::hash::RATE;

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

#[test]
fn pi1_proof_inside_pi2() {
    support::deep(|| {
        let word = [0, 2, 2];
        let one = [1, 2, 2];
        let zero = [2; 3];
        let circuit = Circuit {
            cells: 3,
            gates: vec![Gate {
                a: word,
                b: one,
                c: zero,
                d: word,
            }],
            constants: vec![(1, 1), (2, 0)],
            public: [vec![0, 1, 2, 0], zero.to_vec(), word.to_vec()].concat(),
            ..Circuit::default()
        };
        let witness = [7, 1, 0];
        let public = [7u64, 1, 0, 7]
            .map(u64::to_be_bytes)
            .as_flattened()
            .try_into()
            .expect("32 bytes");
        let setup = Setup::new(&circuit, &[7, 7], b"single gate", Memory::Low);
        let proof = pi1::prove(&setup, Tables::new(&setup, &witness), |_| ()).0;
        assert!(accepts(&setup.layout, &setup.iv, &public, &proof));
        let recorded = Recording::pi1(&setup.layout, setup.iv);
        let inner = claims(&setup.layout, &setup.iv, &public, &proof.stream).expect("π1's claims");
        drop(setup);
        let compiled = pi2(
            &recorded,
            &Inputs {
                public,
                stream: &proof.stream,
            },
            S32_LOG_WIDTH,
        );
        assert_eq!(
            compiled.public.claim_hashes,
            inner.map(|c| leanvm_rec_2::statement::claim_hash(&c.encode()))
        );
        assert_eq!(
            compiled
                .finished
                .circuit
                .check(&compiled.finished.witness, &compiled.public),
            Ok(())
        );

        let outer = adapt::adapt(&compiled.finished.circuit);
        let witness = adapt::witness(&compiled.finished.witness);
        let (_, values) = adapt::public_values(&compiled.public);
        let inner_iv = compiled.inner_iv;
        drop(compiled);
        let spec = verifier::Spec::of(&outer);
        let setup = prover::Setup::with_memory(&outer, prover::Memory::Low);
        let iv = prover::iv(&inner_iv, &outer.digest(), &setup.root(), outer.log_n);
        let claim = contract::claim_of(&public);
        let proved = prover::prove_owned(&outer, &spec, &setup, &iv, &claim, &values, witness);
        let (verified, _) = verifier::verify(&spec, &iv, &claim, &proved.stream, Checks::Enforce).expect("π2's proof");
        let (_, roots, openings) = prover::open(proved, &setup);
        assert_eq!(
            prover::verify_openings(outer.log_n, &verified, &roots, &setup.root(), &openings),
            Ok(())
        );
    });
}

#[test]
#[ignore = "needs LEANVM_GUEST, a release proving run"]
fn chain_d8t() {
    support::deep(|| end_to_end(LOG_WIDTH, verifier::Fold::Values));
}

#[test]
#[ignore = "needs LEANVM_GUEST, a release proving run"]
fn chain_s32() {
    support::deep(|| end_to_end(S32_LOG_WIDTH, verifier::Fold::Block));
}

/// The prepared guests of `LEANVM_GUEST`, each with its file.
fn guests() -> Vec<(PathBuf, Guest)> {
    let files = std::env::var_os("LEANVM_GUEST").expect("LEANVM_GUEST: prepared guests");
    std::env::split_paths(&files)
        .map(|file| {
            let guest = Guest::load(&file).expect("a prepared guest");
            (file, guest)
        })
        .collect()
}

/// A run whose stack log is above the capacity fails before any proof work.
#[test]
#[ignore = "needs LEANVM_GUEST"]
fn a_run_above_the_capacity_fails() {
    support::deep(|| {
        for (file, guest) in guests() {
            let stack_log = guest
                .class()
                .layout(guest.program.bytecode())
                .expect("admitted")
                .stack_log;
            let options = Options {
                log_width: S32_LOG_WIDTH,
                fast: false,
                files: false,
            };
            let error = Pipeline::new_proving(&guest, stack_log - 1, options)
                .err()
                .expect("a rejected run");
            let above = format!("has stack log {stack_log}, above the capacity {}", stack_log - 1);
            assert!(error.to_string().contains(&above), "{}: {error}", file.display());
        }
    });
}

/// A guest file whose program the stock verifier refuses is an error of `Guest::load`, and one whose class it refuses is
/// an error of the pipeline before any proof work.
#[test]
fn malformed_guests_are_errors() {
    support::deep(|| {
        let load = |class: &str, ops: &[&str]| {
            let text = format!(
                "leanvm-guest 2\nclass {class}\ninput 0 0 0 0 0 0\nops {}\n{}\nleanvm-advice 1\nmain_frame 0\nhints 0\nstreams 0\n",
                ops.len(),
                ops.join("\n")
            );
            let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("malformed.guest");
            fs::write(&file, text).expect("a written guest");
            Guest::load(&file)
        };
        let rate = MIN_LOG_INV_RATE;
        let class = format!("{rate} 1 0 0 0 0 0 0");
        let set = "s 0 0 0 0";
        let guest = load(&class, &[set]).expect("a guest of one SET");
        assert!(guest.class().layout(guest.program.bytecode()).is_ok());
        // No instruction, three instructions, and a KECCAK placed at an odd offset, with no write mode or with a flag
        // of 2.
        let keccak = |flags: &str| format!("k 0 0 0 0 0 0 0 0 0 0 {flags}");
        for ops in [
            vec![],
            vec![set; 3],
            vec![&*keccak("0 0 0 0 0 3")],
            vec![&*keccak("0 0 0 0 0 -")],
            vec![&*keccak("2 0 0 1 0 -")],
        ] {
            assert!(load(&class, &ops).is_err(), "{ops:?}");
        }
        let options = Options {
            log_width: S32_LOG_WIDTH,
            fast: false,
            files: false,
        };
        let (most, above) = (u32::MAX, (1u32 << MAX_TABLE_LOG) + 1);
        for class in [
            "64 1 0 0 0 0 0 0".into(),
            format!("{most} 1 0 0 0 0 0 0"),
            format!("{rate} 64 0 0 0 0 0 0"),
            format!("{rate} {most} 0 0 0 0 0 0"),
            format!("{rate} 1 {above} 0 0 0 0 0"),
            format!("{rate} 1 0 0 0 0 0 {most}"),
        ] {
            let guest = load(&class, &[set]).expect("a guest file");
            assert!(Pipeline::new_proving(&guest, CAPACITY, options).is_err(), "{class}");
        }
    });
}

fn end_to_end(log_width: u8, fold: verifier::Fold) {
    let threads = pcs_claim::threads_from_env();
    parallel::init();
    let options = Options {
        log_width,
        fast: false,
        files: false,
    };
    let guests = guests();
    let pipeline = Pipeline::new(&guests[0].1.program, CAPACITY, options).expect("the deployment");
    assert_eq!(pipeline.pi2.spec.fold, fold);
    for (name, print) in pipeline.prints() {
        println!("{name} keccak {print}");
    }
    for (file, guest) in &guests {
        println!("{}: class {:?}", file.display(), guest.class());
        run(&pipeline, guest, fold, threads, log_width);
    }
}

/// One run of the deployment: its frame is accepted, and a changed frame, stream or U is rejected.
fn run(pipeline: &Pipeline, guest: &Guest, fold: verifier::Fold, threads: usize, log_width: u8) {
    let outer = &pipeline.pi2;
    let pass = pipeline.prove(guest, true, &|_| {}).expect("a run within the capacity");
    pipeline.check_replay(&pass);

    let opened = pipeline.opened(&pass);
    assert_eq!(opened.len(), 6);
    assert_eq!(pipeline.verify_openings(&pass), Ok(()));
    let statement = pcs_statement(&opened.iter().map(|(claim, _)| claim.clone()).collect::<Vec<_>>());
    assert!(block_proves(&statement, &opened));
    assert_eq!(pipeline.contract_statement(&pass), Some(statement));
    let (frame, accepted, execution) = pipeline.frame(&pass);
    assert!(accepted, "the frame");
    let gas = contract::transaction_of(&frame, execution);

    // π1's stream, π2's Keccak-f and the frame are the deployment's. The gas also counts the public input bytes.
    assert_eq!(pass.pi1.stream.len(), 3080);
    assert_eq!(outer.permutations, 57);
    let frame_and_gas = match fold {
        verifier::Fold::Values => (522, 38_408),
        verifier::Fold::Block => (786, 58_584),
    };
    assert_eq!((frame.len(), gas.total), frame_and_gas);

    // Changing a transcript or statement byte invalidates the frame.
    let (instance, recorded) = (outer.instance(), contract::record_verifier(&outer.spec));
    for at in [frame.len() - 1, contract::STREAM_AT] {
        let mut changed = frame.clone();
        changed[at] ^= 1;
        assert!(
            !contract::verifies(&instance, &recorded, &changed),
            "a frame changed at byte {at}"
        );
    }

    // π1 rejects the changed stream, and π2's replayed witness fails its circuit.
    let mut stream = pass.pi1.stream.clone();
    *stream.last_mut().unwrap() ^= 1;
    let layout = &pipeline.pi1.layout;
    assert!(claims(layout, &pipeline.pi1.iv, &pass.public, &stream).is_err());
    let inputs = Inputs {
        public: pass.public,
        stream: &stream,
    };
    let (witness, ports) = adapt::replay(&outer.plan, &inputs);
    let (public, values) = adapt::public_values(&ports);
    let scalars = prover::public_scalars(&public, &values);
    assert!(outer.circuit.check(&witness, &scalars, F192::new(3, 5, 7)).is_err());

    // π1 rejects a proof built from a changed U.
    let (mut u, _) = pipeline.prove_stock(guest).expect("a run within the capacity");
    let summary = leanvm_verifier::verify_execution(guest.program.bytecode(), &pass.public, &u).expect("stock proof");
    assert!(pipeline.range.has(&leanvm_verifier_circuit::Shape::of(&summary)));
    let at = u.len() / 2;
    u[at] ^= 1;
    let (_, witness) = build(guest.program.bytecode(), &pipeline.range, &pass.public, &u).expect("U's length");
    let tables = Tables::new(&pipeline.pi1, &witness);
    let (proof, _) = pi1::prove(&pipeline.pi1, tables, |_| ());
    assert!(
        !accepts(layout, &pipeline.pi1.iv, &pass.public, &proof),
        "U changed at byte {at}"
    );

    let code = contract::compile_verifier(&instance, &recorded, false).code;
    assert!(code.len() <= 24_576, "the contract fits EIP-170");
    let stats = &outer.stats;
    let l = pass.laps;
    let circuit = &pipeline.pi1.circuit;
    let constants = layout
        .blocks
        .iter()
        .find(|b| b.value[0].stack == F)
        .expect("constant block");
    let recorded = Recording::pi1(layout, pipeline.pi1.iv);
    assert_eq!(recorded.stream_len, pass.pi1.stream.len());
    let seed_bytes = recorded.name.len() + recorded.iv.len() + pass.public.len();
    let chain_inputs = recorded.graph.nodes.iter().filter_map(|node| match node {
        Node::Seed => Some(seed_bytes),
        Node::Hash(_, from, to) => Some(STATE_BYTES + (to - from) as usize),
        _ => None,
    });
    let permutations = |len: usize| len / RATE + 1;
    let chain_calls = chain_inputs.clone().count();
    let chain_perms = chain_inputs.map(permutations).sum::<usize>();
    let hashed = &opened[..pass.public2.claim_hashes.len()];
    let claim_perms = hashed
        .iter()
        .map(|(c, _)| permutations(tag32(CLAIM_TAG).len() + c.encode().len()))
        .sum::<usize>();
    assert_eq!(outer.permutations, chain_perms + claim_perms);
    println!(
        "π1 seed_bytes={seed_bytes} chain_calls={chain_calls} chain_permutations={chain_perms} claim_permutations={claim_perms}"
    );
    for (label, fingerprint) in pass.proofs().prints() {
        println!("{label} keccak {fingerprint}");
    }
    println!(
        "π1 capacity={} log_inv_rate={} log_memory={} gates={} cells={} keccak_f={} shuffles={} records={} h={} G={} p={} κ={} \
         m={} L={} d={} s={} stacks={:?} ends={:?} stream={} graph_nodes={}",
        pipeline.range.capacity,
        guest.class().log_inv_rate,
        guest.class().log_memory,
        circuit.gates.len(),
        circuit.cells,
        circuit.permutations.len(),
        circuit.shuffles.len(),
        circuit.shuffles.iter().map(|s| s.from.len()).sum::<usize>(),
        layout.raw[0].vars,
        layout.gate_vars,
        layout.pack[0].vars,
        constants.vars,
        layout.records.vars,
        layout.bytecode.vars,
        layout.rows(),
        layout.slots(),
        layout.stacks,
        pipeline.pi1.ends,
        pass.pi1.stream.len(),
        recorded.graph.nodes.len()
    );
    println!(
        "threads={threads} rows={} keccak_f={} log_n={} used={} padded={} ports={} frame={} execution_limit={execution} gas={gas:?} \
         u={:.3}s circuit={:.3}s m={:.3}s m_openings={:.3}s pi2={:.3}s pi2_openings={:.3}s peak_rss={} B",
        1 << log_width,
        outer.permutations,
        stats.log_n,
        stats.positions_used,
        stats.rows_in_blocks << log_width,
        outer.spec.ports,
        frame.len(),
        l.stock,
        l.circuit,
        l.pi1,
        l.pi1_openings,
        l.proving,
        l.opening,
        bench_harness::peak_rss_bytes()
    );
    // The EIP draft's table (`bench.sh` reads this line).
    println!(
        "BENCH leanvm rows={} frame={} calldata={} piop={} claims={} standard={} total={} code={}",
        1 << log_width,
        frame.len(),
        pass.stream2.len(),
        execution - evm_link::frame::COLD_ACCOUNT_ACCESS,
        opened.len(),
        gas.standard,
        gas.total,
        code.len()
    );
}
