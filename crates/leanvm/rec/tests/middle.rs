// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The default test runs M inside π2 on a small circuit. With prepared guests in `LEANVM_GUEST` (one file or a list of
//! files separated as in `PATH`), the chain tests set up one deployment, prove U, M and π2 of each guest in both folds,
//! verify all six openings and run each frame in the EVM.

mod support;

use std::path::PathBuf;

use leanvm_middle::circuit::{Circuit, Gate};
use leanvm_middle::prover::{self as middle, Memory, tables::Tables};
use leanvm_middle::setup::{F, Setup};
use leanvm_middle::verifier::{accepts, claims};
use leanvm_rec::circuit::compile::{Inputs, LOG_WIDTH, S32_LOG_WIDTH, pi2};
use leanvm_rec::inner::Recording;
use leanvm_rec::pi2::{adapt, contract, prover, verifier};
use leanvm_rec::pipeline::{CAPACITY, Guest, Options, Pipeline};
use leanvm_rec::statement::{CLAIM_TAG, tag32};
use leanvm_statement::evm::record::Node;
use leanvm_statement::transcript::{Checks, STATE_BYTES};
use leanvm_verifier_circuit::build;
use pcs_claim::lean_pcs::{block_proves, pcs_statement};
use primitives::field::F192;
use primitives::hash::RATE;

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

#[test]
fn middle_proof_inside_pi2() {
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
        let proof = middle::prove(&setup, Tables::new(&setup, &witness), |_| ()).0;
        assert!(accepts(&setup.layout, &setup.iv, &public, &proof));
        let recorded = Recording::middle(&setup.layout, setup.iv);
        let inner = claims(&setup.layout, &setup.iv, &public, &proof.stream).expect("M's claims");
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
            inner.map(|c| leanvm_rec::statement::claim_hash(&c.encode()))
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

    // M's stream, π2's Keccak-f and the frame are the deployment's. The gas also counts the public input bytes.
    assert_eq!(pass.middle.stream.len(), 2984);
    assert_eq!(outer.permutations, 56);
    let frame_and_gas = match fold {
        verifier::Fold::Values => (522, 38_408),
        verifier::Fold::Block => (786, 58_892),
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

    // M rejects the changed stream, and π2's replayed witness fails its circuit.
    let mut stream = pass.middle.stream.clone();
    *stream.last_mut().unwrap() ^= 1;
    let layout = &pipeline.middle.layout;
    assert!(claims(layout, &pipeline.middle.iv, &pass.public, &stream).is_err());
    let inputs = Inputs {
        public: pass.public,
        stream: &stream,
    };
    let (witness, ports) = adapt::replay(&outer.plan, &inputs);
    let (public, values) = adapt::public_values(&ports);
    let scalars = prover::public_scalars(&public, &values);
    assert!(outer.circuit.check(&witness, &scalars, F192::new(3, 5, 7)).is_err());

    // M rejects a proof built from a changed U.
    let (mut u, _) = pipeline.prove_stock(guest).expect("a run within the capacity");
    let summary = leanvm_verifier::verify_execution(guest.program.bytecode(), &pass.public, &u).expect("stock proof");
    assert!(pipeline.range.has(&leanvm_verifier_circuit::Shape::of(&summary)));
    let at = u.len() / 2;
    u[at] ^= 1;
    let (_, witness) = build(guest.program.bytecode(), &pipeline.range, &pass.public, &u).expect("U's length");
    let tables = Tables::new(&pipeline.middle, &witness);
    let (proof, _) = middle::prove(&pipeline.middle, tables, |_| ());
    assert!(
        !accepts(layout, &pipeline.middle.iv, &pass.public, &proof),
        "U changed at byte {at}"
    );

    let code = contract::compile_verifier(&instance, &recorded, false).code;
    assert!(code.len() <= 24_576, "the contract fits EIP-170");
    let stats = &outer.stats;
    let l = pass.laps;
    let circuit = &pipeline.middle.circuit;
    let constants = layout
        .blocks
        .iter()
        .find(|b| b.value[0].stack == F)
        .expect("constant block");
    let recorded = Recording::middle(layout, pipeline.middle.iv);
    assert_eq!(recorded.stream_len, pass.middle.stream.len());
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
        "M seed_bytes={seed_bytes} chain_calls={chain_calls} chain_permutations={chain_perms} claim_permutations={claim_perms}"
    );
    for (label, fingerprint) in pass.proofs().prints() {
        println!("{label} keccak {fingerprint}");
    }
    println!(
        "M capacity={} log_inv_rate={} log_memory={} gates={} cells={} keccak_f={} shuffles={} records={} h={} G={} p={} κ={} \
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
        pipeline.middle.ends,
        pass.middle.stream.len(),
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
        l.middle,
        l.middle_openings,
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
