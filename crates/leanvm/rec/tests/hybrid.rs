// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The hybrid verifiers (docs/pareto.md p2 and p5, docs/hybrid.md; `leanvm_rec::side`): π1-rec4's chain partly on
//! chain, π2 (S32's rows, the block fold) the rest, on the committed real proof at 8 signatures.
//!
//! - `survey`: π1's chain (each hash's bytes) and π2's size with π1's claims hashed or not.
//! - `hybrid_end_to_end` (`PI2_CUT=22|21`, default 22): the circuit compiled on the extended stream and checked,
//!   π2's proof, its openings verified by `lean_pcs_verifier`, the contract returning the statement of exactly the
//!   six claims the openings prove (π1's three, the vector's; π2's three), the contract = the Rust verifier word for
//!   word, every calldata byte flipped at bits 0 and 7 rejected, the frame's attacks rejected, `LEANPCS_VERIFIER`
//!   accepting with exactly its `limits.execution`; a crossing value the prover changes (a challenge, a state, a
//!   segment's scalar in the witness) leaves a false claim; pinned (`PINS`); its gas line (`BENCH`).
//!
//! `cargo test --release -p leanvm_rec --test hybrid -- --ignored --nocapture --test-threads 1`

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::{Compiled, Inputs, S32_LOG_WIDTH, cut_plan, pi2_cut, pi2_with};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::contract::{self, Instance, calldata, record_verifier};
use leanvm_rec::pi2::prover::{self, Setup, claims_hold, open, prove, prove_with, public_scalars, verify_openings};
use leanvm_rec::pi2::verifier::Spec;
use leanvm_rec::side::{Cut, CutPlan};
use leanvm_statement::evm::record::Node;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::chain_seed;
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::F192;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

#[test]
#[ignore]
fn survey() {
    vectors::deep(|| {
        let v = vectors::committed("keccak8_rec4");
        let roots = vectors::setup_roots(&v);
        let recorded =
            leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
        let g = &recorded.graph;
        let mut k = 0;
        for (id, node) in g.nodes.iter().enumerate() {
            match *node {
                Node::Seed => {
                    println!("chain 0: seed (node {id})");
                    k = 1;
                }
                Node::Hash(_, from, to) => {
                    println!("chain {k}: node {id} bytes {from}..{to} ({})", to - from);
                    k += 1;
                }
                _ => {}
            }
        }
        println!("stream {} B, roots at {:?}", recorded.stream_len, recorded.roots_at);
        let stream = v.stream().to_vec();
        let inputs = Inputs {
            program_iv: PROGRAM_IV,
            public: v.public,
            stream: &stream,
        };
        for hashed in [vec![0usize, 1, 2], vec![]] {
            let c = pi2_with(&recorded, &inputs, &hashed, S32_LOG_WIDTH);
            let s = &c.finished.stats;
            println!(
                "S32 hashed {hashed:?}: 2^{} positions, {} used, {} permutations, {} calls, {} ports, elements {}",
                s.log_n,
                s.positions_used,
                c.permutations,
                c.keccak_calls,
                c.finished.circuit.ports.len(),
                c.public.elements.len()
            );
        }
    });
}

/// The contract's code bytes by phase, largest first.
fn code_by_phase(inst: &Instance, recorded: &contract::Recorded) -> Vec<(&'static str, usize)> {
    let verifying = contract::compile_verifier(inst, recorded, false);
    let mut by_phase: Vec<(&'static str, usize)> = Vec::new();
    for &phase in &verifying.phase_of {
        match by_phase.iter_mut().find(|p| p.0 == phase) {
            Some(p) => p.1 += 1,
            None => by_phase.push((phase, 1)),
        }
    }
    by_phase.sort_by_key(|p| std::cmp::Reverse(p.1));
    by_phase
}

/// The contract's code and its measuring build's execution, for a circuit (a placeholder setup commitment: the code's
/// size and gas do not depend on it).
fn contract_of(c: &Compiled) -> (usize, u64, Vec<(&'static str, usize)>, usize) {
    let circuit = adapt::adapt(&c.finished.circuit);
    let spec = Spec::of(&circuit);
    let calls = c.finished.circuit.calls.clone();
    let inst = Instance::new(&circuit, &spec, [0x44; 40], F192::new(5, 6, 7), &c.pi1_iv, &calls);
    let recorded = record_verifier(&spec);
    let measuring = contract::compile_verifier(&inst, &recorded, true);
    let stream = contract::sample_stream(recorded.stream_len, 13);
    let data = calldata(&contract::claim_of(&[0x5a; 32]), &stream);
    let mut chain = leanvm_statement::evm::machine::Chain::default();
    chain.install(leanvm_statement::evm::machine::VERIFIER, &measuring.code);
    let outcome = chain.execute_pure(leanvm_statement::evm::machine::VERIFIER, &data, contract::AMPLE);
    let code = contract::compile_verifier(&inst, &recorded, false).code.len();
    (code, outcome.execution - measuring.checks as u64, code_by_phase(&inst, &recorded), recorded.stream_len)
}

/// The cut's rounds swept: π2's positions, the contract's code and gas, against S32's.
#[test]
#[ignore]
fn sweep() {
    vectors::deep(|| {
        let v = vectors::committed("keccak8_rec4");
        let roots = vectors::setup_roots(&v);
        let recorded =
            leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
        let stream = v.stream().to_vec();
        let base = leanvm_rec::circuit::compile::pi2(
            &recorded,
            &Inputs {
                program_iv: PROGRAM_IV,
                public: v.public,
                stream: &stream,
            },
            S32_LOG_WIDTH,
        );
        let (code, gas, phases, len) = contract_of(&base);
        println!("S32: {} used, code {code} B, PIOP {gas}, transcript {len} B", base.finished.stats.positions_used);
        for p in phases.iter().take(6) {
            println!("   code {:>6} B  {}", p.1, p.0);
        }
        let seed = chain_seed(&[&leanvm_univariate::contract::NAME, &recorded.iv(&PROGRAM_IV), &v.public]);
        // `SWEEP`: cuts separated by `,`, each segments `a-b` joined by `+` (chain indices, `b` excluded).
        let spec: Vec<Vec<std::ops::Range<usize>>> = std::env::var("SWEEP")
            .map(|s| {
                s.split(',')
                    .map(|cut| {
                        cut.split('+')
                            .map(|r| {
                                let (a, b) = r.split_once('-').expect("a-b");
                                a.parse().unwrap()..b.parse().unwrap()
                            })
                            .collect()
                    })
                    .collect()
            })
            .unwrap_or_else(|_| (25..=37).step_by(2).map(|k| vec![3..3 + k]).collect());
        let rows = |c: &Compiled| {
            let mut r: Vec<(String, usize)> = c.finished.stats.rows.iter().map(|(k, v)| (k.clone(), *v)).collect();
            r.sort_by_key(|x| std::cmp::Reverse(x.1));
            r.iter().take(12).map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", ")
        };
        println!("   rows: {}", rows(&base));
        for segments in spec {
            let (a, b) = (segments[0].start, segments.last().unwrap().end);
            let plan = leanvm_rec::circuit::compile::cut_plan_with(&recorded, &PROGRAM_IV, Cut::Hybrid22, segments);
            let extended = plan.extended(seed, &stream);
            let inputs = Inputs {
                program_iv: PROGRAM_IV,
                public: v.public,
                stream: &extended,
            };
            let c = leanvm_rec::circuit::compile::pi2_with_cut(&recorded, &inputs, S32_LOG_WIDTH, &plan);
            println!(
                "   {} permutations, arith {:?}, packings {}, free bits {:?}, ports {}; rows: {}",
                c.permutations,
                c.arith,
                c.packings,
                c.free_bits,
                c.finished.circuit.ports.len(),
                rows(&c)
            );
            if c.finished.stats.log_n > 22 {
                println!("chain {a}..{b}: 2^{} ({} used)", c.finished.stats.log_n, c.finished.stats.positions_used);
                continue;
            }
            let (code, gas, phases, len) = contract_of(&c);
            let frame = 66 + 40 + len;
            println!(
                "chain {a}..{b}: 2^{} ({} used, {} blocks), code {code} B, PIOP {gas}, transcript {len} B, frame {frame} B: \
                 floor {}",
                c.finished.stats.log_n,
                c.finished.stats.positions_used,
                c.finished.circuit.blocks.len(),
                64 * frame + 5000
            );
            for p in phases.iter().take(4) {
                println!("   code {:>6} B  {}", p.1, p.0);
            }
        }
    });
}

/// The committed vector `name`, its recorded verifier, the cut's plan, the extended stream and the compiled circuit.
fn compiled(name: &str, cut: Cut) -> (vectors::Vector, leanvm_univariate::contract::Recorded, CutPlan, Vec<u8>, Compiled) {
    let v = vectors::committed(name);
    let roots = vectors::setup_roots(&v);
    let recorded = leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
    let plan = cut_plan(&recorded, &PROGRAM_IV, cut);
    let seed = chain_seed(&[&leanvm_univariate::contract::NAME, &recorded.iv(&PROGRAM_IV), &v.public]);
    let extended = plan.extended(seed, v.stream());
    let c = pi2_cut(
        &recorded,
        &Inputs {
            program_iv: PROGRAM_IV,
            public: v.public,
            stream: &extended,
        },
        S32_LOG_WIDTH,
        &plan,
    );
    (v, recorded, plan, extended, c)
}

/// The side scalars the contract computes (after the side region's reads).
fn computed(plan: &CutPlan, c: &Compiled) -> Vec<F192> {
    c.public.side[plan.side.read_scalars()..].iter().map(|&x| F192::from(x)).collect()
}

#[test]
#[ignore]
fn hybrid_end_to_end() {
    let cut = Cut::from_env().unwrap_or(Cut::Hybrid22);
    vectors::deep(move || end_to_end("keccak8_rec4", cut));
}

fn end_to_end(name: &str, cut: Cut) {
    let start = std::time::Instant::now();
    let (v, _recorded, plan, extended, c) = compiled(name, cut);
    let stats = &c.finished.stats;
    println!(
        "{name} × S32 × {}: 2^{} positions, {} used; {} permutations in {} chain calls; {} ports; side: {} reads ({} B), \
         {} computed values; compiled in {:.2} s",
        cut.name(),
        stats.log_n,
        stats.positions_used,
        c.permutations,
        c.keccak_calls,
        c.finished.circuit.ports.len(),
        plan.side.reads.len(),
        plan.side.region_bytes(),
        plan.side.computed(),
        start.elapsed().as_secs_f64()
    );
    assert_eq!(c.finished.circuit.check(&c.finished.witness, &c.public), Ok(()));
    let pi1_claims: Vec<PcsClaim> = v
        .claims
        .iter()
        .map(|c| PcsClaim::decode(c).expect("a well-formed claim"))
        .collect();
    let circuit = adapt::adapt(&c.finished.circuit);
    let witness = adapt::witness(&c.finished.witness);
    let (public_input, values) = adapt::public_values_with(&c.public, &plan.side.reads);
    let calls = c.finished.circuit.calls.clone();
    let mut scalars = public_scalars(&public_input, &values);
    scalars.extend(computed(&plan, &c));
    circuit
        .check(&witness, &scalars, F192::new(3, 5, 7))
        .expect("the adapted circuit holds");
    let spec = Spec::of(&circuit);
    let setup = Setup::new(&circuit);
    let pi1_iv = c.pi1_iv;
    let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &pi1_iv, &calls);
    let iv = inst.iv;

    let start = std::time::Instant::now();
    let claim = contract::claim_of(&public_input);
    let proved = prove(&circuit, &spec, &setup, &iv, &claim, &values, &witness);
    let proving = start.elapsed().as_secs_f64();
    for (step, s) in &proved.timings {
        println!("   {s:>7.3} s  {step}");
    }
    assert_eq!(claims_hold(&proved, &setup), vec![true; spec.claims()], "the claims hold");
    let stream = proved.stream.clone();
    // The contract's computed values on the proof's calldata are the prover's (π1's chain, bit for bit).
    let data = calldata(&claim, &stream);
    let side = spec.side.as_ref().expect("a side spec");
    assert_eq!(
        side.evaluate(&data, side.base(&spec.reads)).into_iter().map(F192::from).collect::<Vec<_>>(),
        computed(&plan, &c),
        "the contract's values are π1's chain's"
    );
    let start = std::time::Instant::now();
    let (reduced, roots, openings) = open(proved, &setup);
    println!("prove {proving:.3} s, open {:.3} s", start.elapsed().as_secs_f64());
    println!("pi2 stream keccak {}", hex(&primitives::hash::hash(&stream)));
    println!("pi2 roots {} {}", hex(&roots[0]), hex(&roots[1]));
    println!("pi2 openings keccak {}", hex(&primitives::hash::hash(&openings.proofs.concat())));
    assert_eq!(
        verify_openings(circuit.log_n, &reduced, &roots, &setup.root(), setup.ood(), &openings),
        Ok(())
    );

    // The contract: the statement of π1's three claims (encoded and hashed by it) and π2's three.
    let recorded = record_verifier(&spec);
    let pi2_claims = prover::claims(circuit.log_n, &reduced, &roots, &setup.root(), setup.ood());
    let block: Vec<PcsClaim> = pi1_claims.iter().chain(&pi2_claims).cloned().collect();
    let expected = contract::expected_claims(&inst, &recorded, &reduced, &stream);
    assert_eq!(block, expected, "the contract encodes the six claims the openings prove");
    let statement = contract::run(&inst, &recorded, &data).expect("the contract returns a statement");
    assert_eq!(
        statement,
        leanvm_rec::pi2::verifier::statement(&spec, &stream, &expected),
        "the Rust verifier's statement"
    );
    assert!(contract::accepts(&inst, &recorded, &data, &block), "the six claims' statement");
    println!("pi2 statement {}", hex(&statement));
    let words = contract::parity(&inst, &recorded, &claim, &stream);
    println!("parity: the contract = the Rust verifier, {words} words");
    statement_and_calldata_attacks(&inst, &recorded, &data, &block);
    crossing_attacks(&plan, &c, &extended, &circuit, &spec, &setup, &iv, &claim);
    let framed = contract::frame(&data, &statement);
    let (accepted, execution) = contract::frame_execution(&inst, &recorded, &framed);
    assert!(accepted, "LEANPCS_VERIFIER accepts the frame with its exact gas");
    assert!(
        !contract::chain(&inst, &recorded).leanpcs_verifier(&framed, execution - 1).accepted,
        "and not with one gas less"
    );
    let pi2_opened: Vec<(PcsClaim, Vec<u8>)> =
        pi2_claims.iter().cloned().zip(openings.proofs.iter().cloned()).collect();
    let proves = |b: &[PcsClaim]| {
        evm_link::frame::block_proves(&statement, &b.iter().map(PcsClaim::encode).collect::<Vec<_>>(), |i, bytes| {
            i < 3 || pcs_claim::lean_pcs::verify(bytes, &pi2_opened[i - 3].1)
        })
    };
    assert!(proves(&block), "the block proves the statement by the six claims' openings");
    frame_attacks(&inst, &recorded, &framed);
    let with = contract::transaction_of(&framed, execution);
    let code = contract::compile_verifier(&inst, &recorded, false).code;
    println!("contract code: {} B", code.len());
    if code.len() <= 24_576 {
        let report = contract::measure(&inst, &recorded);
        print!("{}", report.table(&format!("{name} × S32 × {}", cut.name())));
    } else {
        // The phases' gas without the deployment (which EIP-170 refuses).
        let measuring = contract::compile_verifier(&inst, &recorded, true);
        let mut chain = leanvm_statement::evm::machine::Chain::default();
        chain.install(leanvm_statement::evm::machine::VERIFIER, &measuring.code);
        let outcome = chain.execute_pure(leanvm_statement::evm::machine::VERIFIER, &data, contract::AMPLE);
        let mut phases = leanvm_statement::evm::deploy::phases(&outcome.gas_by_pc, &measuring.phase_of, "past");
        phases.sort_by_key(|p| std::cmp::Reverse(p.gas));
        println!("measuring build: execution {}", outcome.execution);
        for p in phases {
            println!("   {:>7}  {}", p.gas, p.phase);
        }
    }
    // The code's bytes by phase.
    let verifying = contract::compile_verifier(&inst, &recorded, false);
    let mut by_phase: Vec<(&str, usize)> = Vec::new();
    for &phase in &verifying.phase_of {
        match by_phase.iter_mut().find(|p| p.0 == phase) {
            Some(p) => p.1 += 1,
            None => by_phase.push((phase, 1)),
        }
    }
    by_phase.sort_by_key(|p| std::cmp::Reverse(p.1));
    for (phase, bytes) in by_phase {
        println!("   code {bytes:>6} B  {phase}");
    }
    println!(
        "the proof frame: {} B (claim {}, statement 40, transcript {} B, of which the side region {} B); PIOP {} \
         (limits.execution {execution}); standard {}, floor {}: {}",
        framed.len(),
        contract::STREAM_AT,
        stream.len(),
        side.region_bytes(),
        execution - evm_link::frame::COLD_ACCOUNT_ACCESS,
        with.standard,
        with.floor,
        with.total
    );
    println!("pi2 bytecode keccak {} ({} B; EIP-170: at most 24,576)", hex(&primitives::hash::hash(&code)), code.len());
    println!(
        "BENCH {} frame={} calldata={} piop={} claims={} standard={} total={} code={}",
        cut.name(),
        framed.len(),
        stream.len(),
        execution - evm_link::frame::COLD_ACCOUNT_ACCESS,
        block.len(),
        with.standard,
        with.total,
        code.len()
    );
    if code.len() > 24_576 {
        println!("EIP-170: the contract is {} B, {} B over (docs/hybrid.md: the fix)", code.len(), code.len() - 24_576);
    }
    if let Some((_, prints, gas)) = PINS.iter().find(|p| p.0 == cut.name()) {
        assert_eq!(
            [
                hex(&primitives::hash::hash(&stream)),
                hex(&roots[0]),
                hex(&roots[1]),
                hex(&primitives::hash::hash(&openings.proofs.concat())),
                hex(&primitives::hash::hash(&code)),
            ],
            *prints,
            "{}: π2's proof and contract",
            cut.name()
        );
        assert_eq!((execution, with.standard, with.total), *gas, "{}: the gas", cut.name());
        println!("{}: pinned", cut.name());
    }
}

/// π2's proof and contract for each cut at 8 signatures: the Keccak-256 of the stream, the two roots, the Keccak-256
/// of the openings and of the bytecode; the gas (`limits.execution`, standard, paid).
#[rustfmt::skip]
const PINS: &[(&str, [&str; 5], (u64, u64, u64))] = &[
    ("hybrid-22", [
        "70c763d50ed726cfd87ab970858aa486c6550e614e1e3905246a952ff441dc94",
        "b02d216070ec984a074a8272cdeb4d027b4d2c75c2b43a97faedb07bec2195b3fe996d089d52eb6d",
        "44a78fb6da5f650932a0c73f5f36c1cc7553b070264d1dc86f29050f486fc20987fbbcb574690c47",
        "0c468194ae39fb0a2ec9db3f60bd4c8a0535bac381d3ab4335d1823a8a31fbfe",
        "da0b96404ffa78afe6e59697cf01019b4616901dd73e28eee5b83ce8cae89a3c",
    ], (68_668, 112_596, 161_288)),
    ("hybrid-21", [
        "dedb4994b82603b3e35b7c7451f7fc32a96b9f572fe9001ab32b6d25c4f432bc",
        "ed12fc8048136aac51bb161f785904b3a86afe10ca8788c14d1515fb502662c3e5fcb1ba5dfe86d2",
        "a55a926e0288393f6ac27af45748be88ec43559705d902850df09bda78a1786c6bb516d2e3f737f0",
        "104502d9a95c4d8b667476c9141dacbf162cce96393e95edfa71528bf0368fb3",
        "8e6db7d9a814967c87cee228dc7a2f88dcc54d055c2f8caa2daa066d30a4f825",
    ], (84_894, 171_446, 331_784)),
];

/// Crossing values a prover changes, proved as if honest (the public side is the calldata's), each leaving a false
/// claim: in π2's witness, a value the contract computes (a segment's challenge, its last state: the extended
/// stream's tail changed, the witness compiled on it); in the transcript, a value π2 binds that the contract reads (a
/// segment's input state, a segment's scalar: the side region's read changed, the witness honest).
#[allow(clippy::too_many_arguments)]
fn crossing_attacks(
    plan: &CutPlan,
    c: &Compiled,
    extended: &[u8],
    circuit: &leanvm_rec::pi2::circuit::Circuit,
    spec: &Spec,
    setup: &Setup,
    iv: &leanvm_statement::transcript::Iv,
    claim: &[u8],
) {
    let (_, values) = adapt::public_values_with(&c.public, &plan.side.reads);
    let honest = adapt::witness(&c.finished.witness);
    let reads = plan.side.read_scalars();
    // The computed values: the first challenge, the last one, the last state's head and its low bytes.
    let n = plan.scalars.len();
    let mut computed: Vec<usize> = vec![reads, n - 3, n - 2, n - 1];
    computed.dedup();
    for i in computed {
        let (at, len) = plan.scalars[i];
        let mut bad = extended.to_vec();
        bad[at as usize + len as usize - 1] ^= 1;
        let w = witness_on(plan, c, &bad);
        let holds = claims_hold(&prove_with(circuit, spec, setup, iv, claim, &values, &w, false), setup);
        assert!(holds.contains(&false), "computed side scalar {i} changed in π2's witness: {holds:?}");
        println!("computed value {i} changed in π2's witness: claims {holds:?}");
    }
    // The side region's reads: the first two (an input state, a scalar; or `C1`'s row counts), a root's if any, the
    // last scalar.
    let first = values.len() - plan.side.reads.len();
    let root = plan.side.reads.iter().position(|r| *r == leanvm_rec::pi2::circuit::Read::Root);
    let mut reads: Vec<usize> = [first, first + 1, values.len() - 1].into();
    reads.extend(root.map(|r| first + r));
    for j in reads {
        let mut bad = values.clone();
        bad[j] = match bad[j] {
            prover::PublicValue::Root(mut r) => {
                r[39] ^= 1;
                prover::PublicValue::Root(r)
            }
            prover::PublicValue::Scalar(x) => prover::PublicValue::Scalar(x + F192::ONE),
            prover::PublicValue::Integer(x) => prover::PublicValue::Integer(x ^ 1),
            other => panic!("a side read {other:?}"),
        };
        let holds = claims_hold(&prove_with(circuit, spec, setup, iv, claim, &bad, &honest, false), setup);
        assert!(holds.contains(&false), "side read {j} changed in the transcript: {holds:?}");
        println!("side read {j} changed in the transcript: claims {holds:?}");
    }
}

/// π2's witness compiled on another extended stream (the circuit is the same: it depends on π1's graph alone).
fn witness_on(plan: &CutPlan, c: &Compiled, extended: &[u8]) -> Vec<primitives::field::F64> {
    let v = vectors::committed("keccak8_rec4");
    let roots = vectors::setup_roots(&v);
    let recorded = leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
    let other = pi2_cut(
        &recorded,
        &Inputs {
            program_iv: PROGRAM_IV,
            public: c.public.statement,
            stream: extended,
        },
        S32_LOG_WIDTH,
        plan,
    );
    assert_eq!(
        adapt::adapt(&other.finished.circuit).digest(),
        adapt::adapt(&c.finished.circuit).digest(),
        "the same circuit"
    );
    adapt::witness(&other.finished.witness)
}

/// The contract against the statement and its calldata (as `pi2_real.rs`'s): its statement is not that of the claims
/// reordered or changed, a claim missing or appended; calldata one byte longer or shorter reverts, and every calldata
/// byte flipped at bits 0 and 7 (the side region's included) gives no statement of `block`.
fn statement_and_calldata_attacks(inst: &Instance, recorded: &contract::Recorded, data: &[u8], block: &[PcsClaim]) {
    let statement_of =
        |b: &[PcsClaim]| leanvm_rec::statement::pcs_statement(&b.iter().map(PcsClaim::encode).collect::<Vec<_>>());
    let returned = contract::run(inst, recorded, data).expect("the honest proof returns");
    let ok = |b: &[PcsClaim]| statement_of(b) == returned;
    assert!(ok(block), "the honest statement");
    for (i, j) in [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (2, 3)] {
        let mut b = block.to_vec();
        b.swap(i, j);
        assert!(!ok(&b), "claims {i} and {j} swapped");
    }
    for k in 0..block.len() {
        let mut b = block.to_vec();
        b[k].value += F192::ONE;
        assert!(!ok(&b), "claim {k}'s value changed");
        let mut b = block.to_vec();
        b[k].point[3] += F192::ONE;
        assert!(!ok(&b), "claim {k}'s point changed");
        let mut b = block.to_vec();
        b[k].ood += F192::ONE;
        assert!(!ok(&b), "claim {k}'s out-of-domain answer changed");
        for at in [0usize, 31, 32, 39] {
            let mut b = block.to_vec();
            b[k].root[at] ^= 1;
            assert!(!ok(&b), "claim {k}'s root byte {at} changed");
        }
    }
    assert!(!ok(&block[..block.len() - 1]), "a claim missing");
    let mut b = block.to_vec();
    b.push(block[0].clone());
    assert!(!ok(&b), "a claim appended");
    assert_eq!(contract::run(inst, recorded, &[data, &[0]].concat()), None, "one byte more");
    assert_eq!(contract::run(inst, recorded, &data[..data.len() - 1]), None, "one byte less");
    let chain = contract::chain(inst, recorded);
    let mut reverted = 0;
    for at in 0..data.len() {
        for bit in [0, 7] {
            let mut bad = data.to_vec();
            bad[at] ^= 1 << bit;
            let out = chain
                .execute_pure(leanvm_statement::evm::machine::VERIFIER, &bad, contract::AMPLE)
                .output
                .and_then(|o| <[u8; 40]>::try_from(o).ok());
            match out {
                None => reverted += 1,
                Some(other) => assert_ne!(other, returned, "calldata byte {at} flipped at bit {bit}"),
            }
        }
    }
    println!(
        "statement and calldata attacks rejected; every one of {} calldata bytes flipped at 2 bits rejected ({reverted} reverted)",
        data.len()
    );
}

/// `LEANPCS_VERIFIER` against the proof frame (as `pi2_real.rs`'s): its statement changed, the frame cut or extended,
/// the claim's lengths changed, a zero key, another PIOP address: rejected.
fn frame_attacks(inst: &Instance, recorded: &contract::Recorded, data: &[u8]) {
    let ok = |d: &[u8]| contract::verifies(inst, recorded, d);
    assert!(ok(data));
    let at = contract::STREAM_AT;
    for k in 0..40 {
        let mut bad = data.to_vec();
        bad[at + k] ^= 0x80;
        assert!(!ok(&bad), "statement byte {k} changed");
    }
    assert!(!ok(&data[..at + 39]), "cut inside the statement");
    assert!(!ok(&data[..data.len() - 1]), "the transcript cut");
    assert!(!ok(&[data, &[0]].concat()), "a byte appended");
    for (k, m) in [(52u8, 32u8), (20, 44), (32, 33), (60, 32), (20, 32)] {
        let mut bad = data.to_vec();
        bad[..2].copy_from_slice(&[k, m]);
        assert!(!ok(&bad), "claim lengths {k}, {m}");
    }
    let mut bad = data.to_vec();
    bad[2..22].fill(0);
    assert!(!ok(&bad), "a zero key");
    let mut bad = data.to_vec();
    bad[21] ^= 1;
    assert!(!ok(&bad), "another PIOP address");
    println!("proof frame attacks rejected");
}
