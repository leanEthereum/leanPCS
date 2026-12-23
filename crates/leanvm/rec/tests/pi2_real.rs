// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π2 on the real instance (PI2.md): the circuit compiled from π1's recorded verifier with the witness of a real
//! Keccak VM π1-rec4 proof (`leanvm_rec::PI1`; `crates/leanvm/univariate/tests/vectors/keccak128_rec4.txt`, the
//! reference shape, 128 signatures, the default; `keccak8_rec4.txt`, 8; `keccak_rec4.txt`, 400), through the adapter
//! (`pi2::adapt`), in D8t's rows of 8 (deployed) or, with `PI2_ROWS=32`, S32's (`docs/night/s32gas.md`):
//!
//! - `real_gas`: the contract's gas on the real circuits (the verifier's gas depends on the circuit alone), parity
//!   with the Rust verifier;
//! - `real_end_to_end` (`PI2_VECTOR=keccak128_rec4|keccak8_rec4|keccak_rec4`, default `keccak128_rec4`): π2's prover
//!   on the real witness, its three openings verified (`pcs_claim::lean_pcs::verify_claim`: leanPCS's `pcs_verify` by
//!   the reference verifier `lean_pcs_verifier`, what the block's openings prove), and the contract returning the
//!   statement (the EIP draft's `pcs_statement`, π2v10) of exactly its claims: π1's three (the vector's, which π1's
//!   openings prove) and π2's three; the statement is not that of any other list of claims, and flipped calldata bytes
//!   give no such statement (`statement_and_calldata_attacks`). Its gas is the frame transaction's (EIP-8141,
//!   EIP-7976's floor; without `FRAME_TX_INTRINSIC_COST` and the per-frame costs), and the proof and contract are
//!   pinned at the committed vectors (`PINS`).
//! - `dropped_claim_end_to_end`: the same on the reference proof with π2's circuit compiled within one position fewer
//!   than it uses (`compile::pi2_within`), so that it hashes `C1`'s and `C2`'s claims and the contract encodes `F`'s
//!   (the compiler drops the last claim first).
//!
//! `cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture --test-threads 1`

#![allow(clippy::needless_range_loop)]

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::{
    Compiled, Inputs, S32_LOG_WIDTH, S64_LOG_WIDTH, log_width_from_env, pi2, pi2_within,
};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::contract::{self, Instance, calldata, record_verifier, sample_stream};
use leanvm_rec::pi2::prover::{self, Setup, claims_hold, open, prove, public_scalars, verify_openings};
use leanvm_rec::pi2::verifier::{Fold, Spec};
use leanvm_statement::shapes::PROGRAM_IV;
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::F192;

/// The real circuit and witness, and π1's contract IV. π1's contract binds the vector's setup commitment `F` (its
/// third claim's, its program's and shape's own), as the proof's does.
fn real(name: &str) -> (vectors::Vector, Compiled, [u8; 32]) {
    real_within(name, None)
}

/// [`real`], compiled within `max_positions` used positions if given (`compile::pi2_within`), else as deployed
/// (`compile::pi2`).
fn real_within(name: &str, max_positions: Option<usize>) -> (vectors::Vector, Compiled, [u8; 32]) {
    let v = vectors::committed(name);
    let roots = vectors::setup_roots(&v);
    let recorded = leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let inputs = Inputs {
        program_iv: PROGRAM_IV,
        public: v.public,
        stream: &stream,
    };
    let log_width = log_width_from_env();
    let c = match max_positions {
        None => pi2(&recorded, &inputs, log_width),
        Some(max) => pi2_within(&recorded, &inputs, max, log_width),
    };
    // The free values: the limbs of π1's three 24-byte stream scalars never hashed; one more would be a value no
    // formula constrains (`tests/circuit_audit.rs` audits the circuit itself).
    assert_eq!(c.finished.stats.free_values, 9, "{name}: the free values");
    let iv = c.pi1_iv;
    (v, c, iv)
}

/// The rows' name: D8t's (8, deployed), S32's (32) or S64's (64, `docs/night/s64.md`), `S32sc` and `S64sc` with the
/// sumcheck fold (`PI2_FOLD=sumcheck`, `docs/night/s32diet.md`).
fn rows(log_row: usize) -> &'static str {
    match (log_row, Fold::from_env()) {
        (l, Fold::Values) if l == S32_LOG_WIDTH as usize => "S32",
        (l, Fold::Sumcheck) if l == S32_LOG_WIDTH as usize => "S32sc",
        (l, Fold::Values) if l == S64_LOG_WIDTH as usize => "S64",
        (l, Fold::Sumcheck) if l == S64_LOG_WIDTH as usize => "S64sc",
        (_, Fold::Values) => "D8t",
        (_, Fold::Sumcheck) => "D8tsc",
    }
}

fn peak_memory() -> String {
    format!("peak RSS {:.2} GB", bench_harness::peak_rss_bytes() as f64 / 1e9)
}

fn gas(name: &str) {
    let (_, c, pi1_iv) = real(name);
    let circuit = adapt::adapt(&c.finished.circuit);
    let spec = Spec::of(&circuit).with_fold(&circuit, Fold::from_env());
    let terms: usize = spec
        .groups
        .iter()
        .map(|g| g.formula.lin.terms.len() + 2 * g.formula.products.len())
        .sum();
    let products: usize = spec.groups.iter().map(|g| g.formula.products.len()).sum();
    println!(
        "{name} × {}: 2^{} positions, {} pairs ({} pull-less, the holes), {} groups ({} formula terms, {} products), blocks up to 2^{} rows, {} public terms, {} reads; π1: {} calls",
        rows(circuit.log_row),
        circuit.log_n,
        circuit.pairs.len(),
        spec.pull_less.len(),
        spec.groups.len(),
        terms,
        products,
        spec.max_log_rows(),
        circuit.public.len(),
        circuit.reads.len(),
        c.finished.circuit.calls.len()
    );
    // The setup commitment does not change the gas: a placeholder, as the univariate contract's reports.
    let inst = Instance::new(
        &circuit,
        &spec,
        [0x44; 40],
        F192::new(5, 6, 7),
        &pi1_iv,
        &c.finished.circuit.calls,
    );
    let recorded = record_verifier(&spec);
    let report = contract::measure(&inst, &recorded);
    print!(
        "{}",
        report.table(&format!("{name} × {} (real circuit)", rows(circuit.log_row)))
    );
    let stream = sample_stream(recorded.stream_len, 13);
    contract::parity(&inst, &recorded, &contract::claim_of(&[0x5a; 32]), &stream);
    println!("parity\n");
}

#[test]
#[ignore]
fn real_gas() {
    vectors::deep(|| {
        gas("keccak8_rec4");
        gas("keccak128_rec4");
        gas("keccak_rec4");
    });
}

/// The contract against the statement and its calldata, on the real proof (`data`: the resolved claim, then the
/// transcript; `block` the six claims the block's openings prove, π1's three then π2's three): its statement is not
/// that of the claims reordered, any claim's value, point, out-of-domain answer or root changed, a claim missing or
/// appended; calldata one byte longer or shorter reverts, and every calldata byte flipped at bits 0 and 7 (the resolved
/// claim's lengths, key and message, every hash, root and scalar of the transcript) gives no statement of `block`.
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
    let longer = [data, &[0]].concat();
    assert_eq!(contract::run(inst, recorded, &longer), None, "one byte more");
    assert_eq!(
        contract::run(inst, recorded, &data[..data.len() - 1]),
        None,
        "one byte less"
    );
    let mut reverted = 0;
    for at in 0..data.len() {
        for bit in [0, 7] {
            let mut bad = data.to_vec();
            bad[at] ^= 1 << bit;
            match contract::run(inst, recorded, &bad) {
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

/// `LEANPCS_VERIFIER` against the proof frame (`data`, honest): its statement changed at any byte, the frame cut into
/// its statement or extended, the claim's lengths changed, a zero key, the PIOP at another address (no code there):
/// rejected.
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
    // A nonempty `piop_key` (the key's 12 bytes after the address): the contract reverts, the Rust verifier rejects.
    let input = [&data[..at], &data[at + 40..]].concat();
    for k in 22..at - 32 {
        let mut bad = data.to_vec();
        bad[k] = 1;
        assert!(!ok(&bad), "piop_key byte {k}");
        let mut bad = input.clone();
        bad[k] = 0x80;
        assert_eq!(contract::run(inst, recorded, &bad), None, "piop_key byte {k}");
        assert_eq!(
            leanvm_rec::pi2::verifier::verify(
                inst.spec,
                &inst.iv,
                &bad[..at],
                &bad[at..],
                leanvm_statement::transcript::Checks::Enforce
            )
            .err(),
            Some(leanvm_statement::VerifierError::RecClaim),
            "piop_key byte {k}"
        );
    }
    let mut bad = data.to_vec();
    bad[21] ^= 1;
    assert!(!ok(&bad), "another PIOP address");
    println!("proof frame attacks rejected (40 statement bytes, cuts, lengths, key, a nonempty piop_key)");
}

#[test]
#[ignore]
fn real_end_to_end() {
    bench_harness::init_tracing_from_env();
    let name = std::env::var("PI2_VECTOR").unwrap_or_else(|_| leanvm_rec::PI1_VECTOR_128.into());
    vectors::deep(move || end_to_end(&name, None));
}

/// The reference proof end to end with `F`'s claim encoded by the contract instead of hashed in the circuit: π2's
/// circuit compiled within one position fewer than it uses with π1's three claims hashed, so that the compiler drops
/// the last (`compile::pi2_within`).
#[test]
#[ignore]
fn dropped_claim_end_to_end() {
    vectors::deep(|| {
        let name = leanvm_rec::PI1_VECTOR_128;
        let (_, full, _) = real(name);
        assert_eq!(full.finished.circuit.hashed, [0, 1, 2]);
        let positions = full.finished.stats.positions_used;
        drop(full);
        end_to_end(name, Some(positions - 1));
    });
}

/// π2's proof of π1's real proof `name`, its openings and the contract, π2's circuit compiled within `max_positions`
/// used positions if given ([`real_within`]).
fn end_to_end(name: &str, max_positions: Option<usize>) {
    let start = std::time::Instant::now();
    let (v, c, pi1_iv) = real_within(name, max_positions);
    if max_positions.is_some() {
        assert_eq!(c.finished.circuit.hashed, [0, 1], "the last claim dropped first");
    }
    let compiled = start.elapsed().as_secs_f64();
    assert_eq!(c.finished.circuit.check(&c.finished.witness, &c.public), Ok(()));
    // π1's claims as the block proves them: the vector's, on the commitments π1's prover made (written from its
    // output), not on whatever a contract encodes.
    let pi1_claims: Vec<PcsClaim> = v
        .claims
        .iter()
        .map(|c| PcsClaim::decode(c).expect("a well-formed claim"))
        .collect();
    let circuit = adapt::adapt(&c.finished.circuit);
    let witness = adapt::witness(&c.finished.witness);
    let (public_input, values) = adapt::public_values(&c.public);
    drop(c.expanded);
    let calls = c.finished.circuit.calls.clone();
    circuit
        .check(&witness, &public_scalars(&public_input, &values), F192::new(3, 5, 7))
        .expect("the adapted circuit holds");
    let spec = Spec::of(&circuit).with_fold(&circuit, Fold::from_env());
    println!(
        "{name} × {}: compiled, adapted, checked in {:.1} s (the compile, which a proof's witness needs, {compiled:.2} s); {}",
        rows(circuit.log_row),
        start.elapsed().as_secs_f64(),
        peak_memory()
    );
    let start = std::time::Instant::now();
    let setup = Setup::new(&circuit);
    let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &pi1_iv, &calls);
    let iv = inst.iv;
    assert_eq!(
        iv,
        prover::iv(&pi1_iv, &circuit.digest(), &setup.root(), setup.ood(), circuit.log_n)
    );
    println!("setup committed in {:.1} s", start.elapsed().as_secs_f64());

    let start = std::time::Instant::now();
    let claim = contract::claim_of(&public_input);
    let proved = prove(&circuit, &spec, &setup, &iv, &claim, &values, &witness);
    let proving = start.elapsed().as_secs_f64();
    for (step, s) in &proved.timings {
        println!("   {s:>7.2} s  {step}");
    }
    assert_eq!(
        claims_hold(&proved, &setup),
        vec![true; spec.claims()],
        "the claims hold on the stacks"
    );
    let stream = proved.stream.clone();
    let start = std::time::Instant::now();
    let (reduced, roots, openings) = open(proved, &setup);
    let opening = start.elapsed().as_secs_f64();
    println!("prove {proving:.3} s, open {opening:.3} s; {}", peak_memory());
    // The proof's fingerprint: a change of the prover that keeps the proof keeps these lines.
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    println!("pi2 stream keccak {}", hex(&primitives::hash::hash(&stream)));
    println!("pi2 roots {} {}", hex(&roots[0]), hex(&roots[1]));
    println!(
        "pi2 openings keccak {}",
        hex(&primitives::hash::hash(&openings.proofs.concat()))
    );
    // The openings' sizes, as leanPCS's verifier reads them.
    let bytes = |p: &Vec<u8>| p.len();
    println!(
        "pi2 openings W, setup, Q: {:?} bytes",
        openings.proofs.iter().map(bytes).collect::<Vec<_>>()
    );
    assert_eq!(
        verify_openings(circuit.log_n, &reduced, &roots, &setup.root(), setup.ood(), &openings),
        Ok(())
    );

    // The contract: it returns the statement of π1's three claims (the vector's, which π1's openings prove) and π2's
    // three (the proof's commitments, its reduction's claims), in order.
    let recorded = record_verifier(&spec);
    let pi2_claims = prover::claims(circuit.log_n, &reduced, &roots, &setup.root(), setup.ood());
    let block: Vec<PcsClaim> = pi1_claims.iter().chain(&pi2_claims).cloned().collect();
    let expected = contract::expected_claims(&inst, &recorded, &reduced, &stream);
    let hashed_count = block.len() - expected.len();
    assert_eq!(
        &block[hashed_count..],
        &expected[..],
        "the claims from π2's public data and reduction are the block's"
    );
    let hashes = leanvm_rec::pi2::verifier::claim_hashes(&spec, &stream);
    assert_eq!(
        hashes,
        block[..hashed_count]
            .iter()
            .map(|c| leanvm_rec::statement::claim_hash(&c.encode()))
            .collect::<Vec<_>>(),
        "the transcript's claim hashes are those of the vector's claims"
    );
    println!(
        "π1's claims hashed in π2's circuit: {hashed_count}; the contract encodes {}",
        expected.len()
    );
    let data = calldata(&claim, &stream);
    println!("pi2 calldata keccak {}", hex(&primitives::hash::hash(&data)));
    let statement = contract::run(&inst, &recorded, &data).expect("the contract returns a statement");
    assert_eq!(
        statement,
        leanvm_rec::pi2::verifier::statement(&spec, &stream, &expected),
        "the Rust verifier's statement"
    );
    assert!(
        contract::accepts(&inst, &recorded, &data, &block),
        "the statement of the six claims the openings prove"
    );
    println!("pi2 statement {}", hex(&statement));
    contract::parity(&inst, &recorded, &claim, &stream);
    statement_and_calldata_attacks(&inst, &recorded, &data, &block);
    // The proof frame `claim || statement || transcript`: `LEANPCS_VERIFIER` (the mock machine's) accepts it with exactly
    // the gas its PIOP takes, not one less; its dependency is the statement, which the block proves by the six claims'
    // openings (π2's three verified here by `lean_pcs_verifier`; π1's the vector's, which π1's openings prove).
    let framed = contract::frame(&data, &statement);
    assert_eq!(evm_link::frame::statement(&framed), Some(statement));
    let (accepted, execution) = contract::frame_execution(&inst, &recorded, &framed);
    assert!(accepted, "LEANPCS_VERIFIER accepts the frame with its exact gas");
    assert!(
        !contract::chain(&inst, &recorded)
            .leanpcs_verifier(&framed, execution - 1)
            .accepted,
        "and not with one gas less"
    );
    let pi2_opened: Vec<(PcsClaim, Vec<u8>)> = pi2_claims
        .iter()
        .cloned()
        .zip(openings.proofs.iter().cloned())
        .collect();
    let proves = |b: &[PcsClaim]| {
        let pi1 = b.len() - pi2_opened.len();
        evm_link::frame::block_proves(
            &statement,
            &b.iter().map(PcsClaim::encode).collect::<Vec<_>>(),
            |i, bytes| i < pi1 || pcs_claim::lean_pcs::verify(bytes, &pi2_opened[i - pi1].1),
        )
    };
    assert!(
        proves(&block),
        "the block proves the statement by the six claims' openings"
    );
    let mut wrong = block.clone();
    wrong[4].value += F192::ONE;
    assert!(!proves(&wrong), "a π2 claim changed: its opening does not prove it");
    frame_attacks(&inst, &recorded, &framed);
    let zero = framed.iter().filter(|&&b| b == 0).count();
    let with = contract::transaction_of(&framed, execution);
    println!(
        "the proof frame: {} B ({zero} zero; claim {}, statement 40, transcript {} B); PIOP {} (limits.execution {execution}); \
         with PCS_GAS: standard {}, floor {}: {}",
        framed.len(),
        contract::STREAM_AT,
        stream.len(),
        execution - evm_link::frame::COLD_ACCOUNT_ACCESS,
        with.standard,
        with.floor,
        with.total
    );
    println!(
        "end to end: π1's real proof → π2's proof ({} B of transcript) → the contract returns the statement of its {} claims",
        stream.len(),
        block.len(),
    );
    let code = contract::compile_verifier(&inst, &recorded, false).code;
    println!(
        "pi2 bytecode keccak {} ({} B; EIP-170: at most 24,576)",
        hex(&primitives::hash::hash(&code)),
        code.len()
    );
    let rows = rows(circuit.log_row);
    // S64's contract is over EIP-170 (`docs/night/s64.md`: measured, not deployable); every other fits.
    if circuit.log_row == S64_LOG_WIDTH as usize {
        println!(
            "{name} × {rows}: the contract is over EIP-170 ({} B): it does not deploy",
            code.len()
        );
    } else {
        assert!(code.len() <= 24_576, "the contract fits EIP-170");
    }
    // The EIP draft's table (`bench.sh` reads this line).
    println!(
        "BENCH leanvm rows={rows} frame={} calldata={} piop={} claims={} standard={} total={} code={}",
        framed.len(),
        stream.len(),
        execution - evm_link::frame::COLD_ACCOUNT_ACCESS,
        block.len(),
        with.standard,
        with.total,
        code.len()
    );
    // The proof and its contract pinned at the committed vectors (`PINS`), so that a change to how the provers or the
    // compiler compute cannot change a byte of what is proved or deployed.
    if let Some((_, _, prints, gas)) = PINS
        .iter()
        .find(|p| (p.0, p.1) == (name, rows))
        .filter(|_| max_positions.is_none())
    {
        assert_eq!(
            [
                hex(&primitives::hash::hash(&stream)),
                hex(&roots[0]),
                hex(&roots[1]),
                hex(&primitives::hash::hash(&openings.proofs.concat())),
                hex(&primitives::hash::hash(&code)),
            ],
            *prints,
            "{name} × {rows}: π2's proof and contract"
        );
        assert_eq!(
            (execution, with.standard, with.total),
            *gas,
            "{name} × {rows}: π2's proof frame gas"
        );
        println!("{name} × {rows}: pinned");
    }
}

/// π2's proof and contract at the committed vectors, by vector and rows: the Keccak-256 of its stream, its two roots,
/// the Keccak-256 of its openings and of its contract's bytecode (which binds π2's setup commitment), and its gas
/// (`limits.execution`, standard, paid). D8t's at 128 signatures re-pinned 2026-12-19 for π2v10 (π1's claims hashed
/// one by one with the EIP draft's tag, the seed over the resolved claim, the statement returned;
/// `docs/night/eipfaithful.md`), its openings 2026-12-21 for leanPCS's WHIR shape (`crates/upstream/README.md`), all
/// 2026-12-22 for `h40`'s 32-byte tag (`evm_link::wire::tag32`); S32's and the 8-signature vector's pinned 2026-12-22.
#[rustfmt::skip]
const PINS: &[(&str, &str, [&str; 5], (u64, u64, u64))] = &[
    ("keccak128_rec4", "D8t", [
        "c93b9b4a17093a5bbcc0ccd70b0bea13796dd81d7ca75140dfa83944adf420fd",
        "cbee70b2c1150ca506873dc8d243fdb634f42151edb4fe1a3babf521b616a2f9134e29a81ec89307",
        "6c2efbd382e85c2b1e88da49ca7edd01acc6de5f9abcee595512eaaf35a62d31726a2432804d6fdb",
        "ab9f9b3e6a35f80e354e5feaf275bf018d1862409bb72cdc5e87b07606f4406d",
        "fdd8efcb3575e20e11d8a261326baac26f13f1fbb8568623a242c194bb9d665c",
    ], (24_348, 38_096, 41_480)),
    ("keccak128_rec4", "S32", [
        "b359598c179fc67a558b0340324a621387412152146e7bbfbf52580d51c82c55",
        "9363df70f4e11a619c3489dffe108aa3b2bac401353c549a32c6a36e41a85ae4fd78e9ef73a7b64a",
        "e9249d71357c986adb7ab37600b8807aeea5b68adb7b6ffce84518402a11831086b092349b722d16",
        "6073d9435ea2d47020eb7eeb288901966c7801bbc180dd3a86914a2c9b8e20c0",
        "1e68575841de6d63e104c50352ac5ea1787b3c4a422e7bb3aef76a78270e6d7c",
    ], (51_971, 74_935, 78_344)),
    ("keccak8_rec4", "D8t", [
        "1a98876d9d84932f48abd1b6a1f8f33b5ebb0a24b7bf748f4a8d654cbaa1d222",
        "5e75d7b9966b32e4971fa78e158611e5a294768b557e23b3ee0a2f93efd0e20c41198306a948eac1",
        "0efb921d1bce96b78ca7173b3ae8a8cc0b68f4b8a747fbcd27038d3cfb22ee93ca526e4eeb2ec3bd",
        "5fc070028a13caf0061e7b563bdcc52181662b5edc564a82c7b70d4a556725c6",
        "2857160a38d04a9274a045ceed327e742d4cb24ca9648bfa8c97dbe5145c7c49",
    ], (21_806, 35_554, 41_480)),
    ("keccak8_rec4", "S32", [
        "2b631fb484853d4ca44149e257c9fce2adc6b3e46535d6da44986d32043365b9",
        "6ef09faa1be27e6e3afd1b80144ce7a9bdf2a6685cf51bf100b7fe7b1b6f427371a2d175f3a38bb3",
        "ad76cf2ce2636dcb6dec8f7505afc0dbae4e07ad6368942426a8b41944574e6a04f0423244a0e8cb",
        "a4c187bcb9a485e0819bb265a1f6c125a0164cf2b5d6a5f06e08c61871a54179",
        "a3826066d3d4a3d771e106504b40fb4a0c30cb6064943ee6cced2a4ad9439c60",
    ], (51_739, 74_703, 78_344)),
    // S32 with the sumcheck fold (`PI2_FOLD=sumcheck`, `docs/night/s32diet.md`), pinned 2026-12-23.
    ("keccak8_rec4", "S32sc", [
        "a01c7928379d806f3211ed7f42054f26d4328b3ac387f4cd87b22f974ac245c2",
        "6ef09faa1be27e6e3afd1b80144ce7a9bdf2a6685cf51bf100b7fe7b1b6f427371a2d175f3a38bb3",
        "3edb012568169f48cb34bdf6d53fba5dcc0b3b5ff58bb4d7dcdfee1a23baca800bb149a7a9ef597d",
        "74871ba0c2ad8346655c15a29de699f57dde894e037184ad6c1029403012c7da",
        "75f8ac9b4c7a8eeec65e9a4e212a8b8b5e70ee8f2a15a6cf218151ad64756f35",
    ], (39_930, 59_438, 64_520)),
    // S64 with the sumcheck fold (`PI2_ROWS=64 PI2_FOLD=sumcheck`, `docs/night/s64.md`; its contract over EIP-170),
    // pinned 2026-12-23.
    ("keccak8_rec4", "S64sc", [
        "ac2590d4fea15cfdae06708cbbb40dddb88cb7e7792e2004c2eb6360862e8a8a",
        "e07b07c55df35b471ddaea123aca1e8dd73128b6cef75a701f1ed7660a43eef813ce98de1fc0cdeb",
        "a05dd8637387da3c251642e55dc9337568601dde26b7d38c9aee6df97f5e121a1b46470097b942a1",
        "e97a6dec09718feabaade38337ee0756281e4506b2bbd7ec2ef9123d0884d9bd",
        "8c9c1de848c04ffe4d51cd30bd27ad8d7f7a59af24aacaf5879959d6b1799f75",
    ], (62_959, 84_003, 84_003)),
];
