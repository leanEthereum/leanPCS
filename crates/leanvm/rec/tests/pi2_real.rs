// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π2 on the real instance (docs/recursion.md): the circuit compiled from π1's recorded verifier with the witness of a real
//! Keccak VM π1-rec4 proof (`leanvm_rec::PI1`; `crates/leanvm/univariate/tests/vectors/keccak128_rec4.txt`, the
//! reference shape, 128 signatures, the default; `keccak8_rec4.txt`, 8; `keccak_rec4.txt`, 400), through the adapter
//! (`pi2::adapt`), in D8t's rows of 8 (deployed) or, with `PI2_ROWS=32`, S32's with the block fold
//! (`docs/recursion.md`):
//!
//! - `real_gas`: the contract's gas on the real circuits (the verifier's gas depends on the circuit alone), parity
//!   with the Rust verifier;
//! - `real_end_to_end` (`PI2_VECTOR=keccak128_rec4|keccak8_rec4|keccak_rec4`, default `keccak128_rec4`): π2's prover
//!   on the real witness, its openings verified (`pcs_claim::lean_pcs::verify_claim`: leanPCS's `pcs_verify` by
//!   the reference verifier `lean_pcs_verifier`, what the block's openings prove), and the contract returning the
//!   statement (the EIP draft's `pcs_statement`) of exactly its claims: π1's three (the vector's, which π1's
//!   openings prove) and π2's three; the statement is not that of any other list of claims, and flipped calldata bytes
//!   give no such statement (`statement_and_calldata_attacks`). Its gas is the frame transaction's (EIP-8141,
//!   EIP-7976's floor; without `FRAME_TX_INTRINSIC_COST` and the per-frame costs), and the proof and contract are
//!   pinned at the committed vectors (`PINS`).
//! - `real_block_fold` (S32 whatever `PI2_ROWS`; `PI2_VECTOR`, default `keccak8_rec4`): the block fold on the real
//!   circuit, whose formulas are planned as shared atoms (`verifier::SumPlan`): `P(0) + P(1) = Θ` against the cells'
//!   cube formula on random values, `P` a cubic; a prover sending a false `Θ`, a broken witness proved honestly, and
//!   both: a false claim each (the setup's or `Q`'s).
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

use leanvm_rec::circuit::compile::{Compiled, Inputs, S32_LOG_WIDTH, log_width_from_env, pi2, pi2_within};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::contract::{self, Instance, calldata, record_verifier, sample_stream};
use leanvm_rec::pi2::prover::{self, Setup, claims_hold, open, prove, public_scalars, verify_openings};
use leanvm_rec::pi2::verifier::Spec;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::Iv;
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::F192;

/// The real circuit and witness, and π1's contract IV. π1's contract binds the vector's setup commitment `F` (its
/// third claim's, its program's and shape's own), as the proof's does.
fn real(name: &str) -> (vectors::Vector, Compiled, Iv) {
    real_within(name, None)
}

/// [`real`], compiled within `max_positions` used positions if given (`compile::pi2_within`), else as deployed
/// (`compile::pi2`).
fn real_within(name: &str, max_positions: Option<usize>) -> (vectors::Vector, Compiled, Iv) {
    real_rows(name, max_positions, log_width_from_env())
}

/// [`real_within`] in the rows `log_width`.
fn real_rows(name: &str, max_positions: Option<usize>, log_width: u8) -> (vectors::Vector, Compiled, Iv) {
    let v = vectors::committed(name);
    let roots = vectors::setup_roots(&v);
    let recorded = leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let inputs = Inputs {
        program_iv: PROGRAM_IV,
        public: v.public,
        stream: &stream,
    };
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

/// The rows' name: D8t's (8, deployed) or S32's (32, with the block fold).
fn rows(log_row: usize) -> &'static str {
    if log_row == S32_LOG_WIDTH as usize {
        "S32"
    } else {
        "D8t"
    }
}

fn peak_memory() -> String {
    format!("peak RSS {:.2} GB", bench_harness::peak_rss_bytes() as f64 / 1e9)
}

fn gas(name: &str) {
    let (_, c, pi1_iv) = real(name);
    let circuit = adapt::adapt(&c.finished.circuit);
    let spec = Spec::of(&circuit);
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
    let spec = Spec::of(&circuit);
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
    assert!(code.len() <= 24_576, "the contract fits EIP-170");
    let rows = rows(circuit.log_row);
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
/// `docs/frame.md`), its openings 2026-12-21 for leanPCS's WHIR shape (`crates/upstream/README.md`), all
/// 2026-12-22 for `h40`'s 32-byte tag (`evm_link::wire::tag32`); the 8-signature vector's pinned 2026-12-22; S32's
/// 2026-12-23, with the block fold (`docs/recursion.md`); all 2026-12-25 for π1-rec4's wide batch challenges (`docs/pi1.md`),
/// and again 2026-12-25 for `h40` as SHAKE256-320 (the circuit's claim hashes, the contract's statement on KECCAKF1600)
/// and for π2v11 (π1's and π2's transcripts on the SHAKE256 chain with a 40-byte state, `docs/pi1.md` §4), the PIOP
/// at an address of 20 nonzero bytes (`evm_link::machine::VERIFIER`); the contracts 2026-12-26 for the given claim
/// hashes absorbed from calldata (`evm_link::assemble`).
#[rustfmt::skip]
const PINS: &[(&str, &str, [&str; 5], (u64, u64, u64))] = &[
    ("keccak128_rec4", "D8t", [
        "5299a7850afd7799da295214e6af75947fd78df827011a65cdb3b4655117b486",
        "00ba3946e2881bbc46da9c6fcfb66872a4008e412fdbb312bb10f32f183519b6f8e847469228686c",
        "23fb9a025e86cc2ca14cb330b97cd8c5436f506d2789fabe04d68f7905b6c9fdcdf317e6ef91ea53",
        "4a94f6e38c59dea2d2d09dc660e69a5aa1b86be4f91ba31d4e296bff23dde258",
        "58c8bf1a15ce7c842f7304e46eb462632f1b15e17c4ce748d1d5fdcbfc34cc9b",
    ], (24_722, 38_698, 41_480)),
    ("keccak8_rec4", "D8t", [
        "c67ca6d530339c71f71308a69cdb5ea3f02663779c163a39261931fa062655ab",
        "a2beef3bd0e2ed99e97d7843df6173acf8bb2035b31a6280b38b806e0d8bcad802ea00f152631051",
        "b85adfcdfd4254e56f20aaac2d519401f032a560a278695ae59163b4ef548882569bad00d95279f3",
        "e3d9d7b9856e03ca93225df16f94ba78a55e4be150d7123699d1f48ee4a6a7c9",
        "10bf1674927002464f58a568de8ec47241d701061fc14ef39f9c415a3518e1d5",
    ], (23_914, 37_890, 41_480)),
    ("keccak128_rec4", "S32", [
        "2e54cddb084499c8b00c446653f7b502d8cb971fc1a64debc61303cd9d4e67d0",
        "bec8a70ef8f0d14db3166a30707493dbcb55a2c02b949f5ecafa1f8ad74ebf44ac764a236d70d573",
        "16f6cca147625ec16ac8513c02777485687a8882b0fb65bbdb30e4165944211af14d71b0bb016708",
        "6820d15d3e8b364a213d47264f2a205988eb15975a2101b4fb28d73d4b789c41",
        "5b447109d56f4a7214712d6597ee8bdcf116c537f5c3e757821a3bc312052ffd",
    ], (41_984, 60_184, 60_184)),
    ("keccak8_rec4", "S32", [
        "a8bf91c8d19b086c6c4e1fbc495ee0cd9f0bc22746c1177b3f676c2f194671be",
        "f5f82da8a6022b4e3136443053839008a8da9f20e7787251db7f3009f23622f889ce0cb8048e2810",
        "6a11c227b94c725575763fc192f5aed084f0430168943a58e7633bee93c34094e031da47fa64a1e0",
        "c24f2d4200ad1e75cd6e29918d3ce883d34394080d96aadbff28dc9dda56a957",
        "b6b40f7bd62a2d8e5609fd433b0c00a6abd325a4cf5940cbbf404da5616e8b1d",
    ], (41_760, 59_960, 59_960)),
];

/// Positions whose value nothing constrains: spare self-loops no formula reads.
fn unconstrained(circuit: &leanvm_rec::pi2::circuit::Circuit) -> Vec<bool> {
    let pair_of = circuit.pair_of();
    let width = circuit.width();
    let mut read = vec![false; circuit.n()];
    for (i, &p) in pair_of.iter().enumerate() {
        if p != leanvm_rec::pi2::circuit::NONE {
            let row = i & !(width - 1);
            for c in circuit.formulas[circuit.pairs[p as usize].formula].cells() {
                read[row + c] = true;
            }
        }
    }
    (0..circuit.n())
        .map(|i| pair_of[i] == leanvm_rec::pi2::circuit::NONE && circuit.sigma[i] as usize == i && !read[i])
        .collect()
}

/// The block fold on the real S32 circuit (`docs/recursion.md`, §6), whose groups are mostly planned as sums of shared
/// atoms, so that `pushes_weighted`'s planned branch with the constants' weight is the one exercised: `P(0) + P(1) =
/// Θ` on random fold values with the row's cells by the cube formula (`cell c = Σ_k a_k eq(k, y(c))`), `P` a cubic;
/// then a false `Θ` (`Cheat::ShiftTheta`), a broken witness proved honestly, and both, each leaving a false claim.
#[test]
#[ignore]
fn real_block_fold() {
    use leanvm_rec::pi2::prover::{Cheat, prove_cheating};
    use leanvm_rec::pi2::verifier::{
        Fold, at_t, block_atoms, block_cells, inverse, pushes_bilinear, pushes_weighted, theta_coefficients,
    };
    use leanvm_statement::field::E;
    use primitives::field::F64;
    use quotient::domain::point;
    let name = std::env::var("PI2_VECTOR").unwrap_or_else(|_| "keccak8_rec4".into());
    vectors::deep(move || {
        let (_, c, pi1_iv) = real_rows(&name, None, S32_LOG_WIDTH);
        let circuit = adapt::adapt(&c.finished.circuit);
        let witness = adapt::witness(&c.finished.witness);
        let (public_input, values) = adapt::public_values(&c.public);
        let calls = c.finished.circuit.calls.clone();
        drop(c);
        let spec = Spec::of(&circuit);
        assert_eq!(spec.fold, Fold::Block, "rows of 32 take the block fold");
        let plan = spec.sums.as_ref().expect("rows of 32 plan their formulas");
        let planned = plan.groups.iter().filter(|g| g.is_some()).count();
        println!(
            "{name} × S32: {} groups, {planned} planned ({} products, {} shared sums), κ {}",
            spec.groups.len(),
            plan.products.len(),
            plan.pairs.len(),
            spec.kappa.len()
        );
        assert!(
            planned > 0 && !plan.products.is_empty(),
            "the planned branch is exercised"
        );

        // The identity on random values.
        let r = spec.log_row;
        let (n, half) = (1usize << r, 1usize << (r - 1));
        let public: Vec<E> = public_scalars(&public_input, &values)
            .into_iter()
            .map(E::from)
            .collect();
        let mut seed = 0x5eed_b10c_f01d_0001u64;
        let mut rnd = move || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed ^ (seed >> 29)
        };
        let mut re = move || E::new(rnd(), rnd(), rnd());
        let one = E::new(1, 0, 0);
        for round in 0..4 {
            let (alpha, gamma, t, sigma) = (re(), re(), re(), re());
            let a: Vec<E> = (0..n).map(|_| re()).collect();
            let at = at_t(&spec, &public, alpha, gamma, t);
            let cells: Vec<E> = (0..n)
                .map(|c| {
                    let y: Vec<E> = (0..r).map(|l| at.w[l] + E::new(point(c >> l).0, 0, 0)).collect();
                    (0..n).fold(E::default(), |acc, k| {
                        acc + a[k] * (0..r).fold(one, |e, l| e * if k >> l & 1 == 1 { y[l] } else { one + y[l] })
                    })
                })
                .collect();
            let (num, den) = pushes_bilinear(&spec, &at, &cells, &cells);
            let (x, y) = theta_coefficients(&at, alpha, t, sigma, den);
            let theta = x * cells[0] + y * num;
            let p_at = |mu: E| {
                let b: Vec<E> = (0..half)
                    .map(|k| a[k] + (at.w[r - 1] + mu) * (a[k] + a[k + half]))
                    .collect();
                let u = block_cells(&at.w, &b);
                let (p, konst) = block_atoms(&u, mu);
                let (num, den2) = pushes_weighted(&spec, &at, &p, &u, Some(konst));
                assert!(den2 == den, "B reads no cell");
                x * p[0] + y * num
            };
            assert!(
                p_at(E::default()) + p_at(one) == theta,
                "round {round}: P(0) + P(1) = Θ"
            );
            let g = E::new(2, 0, 0);
            let xs = [E::default(), one, g, g + one];
            let ys = xs.map(&p_at);
            let z = re();
            let mut want = E::default();
            for i in 0..4 {
                let mut term = ys[i];
                for j in 0..4 {
                    if j != i {
                        term = term * (z + xs[j]) * inverse(xs[i] + xs[j]);
                    }
                }
                want += term;
            }
            assert!(want == p_at(z), "round {round}: P is a cubic");
        }
        println!("P(0) + P(1) = Θ and P cubic on the real spec, 4 random rounds");

        // The cheats.
        let setup = Setup::new(&circuit);
        let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &pi1_iv, &calls);
        let claim = contract::claim_of(&public_input);
        let prove_as = |w: &[F64], cheat: Cheat| {
            claims_hold(
                &prove_cheating(&circuit, &spec, &setup, &inst.iv, &claim, &values, w, false, cheat),
                &setup,
            )
        };
        assert_eq!(prove_as(&witness, Cheat::None), [true; 3], "the honest proof");
        for e in [F192::new(1, 0, 0), F192::new(0, 7, 3)] {
            assert_eq!(
                prove_as(&witness, Cheat::ShiftTheta(e)),
                [true, false, false],
                "Θ + {e:?}"
            );
        }
        let free = unconstrained(&circuit);
        let mut bad = witness.clone();
        // A position in the middle of the circuit (a Keccak-f row's), and the last constrained one.
        for i in [
            (circuit.n() / 2..circuit.n())
                .find(|&i| !free[i])
                .expect("a constrained position"),
            (0..circuit.n())
                .rev()
                .find(|&i| !free[i])
                .expect("a constrained position"),
        ] {
            bad.clone_from(&witness);
            bad[i] += F64(3);
            assert_eq!(prove_as(&bad, Cheat::None), [true, true, false], "position {i} broken");
            assert_eq!(
                prove_as(&bad, Cheat::ShiftTheta(F192::new(0, 0, 5))),
                [true, false, false],
                "position {i} broken, Θ off"
            );
        }
        println!("a false Θ, a broken witness and both: a false claim each");
    });
}
