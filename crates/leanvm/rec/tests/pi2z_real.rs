// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The sumcheck π2 (`leanvm_rec::pi2z`, `docs/pi2z.md`) on the real instance: π2's circuit compiled from π1's
//! recorded verifier with the witness of a committed real π1-rec4 proof (`PI2_VECTOR`, default `keccak8_rec4`), in
//! S32's rows (`PI2_ROWS=32`) or D8t's (default), as `tests/pi2_real.rs`'s `real_end_to_end` for the quotient π2:
//! π2's openings verified by `lean_pcs_verifier`, the contract returning the statement of exactly the claims they and
//! π1's openings prove, `LEANPCS_VERIFIER` accepting with exactly its `limits.execution`, the statement and frame
//! attacks, every calldata byte flipped at bits 0 and 7 rejected, a broken witness and a public value changed leaving
//! a false claim; its gas (the `BENCH` line) and its pins.
//!
//! `PI2_ROWS=32 PI2_VECTOR=keccak8_rec4 cargo test --release -p leanvm_rec --test pi2z_real -- --ignored --nocapture`

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::{Inputs, S32_LOG_WIDTH, log_width_from_env, pi2};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::contract::{self, Instance, calldata, record_verifier};
use leanvm_rec::pi2::prover::{iv, public_scalars};
use leanvm_rec::pi2::verifier::Spec;
use leanvm_rec::pi2z::prover::{Setup, claims, claims_hold, open, prove, verify_openings};
use leanvm_statement::shapes::PROGRAM_IV;
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::{F64, F192};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn peak_memory() -> String {
    format!("peak RSS {:.2} GB", bench_harness::peak_rss_bytes() as f64 / 1e9)
}

/// As `tests/pi2_real.rs`'s: the statement is not that of other claims, calldata flipped at bits 0 and 7 or cut or
/// extended gives no such statement.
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

/// As `tests/pi2_real.rs`'s: `LEANPCS_VERIFIER` rejects the frame's statement changed, cuts, lengths, keys.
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
    for k in 22..at - 32 {
        let mut bad = data.to_vec();
        bad[k] = 1;
        assert!(!ok(&bad), "piop_key byte {k}");
    }
    let mut bad = data.to_vec();
    bad[21] ^= 1;
    assert!(!ok(&bad), "another PIOP address");
    println!("proof frame attacks rejected (40 statement bytes, cuts, lengths, key, a nonempty piop_key)");
}

/// The proof and contract at the committed vectors, by vector and rows: Keccak-256 of the stream, the two roots, the
/// openings' Keccak-256, the bytecode's; and the gas (`limits.execution`, standard, paid).
#[rustfmt::skip]
const PINS: &[(&str, &str, [&str; 5], (u64, u64, u64))] = &[];

#[test]
#[ignore]
fn real_end_to_end() {
    bench_harness::init_tracing_from_env();
    let name = std::env::var("PI2_VECTOR").unwrap_or_else(|_| "keccak8_rec4".into());
    vectors::deep(move || end_to_end(&name));
}

fn end_to_end(name: &str) {
    let start = std::time::Instant::now();
    let v = vectors::committed(name);
    let roots = vectors::setup_roots(&v);
    let recorded1 = leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
    let stream1 = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let c = pi2(
        &recorded1,
        &Inputs {
            program_iv: PROGRAM_IV,
            public: v.public,
            stream: &stream1,
        },
        log_width_from_env(),
    );
    let pi1_iv = c.pi1_iv;
    let pi1_claims: Vec<PcsClaim> = v.claims.iter().map(|c| PcsClaim::decode(c).expect("a claim")).collect();
    let circuit = adapt::adapt(&c.finished.circuit);
    let witness = adapt::witness(&c.finished.witness);
    let (public_input, values) = adapt::public_values(&c.public);
    let calls = c.finished.circuit.calls.clone();
    drop(c);
    let public = public_scalars(&public_input, &values);
    circuit
        .check(&witness, &public, F192::new(3, 5, 7))
        .expect("the adapted circuit holds");
    let rows = if circuit.log_row == S32_LOG_WIDTH as usize { "S32" } else { "D8t" };
    let spec = Spec::of(&circuit).with_sumcheck(&circuit);
    let z = spec.sumcheck.clone().expect("the sumcheck spec");
    let uses: usize = z.groups.iter().map(|g| g.uses.len()).sum();
    println!(
        "{name} × {rows}: 2^{} positions, {} pairs ({uses} uses), {} formulas, {} ports; compiled in {:.1} s; {}",
        circuit.log_n,
        circuit.pairs.len(),
        z.groups.len(),
        circuit.public.len(),
        start.elapsed().as_secs_f64(),
        peak_memory()
    );
    let setup = Setup::new(&circuit);
    let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &pi1_iv, &calls);
    assert_eq!(inst.iv, iv(&pi1_iv, &circuit.digest(), &setup.root(), setup.ood(), circuit.log_n));

    let claim = contract::claim_of(&public_input);
    let start = std::time::Instant::now();
    let proved = prove(&circuit, &spec, &setup, &inst.iv, &claim, &values, &witness, true);
    let proving = start.elapsed().as_secs_f64();
    for (step, s) in &proved.timings {
        println!("   {s:>7.3} s  {step}");
    }
    assert_eq!(claims_hold(&proved, &setup), vec![true; 3], "the claims hold on the tables");
    let stream = proved.stream.clone();
    let start = std::time::Instant::now();
    let (reduced, roots, openings) = open(proved, &z, &setup);
    let opening = start.elapsed().as_secs_f64();
    println!("prove {proving:.3} s, open {opening:.3} s; {}", peak_memory());
    println!("pi2z stream keccak {}", hex(&primitives::hash::hash(&stream)));
    println!("pi2z roots {} {}", hex(&roots[0]), hex(&roots[1]));
    println!("pi2z openings keccak {}", hex(&primitives::hash::hash(&openings.proofs.concat())));
    println!(
        "pi2z openings W, setup, H: {:?} bytes",
        openings.proofs.iter().map(|p| p.len()).collect::<Vec<_>>()
    );
    assert_eq!(
        verify_openings(&z, &reduced, &roots, &setup.root(), setup.ood(), &openings),
        Ok(())
    );

    let recorded = record_verifier(&spec);
    let pi2_claims = claims(&z, &reduced, &roots, &setup.root(), setup.ood());
    let block: Vec<PcsClaim> = pi1_claims.iter().chain(&pi2_claims).cloned().collect();
    let expected = contract::expected_claims(&inst, &recorded, &reduced, &stream);
    let hashed = block.len() - expected.len();
    assert_eq!(&block[hashed..], &expected[..], "the claims from π2's reduction are the block's");
    assert_eq!(
        leanvm_rec::pi2::verifier::claim_hashes(&spec, &stream),
        block[..hashed]
            .iter()
            .map(|c| leanvm_rec::statement::claim_hash(&c.encode()))
            .collect::<Vec<_>>(),
        "the transcript's claim hashes are those of the vector's claims"
    );
    let data = calldata(&claim, &stream);
    let statement = contract::run(&inst, &recorded, &data).expect("the contract returns a statement");
    assert_eq!(statement, leanvm_rec::pi2::verifier::statement(&spec, &stream, &expected));
    assert!(contract::accepts(&inst, &recorded, &data, &block));
    println!("pi2z statement {}", hex(&statement));
    let words = contract::parity(&inst, &recorded, &claim, &stream);
    println!("parity: {words} words");
    statement_and_calldata_attacks(&inst, &recorded, &data, &block);
    let framed = contract::frame(&data, &statement);
    let (accepted, execution) = contract::frame_execution(&inst, &recorded, &framed);
    assert!(accepted, "LEANPCS_VERIFIER accepts the frame with its exact gas");
    assert!(
        !contract::chain(&inst, &recorded).leanpcs_verifier(&framed, execution - 1).accepted,
        "and not with one gas less"
    );
    let pi2_opened: Vec<(PcsClaim, Vec<u8>)> = pi2_claims.iter().cloned().zip(openings.proofs.iter().cloned()).collect();
    let proves = |b: &[PcsClaim]| {
        let pi1 = b.len() - pi2_opened.len();
        evm_link::frame::block_proves(
            &statement,
            &b.iter().map(PcsClaim::encode).collect::<Vec<_>>(),
            |i, bytes| i < pi1 || pcs_claim::lean_pcs::verify(bytes, &pi2_opened[i - pi1].1),
        )
    };
    assert!(proves(&block), "the block proves the statement by the six claims' openings");
    let mut wrong = block.clone();
    wrong[4].value += F192::ONE;
    assert!(!proves(&wrong), "a π2 claim changed: its opening does not prove it");
    frame_attacks(&inst, &recorded, &framed);

    // False statements: a broken witness, a public value changed; each leaves a false claim.
    let mut bad = witness.clone();
    let pair_of = circuit.pair_of();
    let at = (0..bad.len())
        .rev()
        .find(|&i| bad[i] != F64::ZERO && pair_of[i] != leanvm_rec::pi2::circuit::NONE && circuit.sigma[i] as usize != i)
        .expect("a value an expression slot pushes on");
    bad[at] += F64(1);
    let proved = prove(&circuit, &spec, &setup, &inst.iv, &claim, &values, &bad, false);
    assert!(claims_hold(&proved, &setup).contains(&false), "a broken witness");
    let mut other = public_input;
    other[0] ^= 1;
    let proved = prove(&circuit, &spec, &setup, &inst.iv, &contract::claim_of(&other), &values, &witness, false);
    assert!(claims_hold(&proved, &setup).contains(&false), "another public input");
    println!("false statements leave a false claim");

    let zero = framed.iter().filter(|&&b| b == 0).count();
    let with = contract::transaction_of(&framed, execution);
    let piop = execution - evm_link::frame::COLD_ACCOUNT_ACCESS;
    println!(
        "the proof frame: {} B ({zero} zero; claim {}, statement 40, transcript {} B); PIOP {piop} (limits.execution \
         {execution}); with PCS_GAS: standard {}, floor {}: {}",
        framed.len(),
        contract::STREAM_AT,
        stream.len(),
        with.standard,
        with.floor,
        with.total
    );
    let report = contract::measure(&inst, &recorded);
    print!("{}", report.table(&format!("{name} × {rows}, sumcheck π2")));
    let code = contract::compile_verifier(&inst, &recorded, false).code;
    println!("pi2z bytecode keccak {} ({} B; EIP-170: at most 24,576)", hex(&primitives::hash::hash(&code)), code.len());
    println!(
        "BENCH pi2z-{rows} frame={} calldata={} piop={piop} claims={} standard={} total={} code={}",
        framed.len(),
        stream.len(),
        block.len(),
        with.standard,
        with.total,
        code.len()
    );
    if let Some((_, _, prints, gas)) = PINS.iter().find(|p| (p.0, p.1) == (name, rows)) {
        assert_eq!(
            [
                hex(&primitives::hash::hash(&stream)),
                hex(&roots[0]),
                hex(&roots[1]),
                hex(&primitives::hash::hash(&openings.proofs.concat())),
                hex(&primitives::hash::hash(&code)),
            ],
            *prints,
            "{name} × {rows}: the sumcheck π2's proof and contract"
        );
        assert_eq!((execution, with.standard, with.total), *gas, "{name} × {rows}: gas");
        println!("{name} × {rows}: pinned");
    }
    assert!(code.len() <= 24_576, "the contract fits EIP-170");
}
