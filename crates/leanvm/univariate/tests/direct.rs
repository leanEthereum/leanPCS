// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! **π1 on chain** (`leanvm_univariate::direct`, prototype p1 of `docs/pareto.md`): π1's verifier as the PIOP contract
//! of a leanPCS proof frame, no π2, end to end.
//!
//! - `direct_vector` (default): the committed real proof at 8 signatures (`tests/direct/keccak8_direct.txt`, written by
//!   `direct_end_to_end` from leanVM's trace; its claims those its openings proved there): the contract returns
//!   `pcs_statement` of exactly its three claims, the Rust verifier's; the contract = the Rust verifier word for word
//!   (`OnChain::parity`: the claims' words and every checked value); `LEANPCS_VERIFIER` accepts the proof frame with
//!   exactly its `limits.execution`, not one gas less; the proof, statement, gas and contract pinned (`PIN`).
//! - `direct_vector_attacks` (ignored, about a minute): the same, then the statement's and calldata's attacks (claims
//!   reordered, changed, missing or appended; every calldata byte flipped at bits 0 and 7; one byte more or less) and
//!   the frame's (statement bytes, cuts, lengths, key, a nonempty `piop_key`).
//! - `direct_end_to_end` (ignored, `LEANVM_TRACE`): π1's direct proof from leanVM's trace (low memory), its openings
//!   verified by `lean_pcs_verifier`, the block proving the contract's statement by them; a false public input leaving
//!   no claim the openings prove; then the attacks. `WRITE_DIRECT=<file>` writes the vector.
//!
//! `cargo test --release -p leanvm_univariate --test direct -- --nocapture` (`--ignored` for the others).

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

mod vectors;

use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::Checks;
use leanvm_univariate::KECCAK_REC4;
use leanvm_univariate::contract::record_verifier_with;
use leanvm_univariate::direct::{self, OnChain, STREAM_AT, claim_of};
use leanvm_univariate::prover::prove::{Config, Proof};
use leanvm_univariate::prover::trace::Trace;
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::F192;

/// The committed direct proof at 8 signatures.
const VECTOR: &str = "keccak8_direct";

/// The vector's file.
fn vector_path(name: &str) -> String {
    format!("{}/tests/direct/{name}.txt", env!("CARGO_MANIFEST_DIR"))
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The pinned proof and contract at [`VECTOR`]: the Keccak-256 of the stream, the statement, the Keccak-256 of the
/// contract's code and its length, and the gas (`limits.execution`, standard, paid).
#[allow(clippy::type_complexity)]
#[rustfmt::skip]
const PIN: Option<([&str; 3], usize, (u64, u64, u64))> = Some((
    [
        "48d84af35a11165fce46cdf80cfb0118be7bce46b2d745de14cbc80a46662c12",
        "8f6a7278cacbd7a21353989d8b11ff24bae3420fb412c53c0c322cf82ff25b833dd3775a1695bb71",
        "e610a158113114808c5afa8b1a108091c9f806a8a4bf8192e5f90c163c558cff",
    ],
    69_546,
    (246_020, 392_092, 569_864),
));

/// A real direct proof's public data: its public input, its stream and the claims its openings prove.
struct Real {
    public: [u8; 32],
    stream: Vec<u8>,
    claims: Vec<PcsClaim>,
}

/// The contract for the vector's shape and setup (`F`, its third claim's commitment).
fn on_chain(v: &vectors::Vector) -> OnChain {
    let roots = vectors::setup_roots(v);
    let shape = v.shape;
    vectors::deep(move || OnChain::new(record_verifier_with(&shape, KECCAK_REC4, &roots), PROGRAM_IV))
}

fn committed() -> (vectors::Vector, Real) {
    let v = vectors::read(&std::fs::read_to_string(vector_path(VECTOR)).expect("the committed direct vector"));
    assert_eq!(v.config, "keccak_direct");
    let real = Real {
        public: v.public,
        stream: v.stream().to_vec(),
        claims: v.claims.iter().map(|c| PcsClaim::decode(c).expect("a well-formed claim")).collect(),
    };
    (v, real)
}

/// The contract on the real proof: its statement, parity, the frame and its gas, the pins; with `attacks`, every
/// attack. `opened`: the claims' openings, if at hand (the block proves the statement by them).
fn check(on: &OnChain, real: &Real, opened: Option<&[Vec<u8>]>, attacks: bool) {
    let claim = claim_of(&real.public);
    let input = direct::calldata(&claim, &real.stream);
    let statement = on.run(&input).expect("the contract returns a statement");
    assert_eq!(
        statement,
        pcs_claim::lean_pcs::pcs_statement(&real.claims),
        "the statement of the three claims the openings prove"
    );
    assert_eq!(
        direct::statement(&on.recorded, &on.program_iv, &claim, &real.stream),
        Ok(statement),
        "the Rust verifier's statement"
    );
    let (reduced, _) =
        direct::rust_verifier(&on.recorded, &on.program_iv, &claim, &real.stream, Checks::Enforce).expect("accepted");
    assert_eq!(
        leanvm_univariate::contract::expected_claims(&on.recorded, &reduced, &real.stream),
        real.claims,
        "the Rust verifier's claims are the openings'"
    );
    let words = on.parity(&claim, &real.stream);
    println!("parity: the contract's {words} words (the claims' fields, every checked value) are the Rust verifier's");
    // The proof frame: accepted with exactly its `limits.execution`, not one gas less.
    let framed = direct::frame(&input, &statement);
    assert_eq!(evm_link::frame::statement(&framed), Some(statement));
    let (accepted, execution) = on.frame_execution(&framed);
    assert!(accepted, "LEANPCS_VERIFIER accepts the frame with its exact gas");
    assert!(
        !on.chain().leanpcs_verifier(&framed, execution - 1).accepted,
        "and not with one gas less"
    );
    if let Some(proofs) = opened {
        let proves = |b: &[PcsClaim]| {
            evm_link::frame::block_proves(
                &statement,
                &b.iter().map(PcsClaim::encode).collect::<Vec<_>>(),
                |i, bytes| pcs_claim::lean_pcs::verify(bytes, &proofs[i]),
            )
        };
        assert!(proves(&real.claims), "the block proves the statement by the three openings");
        let mut wrong = real.claims.clone();
        wrong[1].value += F192::ONE;
        assert!(!proves(&wrong), "a claim changed: its opening does not prove it");
        println!("the block proves the statement by the three claims' openings (lean_pcs_verifier)");
    }
    let report = on.measure();
    print!("{}", report.table());
    // `DIRECT_DUMP=<dir>`: the measuring build's code and each byte's phase, for an analysis of the code's size.
    if let Ok(dir) = std::env::var("DIRECT_DUMP") {
        let contract = direct::compile_verifier(&on.recorded, &on.program_iv, true);
        std::fs::write(format!("{dir}/code.bin"), &contract.code).expect("written");
        std::fs::write(format!("{dir}/tags.txt"), contract.phase_of.join("\n")).expect("written");
    }
    assert_eq!(
        report.execution + evm_link::frame::COLD_ACCOUNT_ACCESS,
        execution,
        "the measuring build's gas is the frame's"
    );
    let gas = evm_link::frame::proof_frame_gas(&framed, execution);
    let piop = execution - evm_link::frame::COLD_ACCOUNT_ACCESS;
    let zero = framed.iter().filter(|&&b| b == 0).count();
    println!(
        "the proof frame: {} B ({zero} zero; claim {STREAM_AT}, statement 40, transcript {} B); PIOP {piop} \
         (limits.execution {execution}); with PCS_GAS: standard {}, floor {}: {}",
        framed.len(),
        real.stream.len(),
        gas.standard,
        gas.floor,
        gas.total
    );
    println!(
        "direct bytecode keccak {} ({} B; EIP-170: at most 24,576)",
        hex(&primitives::hash::hash(&on.code)),
        on.code.len()
    );
    println!(
        "BENCH leanvm-direct frame={} calldata={} piop={piop} claims={} standard={} total={} code={}",
        framed.len(),
        real.stream.len(),
        real.claims.len(),
        gas.standard,
        gas.total,
        on.code.len()
    );
    let prints = [
        hex(&primitives::hash::hash(&real.stream)),
        hex(&statement),
        hex(&primitives::hash::hash(&on.code)),
    ];
    println!("direct prints {prints:?}");
    match PIN {
        Some((pinned, code, pinned_gas)) if real.stream.len() == 8_720 => {
            assert_eq!(prints, pinned.map(String::from), "the direct proof, statement and contract");
            assert_eq!(on.code.len(), code, "the contract's size");
            assert_eq!((execution, gas.standard, gas.total), pinned_gas, "the proof frame's gas");
            println!("pinned");
        }
        _ => println!("not pinned"),
    }
    if on.code.len() > 24_576 {
        println!("THE CONTRACT EXCEEDS EIP-170 by {} B", on.code.len() - 24_576);
    }
    if attacks {
        statement_and_calldata_attacks(on, &input, &real.claims);
        frame_attacks(on, &framed);
    }
}

/// The contract's statement is not that of the claims reordered, changed, cut or extended; calldata one byte longer or
/// shorter reverts; every calldata byte flipped at bits 0 and 7 (the claim's lengths, key and message, every root and
/// scalar of the stream) gives no statement of the honest claims.
fn statement_and_calldata_attacks(on: &OnChain, input: &[u8], block: &[PcsClaim]) {
    let returned = on.run(input).expect("the honest proof returns");
    let ok = |b: &[PcsClaim]| pcs_claim::lean_pcs::pcs_statement(b) == returned;
    assert!(ok(block));
    for (i, j) in [(0, 1), (1, 2), (0, 2)] {
        let mut b = block.to_vec();
        b.swap(i, j);
        assert!(!ok(&b), "claims {i} and {j} swapped");
    }
    for k in 0..block.len() {
        let mut b = block.to_vec();
        b[k].value += F192::ONE;
        assert!(!ok(&b), "claim {k}'s value");
        let mut b = block.to_vec();
        b[k].point[3] += F192::ONE;
        assert!(!ok(&b), "claim {k}'s point");
        let mut b = block.to_vec();
        b[k].ood += F192::ONE;
        assert!(!ok(&b), "claim {k}'s out-of-domain answer");
        for at in [0usize, 31, 32, 39] {
            let mut b = block.to_vec();
            b[k].root[at] ^= 1;
            assert!(!ok(&b), "claim {k}'s root byte {at}");
        }
    }
    assert!(!ok(&block[..2]), "a claim missing");
    let mut b = block.to_vec();
    b.push(block[0].clone());
    assert!(!ok(&b), "a claim appended");
    assert_eq!(on.run(&[input, &[0]].concat()), None, "one byte more");
    assert_eq!(on.run(&input[..input.len() - 1]), None, "one byte less");
    // Every byte at bits 0 and 7, on 16 threads.
    let flips: Vec<(usize, u8)> = (0..input.len()).flat_map(|at| [(at, 0u8), (at, 7)]).collect();
    let reverted = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for part in flips.chunks(flips.len().div_ceil(16)) {
            let reverted = &reverted;
            s.spawn(move || {
                let chain = on.chain();
                for &(at, bit) in part {
                    let mut bad = input.to_vec();
                    bad[at] ^= 1 << bit;
                    let out = chain
                        .execute_pure(leanvm_statement::evm::machine::VERIFIER, &bad, direct::AMPLE)
                        .output;
                    match out {
                        None => {
                            reverted.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        }
                        Some(other) => assert_ne!(other, returned.to_vec(), "byte {at} flipped at bit {bit}"),
                    }
                }
            });
        }
    });
    println!(
        "statement and calldata attacks rejected; every one of {} calldata bytes flipped at 2 bits rejected ({} reverted)",
        input.len(),
        reverted.into_inner()
    );
}

/// `LEANPCS_VERIFIER` against the proof frame: its statement changed at any byte, cut or extended, the claim's lengths
/// changed, a zero key, a nonempty `piop_key` (the contract reverts, the Rust verifier rejects), another address.
fn frame_attacks(on: &OnChain, data: &[u8]) {
    assert!(on.verifies(data));
    let at = STREAM_AT;
    for k in 0..40 {
        let mut bad = data.to_vec();
        bad[at + k] ^= 0x80;
        assert!(!on.verifies(&bad), "statement byte {k}");
    }
    assert!(!on.verifies(&data[..at + 39]), "cut inside the statement");
    assert!(!on.verifies(&data[..data.len() - 1]), "the transcript cut");
    assert!(!on.verifies(&[data, &[0]].concat()), "a byte appended");
    for (k, m) in [(52u8, 32u8), (20, 44), (32, 33), (60, 32), (20, 32)] {
        let mut bad = data.to_vec();
        bad[..2].copy_from_slice(&[k, m]);
        assert!(!on.verifies(&bad), "claim lengths {k}, {m}");
    }
    let mut bad = data.to_vec();
    bad[2..22].fill(0);
    assert!(!on.verifies(&bad), "a zero key");
    let input = [&data[..at], &data[at + 40..]].concat();
    for k in 22..at - 32 {
        let mut bad = data.to_vec();
        bad[k] = 1;
        assert!(!on.verifies(&bad), "piop_key byte {k}");
        let mut bad = input.clone();
        bad[k] = 0x80;
        assert_eq!(on.run(&bad), None, "piop_key byte {k}");
        assert_eq!(
            direct::rust_verifier(&on.recorded, &on.program_iv, &bad[..at], &bad[at..], Checks::Enforce).err(),
            Some(leanvm_statement::VerifierError::RecClaim),
            "piop_key byte {k}"
        );
    }
    let mut bad = data.to_vec();
    bad[21] ^= 1;
    assert!(!on.verifies(&bad), "another PIOP address");
    println!("proof frame attacks rejected (40 statement bytes, cuts, lengths, key, a nonempty piop_key)");
}

#[test]
fn direct_vector() {
    let (v, real) = committed();
    let on = on_chain(&v);
    vectors::deep(move || check(&on, &real, None, false));
}

#[test]
#[ignore]
fn direct_vector_attacks() {
    let (v, real) = committed();
    let on = on_chain(&v);
    vectors::deep(move || check(&on, &real, None, true));
}

/// π1's direct proof from leanVM's trace, verified with its openings; the vector written with `WRITE_DIRECT=<file>`.
#[test]
#[ignore]
fn direct_end_to_end() {
    let Some(dir) = std::env::var_os("LEANVM_TRACE") else {
        println!("LEANVM_TRACE is not set: nothing to prove");
        return;
    };
    pcs_claim::threads_from_env();
    parallel::init();
    let mut trace = Trace::load(std::path::Path::new(&dir)).expect("a trace");
    trace.place();
    let shape = trace.shape();
    let public = trace.public_input();
    let (f, roots) = direct::setup_of(&trace);
    let config = Config {
        variant: KECCAK_REC4,
        check: false,
        garbage: false,
        roots,
        low_memory: true,
    };
    let started = std::time::Instant::now();
    let (proof, _) = direct::prove(
        &trace,
        trace.keccak_flock(),
        &PROGRAM_IV,
        config,
        Some(&f),
        &direct::PIOP,
        |_| {},
    )
    .expect("a proof");
    println!(
        "π1's direct proof in {:.3} s: stream {} B, openings {:?} B",
        started.elapsed().as_secs_f64(),
        proof.stream.len(),
        proof.openings.iter().map(|o| o.proof.len()).collect::<Vec<_>>()
    );
    let on = vectors::deep(move || OnChain::new(record_verifier_with(&shape, KECCAK_REC4, &roots), PROGRAM_IV));
    let claim = claim_of(&public);
    direct::verify(&on.recorded, &PROGRAM_IV, &claim, &proof).expect("the Rust verifier and the openings accept");
    println!("verified: the Rust verifier (every check enforced) and the three openings (lean_pcs_verifier)");
    // π1-rec4's verifier (its seed the public input's, not the claim's) rejects the proof, and the direct one rejects
    // π1-rec4's seeds: the two are apart.
    assert!(
        leanvm_univariate::prover::prove::verify(&shape, &PROGRAM_IV, &roots, &public, &proof, KECCAK_REC4).is_err(),
        "a direct proof is no π1-rec4 proof"
    );
    false_public_input(&on, &proof, &public);
    let (_, claims) = direct::honest(&proof, &public);
    let opened: Vec<Vec<u8>> = proof.openings.iter().map(|o| o.proof.clone()).collect();
    if let Ok(out) = std::env::var("WRITE_DIRECT") {
        let text = vectors::write(&vectors::Vector {
            config: "keccak_direct".into(),
            shape,
            public,
            calldata: [&vectors::SELECTOR[..], &public, &proof.stream].concat(),
            claims: claims.iter().map(PcsClaim::encode).collect(),
            accepts: true,
            gas_straight: 0,
            note: format!(
                "π1 on chain (leanvm_univariate::direct, transcript leanVM-direct-v1), the Keccak VM (leanVM 9d50c92a3): rows {:?}",
                trace.rows
            ),
        });
        std::fs::write(&out, text).expect("the vector written");
        println!("the direct vector written to {out}");
    }
    let real = Real {
        public,
        stream: proof.stream.clone(),
        claims,
    };
    vectors::deep(move || check(&on, &real, Some(&opened), true));
}

/// A false statement: the honest stream with another public input (the frame's message) is rejected by the Rust
/// verifier, or leaves claims that are not the honest ones, which the honest openings do not prove.
fn false_public_input(on: &OnChain, proof: &Proof, public: &[u8; 32]) {
    for at in [0usize, 13, 31] {
        let mut other = *public;
        other[at] ^= 1;
        let claim = claim_of(&other);
        match direct::rust_verifier(&on.recorded, &on.program_iv, &claim, &proof.stream, Checks::Enforce) {
            Err(_) => {}
            Ok((reduced, _)) => {
                let claims = leanvm_univariate::contract::expected_claims(&on.recorded, &reduced, &proof.stream);
                for (c, o) in claims.iter().zip(&proof.openings) {
                    assert!(
                        !pcs_claim::lean_pcs::verify(&c.encode(), &o.proof) || c == &o.claim(),
                        "a false claim proved"
                    );
                }
                assert_ne!(claims, proof.openings.iter().map(|o| o.claim()).collect::<Vec<_>>());
            }
        }
        let honest = pcs_claim::lean_pcs::pcs_statement(&proof.openings.iter().map(|o| o.claim()).collect::<Vec<_>>());
        if let Some(s) = on.run(&direct::calldata(&claim, &proof.stream)) {
            assert_ne!(s, honest, "public input byte {at}: no statement of the honest claims");
        }
    }
    println!("a false public input: rejected (no statement of the honest claims, no claim the openings prove)");
}

/// The contract at the committed π1-rec4 vectors' shapes (8, 128 and 400 signatures): its gas does not depend on the
/// stream's values, so a sample stream of the shape's length gives the PIOP's execution and the frame's floor.
#[test]
#[ignore]
fn direct_gas_by_shape() {
    for name in ["keccak8_rec4", "keccak128_rec4", "keccak_rec4"] {
        let v = vectors::committed(name);
        let on = on_chain(&v);
        let report = vectors::deep(move || (on.measure(), on.recorded.stream_len, on.code.len()));
        let (report, stream_len, code) = report;
        // A sample frame of the shape (nonzero sample bytes: the standard gas of a real frame is lower by 12 a zero
        // byte of its claim and transcript).
        let input = direct::calldata(&claim_of(&[0x5a; 32]), &leanvm_statement::evm::deploy::sample_stream(stream_len, 7));
        let framed = direct::frame(&input, &[0x77; 40]);
        let gas =
            evm_link::frame::proof_frame_gas(&framed, report.execution + evm_link::frame::COLD_ACCOUNT_ACCESS);
        println!(
            "{name} (rows {:?}): stream {stream_len} B, frame {} B, PIOP {}, code {code} B; standard {}, floor {}, paid {}",
            v.shape.table_rows,
            framed.len(),
            report.execution,
            gas.standard,
            gas.floor,
            gas.total
        );
    }
}

/// Review (pareto-p1): π1-rec4's committed proof at the same trace (its seed the public input's alone) is no direct
/// proof, and the honest direct proof under another key (the same code at another address: another `piop_id`) is
/// rejected: the contract returns no statement of the proofs' claims.
#[test]
fn review_rec4_proof_and_other_key_rejected() {
    let (v, real) = committed();
    let on = on_chain(&v);
    vectors::deep(move || {
        let rec4 = vectors::committed("keccak8_rec4");
        assert_eq!(rec4.shape, v.shape, "the same trace's shape");
        assert_eq!(rec4.stream().len(), real.stream.len());
        let rec4_claims: Vec<PcsClaim> = rec4.claims.iter().map(|c| PcsClaim::decode(c).expect("a claim")).collect();
        let input = direct::calldata(&claim_of(&rec4.public), rec4.stream());
        match on.run(&input) {
            None => println!("π1-rec4's proof in a direct frame: reverted"),
            Some(s) => {
                assert_ne!(s, pcs_claim::lean_pcs::pcs_statement(&rec4_claims), "π1-rec4's claims");
                println!("π1-rec4's proof in a direct frame: another statement");
            }
        }
        assert!(
            direct::rust_verifier(&on.recorded, &on.program_iv, &claim_of(&rec4.public), rec4.stream(), Checks::Enforce)
                .is_err(),
            "the Rust verifier rejects π1-rec4's proof"
        );
        for at in [0usize, 7, 19] {
            let mut key = direct::PIOP;
            key[at] ^= 0x01;
            let claim = direct::resolved_claim(&key, &real.public);
            let out = on.run(&direct::calldata(&claim, &real.stream));
            assert!(
                out.is_none() || out != Some(pcs_claim::lean_pcs::pcs_statement(&real.claims)),
                "another key, byte {at}"
            );
            assert!(
                direct::rust_verifier(&on.recorded, &on.program_iv, &claim, &real.stream, Checks::Enforce).is_err(),
                "the Rust verifier, another key, byte {at}"
            );
        }
        println!("π1-rec4's proof and another key rejected");
    });
}
