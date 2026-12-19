// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π2 on the real instance (PI2.md): the circuit compiled from π1's recorded verifier with the witness of a real
//! Keccak VM π1-rec4 proof (`leanvm_rec::PI1`; `crates/leanvm/univariate/tests/vectors/keccak128_rec4.txt`, the
//! reference shape, 128 signatures, the default; `keccak_rec4.txt`, 400), through the adapter (`pi2::adapt`):
//!
//! - `real_gas`: the contract's gas on the real circuits, D8t (the verifier's gas depends on the circuit alone),
//!   parity with the Rust verifier;
//! - `real_end_to_end` (`PI2_VECTOR=keccak128_rec4|keccak_rec4`, default `keccak128_rec4`): π2's prover on the real
//!   witness, its three openings verified (`pcs_claim::lean_pcs::verify_claim`: leanPCS's `pcs_verify` by the reference
//!   verifier `lean_pcs_verifier`, what the block's openings prove), and the contract accepting the proof with its
//!   frame of PCS claims declaring exactly its claims: π1's three (the vector's, which π1's openings prove) and π2's
//!   three; flipped calldata bytes, changed roots and payloads and the frame's attacks are rejected
//!   (`frame_and_calldata_attacks`). Its gas is the frame transaction's (EIP-8141, EIP-7976's floor; without
//!   `FRAME_TX_INTRINSIC_COST` and the per-frame costs).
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

use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_rec::circuit::compile::{Compiled, Inputs, pi2, pi2_within};
use leanvm_rec::pi2::adapt;
use pcs_claim::lean_pcs::PcsClaim;
use leanvm_rec::pi2::contract::{self, Instance, calldata, record_verifier, sample_stream};
use leanvm_rec::pi2::prover::{self, Setup, claims_hold, open, prove, public_scalars, verify_openings};
use leanvm_rec::pi2::verifier::Spec;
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
    let recorded = leanvm_univariate::contract::record_verifier_with(
        &v.shape,
        vectors::variant_of(&v.config),
        &roots,
    );
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let inputs = Inputs {
        program_iv: PROGRAM_IV,
        public: v.public,
        stream: &stream,
    };
    let c = match max_positions {
        None => pi2(&recorded, &inputs),
        Some(max) => pi2_within(&recorded, &inputs, max),
    };
    // The free values: the limbs of π1's three 24-byte stream scalars never hashed; one more would be a value no
    // formula constrains (`tests/circuit_audit.rs` audits the circuit itself).
    assert_eq!(c.finished.stats.free_values, 9, "{name}: the free values");
    let iv = c.pi1_iv;
    (v, c, iv)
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
        "{name} × D8t: 2^{} positions, {} pairs ({} pull-less, the holes), {} groups ({} formula terms, {} products), blocks up to 2^{} rows, {} public terms, {} reads; π1: {} calls",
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
    let inst = Instance::new(&circuit, &spec, [0x44; 40], F192::new(5, 6, 7), &pi1_iv, &c.finished.circuit.calls);
    let recorded = record_verifier(&spec);
    let report = contract::measure(&inst, &recorded);
    print!("{}", report.table(&format!("{name} × D8t (real circuit)")));
    let stream = sample_stream(recorded.stream_len, 13);
    contract::parity(&inst, &recorded, &[0x5a; 32], &contract::sample_hashed(&inst), &stream);
    println!("parity\n");
}

#[test]
#[ignore]
fn real_gas() {
    vectors::deep(|| {
        gas("keccak128_rec4");
        gas("keccak_rec4");
    });
}

/// The contract against its frame and its calldata, on the real proof (`data`, its frame declaring `block`): it
/// rejects a frame of another mode or scheme, swapped payloads, any claim's value, point or out-of-domain answer
/// changed, a claim missing or appended, the frame cut or lengthened (its length is exact), a frame index naming a
/// non-PCS frame, a PCS-scheme frame of another mode, calldata one byte longer or shorter, and every calldata byte
/// flipped at bits 0 and 7; it accepts the right index past a frame before it.
fn frame_and_calldata_attacks(inst: &Instance, recorded: &contract::Recorded, data: &[u8], block: &[PcsClaim]) {
    use leanvm_statement::evm::machine::{Frame, PcsFrame, call};
    let code = contract::compile_verifier(inst, recorded, false).code;
    let ok = |d: &[u8], f: &PcsFrame| call(&code, &[], d, f).attests();
    let honest = contract::block(block);
    assert!(ok(data, &honest), "the honest frame");
    let mut f = contract::block(block);
    f.mode = 3;
    assert!(!ok(data, &f), "another mode");
    let mut f = contract::block(block);
    f.scheme = 0x11;
    assert!(!ok(data, &f), "another scheme");
    for (i, j) in [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (2, 3)] {
        let mut b = block.to_vec();
        b.swap(i, j);
        assert!(!ok(data, &contract::block(&b)), "payloads {i} and {j} swapped");
    }
    for k in 0..block.len() {
        let mut b = block.to_vec();
        b[k].value += F192::ONE;
        assert!(!ok(data, &contract::block(&b)), "claim {k}'s value changed");
        let mut b = block.to_vec();
        b[k].point[3] += F192::ONE;
        assert!(!ok(data, &contract::block(&b)), "claim {k}'s point changed");
        let mut b = block.to_vec();
        b[k].ood += F192::ONE;
        assert!(!ok(data, &contract::block(&b)), "claim {k}'s out-of-domain answer changed");
    }
    // A claim's root changed at its first, 32nd, 33rd and last bytes (either side of its two words' boundary).
    for k in 0..block.len() {
        for at in [0usize, 31, 32, 39] {
            let mut b = block.to_vec();
            b[k].root[at] ^= 1;
            assert!(!ok(data, &contract::block(&b)), "claim {k}'s root byte {at} changed");
        }
    }
    // The frame's raw bytes (the scheme's byte, then 40-byte payloads), as a frame before the honest one that the
    // index names: each payload changed at one bit of its first hash's ends and of its second hash's 8 bytes', or the
    // frame cut short inside its last payload.
    {
        let raw = contract::block(block).data();
        let mode = contract::block(block).mode;
        let with_raw = |raw: Vec<u8>| {
            let mut f = contract::block(block);
            f.before = vec![Frame { mode, data: raw }];
            f
        };
        let mut first = data.to_vec();
        *first.last_mut().expect("the index") = 0;
        assert!(ok(&first, &with_raw(raw.clone())), "the raw frame, untouched, as frame 0");
        let mut rejected = 0;
        for p in 0..block.len() {
            for off in [0usize, 31, 32, 35, 39] {
                for bit in [0u8, 7] {
                    let mut bad = raw.clone();
                    bad[1 + 40 * p + off] ^= 1 << bit;
                    assert!(!ok(&first, &with_raw(bad)), "payload {p}'s byte {off} bit {bit} changed");
                    rejected += 1;
                }
            }
        }
        // The frame's length is checked (`== 1 + 40 · claims`): `FRAMEDATALOAD` pads with zeros, so a frame cut inside
        // its last payload would otherwise pass when the payload's missing bytes are zero.
        for cut in [raw.len() - 1, raw.len() - 2, raw.len() - 8, raw.len() - 9, raw.len() - 40] {
            assert!(!ok(&first, &with_raw(raw[..cut].to_vec())), "the frame cut at {cut}");
            rejected += 1;
        }
        // The payloads' tails zeroed and the frame cut there: the bytes read are the same, the length is not.
        for zeros in [1usize, 2, 8] {
            let mut zeroed = raw.clone();
            let n = zeroed.len();
            zeroed[n - zeros..].fill(0);
            let mut zf = contract::block(block);
            zf.before = vec![Frame { mode, data: zeroed[..n - zeros].to_vec() }];
            assert!(!ok(&first, &zf), "a frame cut after {zeros} zero bytes");
            rejected += 1;
        }
        for junk in [1usize, 7, 39, 40] {
            assert!(!ok(&first, &with_raw([&raw[..], &vec![0u8; junk][..]].concat())), "{junk} bytes appended");
            rejected += 1;
        }
        println!("{rejected} raw frame payloads changed, cut or lengthened rejected; every claim's root changed rejected");
    }
    assert!(!ok(data, &contract::block(&block[..block.len() - 1])), "a claim missing");
    let mut b = block.to_vec();
    b.push(block[0].clone());
    assert!(!ok(data, &contract::block(&b)), "a claim appended: the frame's length is exact");
    let mut f = contract::block(block);
    f.before = vec![Frame {
        mode: 4,
        data: [&[0x13u8][..], &[7u8; 64]].concat(),
    }];
    assert!(!ok(data, &f), "index 0 names a non-PCS frame");
    let mut moved = data.to_vec();
    *moved.last_mut().expect("the index") = 1;
    assert!(ok(&moved, &f), "index 1 names the PCS frame");
    // Two frames of PCS claims, two proofs in one transaction: another application's (three payloads, as a membership
    // proof's) and π2's, in either order, the index choosing π2's.
    let other = PcsFrame::k320((0..3).map(|j| vec![0x5a + j as u8; 8]));
    let mut f = contract::block(block);
    f.before = other.frames();
    assert!(!ok(data, &f), "index 0 names the other proof's frame");
    assert!(ok(&moved, &f), "index 1 names π2's frame after the other proof's");
    let mut f = other.clone();
    f.before = contract::block(block).frames();
    assert!(ok(data, &f), "index 0 names π2's frame before the other proof's");
    assert!(!ok(&moved, &f), "index 1 names the other proof's frame");
    // A frame of the PCS scheme and the right payloads, but not a dependency verification frame.
    let mut f = contract::block(block);
    f.before = vec![Frame {
        mode: 1,
        data: contract::block(block).data(),
    }];
    let mut first = data.to_vec();
    *first.last_mut().expect("the index") = 0;
    assert!(!ok(&first, &f), "a mode-1 frame with the right payloads");
    let longer = [data, &[0]].concat();
    assert!(!ok(&longer, &honest), "one byte more");
    assert!(!ok(&data[..data.len() - 1], &honest), "one byte less");
    // Every calldata byte but the frame's index (above), at bits 0 and 7.
    for at in 0..data.len() - 1 {
        for bit in [0, 7] {
            let mut bad = data.to_vec();
            bad[at] ^= 1 << bit;
            assert!(!ok(&bad, &honest), "calldata byte {at} flipped at bit {bit}");
        }
    }
    println!(
        "frame and calldata attacks rejected; every one of {} calldata bytes flipped at 2 bits rejected",
        data.len() - 1
    );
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
    let pi1_claims: Vec<PcsClaim> =
        v.claims.iter().map(|c| PcsClaim::decode(c).expect("a well-formed claim")).collect();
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
        "{name} × D8t: compiled, adapted, checked in {:.1} s (the compile, which a proof's witness needs, {compiled:.2} s); {}",
        start.elapsed().as_secs_f64(),
        peak_memory()
    );
    let start = std::time::Instant::now();
    let setup = Setup::new(&circuit);
    let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &pi1_iv, &calls);
    let iv = inst.iv;
    assert_eq!(iv, prover::iv(&pi1_iv, &circuit.digest(), &setup.root(), setup.ood(), circuit.log_n));
    println!("setup committed in {:.1} s", start.elapsed().as_secs_f64());

    let start = std::time::Instant::now();
    let proved = prove(&circuit, &spec, &setup, &iv, &public_input, &values, &witness);
    let proving = start.elapsed().as_secs_f64();
    for (step, s) in &proved.timings {
        println!("   {s:>7.2} s  {step}");
    }
    assert_eq!(claims_hold(&proved, &setup), [true; 3], "the claims hold on the stacks");
    let stream = proved.stream.clone();
    let start = std::time::Instant::now();
    let (reduced, roots, openings) = open(proved, &setup);
    let opening = start.elapsed().as_secs_f64();
    println!("prove {proving:.1} s, open {opening:.1} s; {}", peak_memory());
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

    // The contract: π1's three claims (the vector's, which π1's openings prove) and π2's three (the proof's
    // commitments, its reduction's claims), declared exactly, in order, in its frame of PCS claims.
    let recorded = record_verifier(&spec);
    // The frame: π1's claims (payloads 0, 1, 2), then π2's three. The contract encodes those at `payloads` from π2's
    // public data and its reduction; it reads the others (π1's claims hashed in the circuit) as public words.
    let pi2_claims = prover::claims(circuit.log_n, &reduced, &roots, &setup.root(), setup.ood());
    let block: Vec<PcsClaim> = pi1_claims.iter().chain(&pi2_claims).cloned().collect();
    let expected = contract::expected_claims(&inst, &recorded, &reduced, &stream);
    let payloads = contract::payloads(&inst);
    assert_eq!(expected.len(), payloads.len());
    for (&p, claim) in payloads.iter().zip(&expected) {
        assert_eq!(block[p], *claim, "payload {p}: the claim from π2's public data and reduction is the frame's");
    }
    let hashed: Vec<Vec<u8>> =
        contract::frame_payloads(&spec).iter().map(|&p| block[p as usize].encode()).collect();
    let words = prover::frame_words(&values);
    assert_eq!(
        hashed.iter().map(|c| pcs_claim::lean_pcs::k320(c)).collect::<Vec<_>>(),
        words,
        "π2's public claim payloads are the K320s of the vector's claims"
    );
    println!(
        "π1's claims hashed in π2's circuit: payloads {:?}; the contract encodes payloads {payloads:?}",
        contract::frame_payloads(&spec)
    );
    let data = calldata(&public_input, &stream);
    println!("pi2 calldata keccak {}", hex(&primitives::hash::hash(&data)));
    let (accepted, made) = contract::run(&inst, &recorded, &data, &block);
    assert!(accepted, "the contract accepts π2's proof of π1's real proof");
    assert_eq!(
        made,
        payloads.iter().map(|&p| block[p].encode()).collect::<Vec<_>>(),
        "the claims the contract checks"
    );
    // The roots are the commitments' bytes as they are: π1's claims with each half of a root reversed (the former
    // root word) name other commitments, which the frame does not declare.
    let reversed: Vec<PcsClaim> = block
        .iter()
        .enumerate()
        .map(|(k, c)| {
            let mut c = c.clone();
            if k < 2 {
                c.root[..16].reverse();
                c.root[16..].reverse();
            }
            c
        })
        .collect();
    assert!(!contract::run(&inst, &recorded, &data, &reversed).0, "π1's claims on other roots: rejected");
    // The frame's index flipped (every other calldata byte: `frame_and_calldata_attacks`).
    let mut bad = data.clone();
    *bad.last_mut().expect("the index") ^= 1;
    assert!(!contract::run(&inst, &recorded, &bad, &block).0, "the frame's index flipped");
    contract::parity(&inst, &recorded, &public_input, &hashed, &stream);
    frame_and_calldata_attacks(&inst, &recorded, &data, &block);
    // The transaction on the real calldata (its zero bytes are the proof's): a frame
    // transaction (EIP-8141, EIP-7976's floor), without `FRAME_TX_INTRINSIC_COST` and the per-frame costs.
    let (ok, execution) = contract::verifying_execution(&inst, &recorded, &data, &block);
    assert!(ok);
    let zero = data.iter().filter(|&&b| b == 0).count();
    let alone = contract::transaction_of(&data, execution, &[]);
    println!(
        "the real calldata: {} B ({zero} zero); execution {execution} (the verifying build); standard {}, floor {}: {}",
        data.len(),
        alone.standard,
        alone.floor,
        alone.total
    );
    let frame = contract::block(&block).data();
    let with = contract::transaction_of(&data, execution, &block);
    println!(
        "with its frame of PCS claims ({} B, {} claims) and pcs_gas ({}): standard {}, floor {}: {}",
        frame.len(),
        block.len(),
        leanvm_statement::evm::machine::dependency_gas(block.len()),
        with.standard,
        with.floor,
        with.total
    );
    println!(
        "end to end: π1's real proof → π2's proof ({} B of calldata) → the contract accepts, its frame declaring its {} claims",
        data.len(),
        block.len(),
    );
    // The EIP draft's table (`bench.sh` reads this line): the PIOP's frame alone, `max(standard, floor)`.
    println!(
        "BENCH leanvm calldata={} piop={} claims={} total={}",
        data.len(),
        alone.total,
        block.len(),
        with.total
    );
    // The deployed reference, pinned: π2's proof (its stream, roots and openings), its contract's code (the Keccak-256
    // of the bytecode, which binds π2's setup commitment) and its gas, so that a change to how the provers or the
    // compiler compute cannot change a byte of what is proved or deployed.
    if name == "keccak128_rec4" && max_positions.is_none() {
        let code = contract::compile_verifier(&inst, &recorded, false).code;
        println!("pi2 bytecode keccak {} ({} B)", hex(&primitives::hash::hash(&code)), code.len());
        assert_eq!(
            [
                hex(&primitives::hash::hash(&stream)),
                hex(&roots[0]),
                hex(&roots[1]),
                hex(&primitives::hash::hash(&openings.proofs.concat())),
                hex(&primitives::hash::hash(&code)),
            ],
            [
                "aa63bde2a552a9d821c00d93bd6e4d18bd7f3c334859fc245c819ac15aa1020d",
                "233a5d18117d5e7a8e52cf568b4d800225c5d42a10764dbcbeac31d73d5955f1ab2513cb300f4e66",
                "f78a8703ebdd8bbdebe7692a3ae103301ab18a06bd5207d6243446750efcbff3f77d1a4158dc3d18",
                "b69622cac7cd0bfebc36f53197fd317b7401c19a520502bf42e49cbdac9f2662",
                "4e0219e83320c6a7c3cbf5907baae172beff4e32fd76da558fdea083a7cf3b3f",
            ],
            "π2's proof and contract at the reference"
        );
        assert_eq!((execution, alone.total, with.total), (21_932, 27_952, 50_552), "π2's gas at the reference");
    }
}
