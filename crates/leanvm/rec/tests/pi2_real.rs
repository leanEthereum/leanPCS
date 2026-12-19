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

/// The contract against its frames and its calldata, on the real proof (`data`, its frames declaring `block`: frame 0
/// the list of π1's claims hashed in π2's circuit, frame 1 the list of π2's; `docs/night/listhash.md`): it rejects
/// frames of another mode or scheme, the frames swapped, claims reordered in a list or moved to the other frame, any
/// claim's value, point, out-of-domain answer or root changed, a claim missing or appended, a frame's payload changed,
/// a frame cut or lengthened (its length is exact), one frame alone, a claim a payload (the format before), a frame
/// index naming a non-PCS frame, calldata one byte longer or shorter, and every calldata byte flipped at bits 0 and 7;
/// it accepts the right index past frames before it, and two proofs' frames in one transaction.
fn frame_and_calldata_attacks(inst: &Instance, recorded: &contract::Recorded, data: &[u8], block: &[PcsClaim]) {
    use leanvm_statement::evm::machine::{Frame, PcsFrame, call};
    let code = contract::compile_verifier(inst, recorded, false).code;
    let ok = |d: &[u8], f: &PcsFrame| call(&code, &[], d, f).attests();
    let blocked = |b: &[PcsClaim]| contract::block(inst, b);
    let honest = blocked(block);
    assert_eq!(honest.frame_lists().len(), 2, "two frames: π1's list, π2's");
    assert_eq!(honest.data().len(), 2 * (1 + 40));
    assert!(ok(data, &honest), "the honest frames");
    let mut f = blocked(block);
    f.mode = 3;
    assert!(!ok(data, &f), "another mode");
    let mut f = blocked(block);
    f.scheme = 0x11;
    assert!(!ok(data, &f), "another scheme");
    let encoded = |b: &[PcsClaim]| b.iter().map(PcsClaim::encode).collect::<Vec<_>>();
    // π1's claims hashed in the circuit (frame 0's list), and the others (frame 1's: π1's the contract encodes, π2's).
    let (pi1, pi2) = block.split_at(honest.frame_lists()[0].len());
    let mut swapped = PcsFrame::lists([encoded(pi2), encoded(pi1)]);
    swapped.read = vec![0];
    assert!(!ok(data, &swapped), "the frames swapped");
    let mut alone = PcsFrame::lists([encoded(pi1)]);
    alone.read = vec![0];
    assert!(!ok(data, &alone), "π1's frame alone");
    let mut one = PcsFrame::lists([encoded(block)]);
    one.read = vec![0];
    assert!(!ok(data, &one), "one frame of all six");
    for (i, j) in [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (2, 3)] {
        let mut b = block.to_vec();
        b.swap(i, j);
        assert!(!ok(data, &blocked(&b)), "claims {i} and {j} swapped");
    }
    // frame 0's last claim in frame 1's list, or frame 1's first in frame 0's.
    for split in [pi1.len() - 1, pi1.len() + 1] {
        let mut f = PcsFrame::lists([encoded(&block[..split]), encoded(&block[split..])]);
        f.read = vec![0];
        assert!(!ok(data, &f), "the lists split at {split}");
    }
    for k in 0..block.len() {
        let mut b = block.to_vec();
        b[k].value += F192::ONE;
        assert!(!ok(data, &blocked(&b)), "claim {k}'s value changed");
        let mut b = block.to_vec();
        b[k].point[3] += F192::ONE;
        assert!(!ok(data, &blocked(&b)), "claim {k}'s point changed");
        let mut b = block.to_vec();
        b[k].ood += F192::ONE;
        assert!(!ok(data, &blocked(&b)), "claim {k}'s out-of-domain answer changed");
    }
    // A claim's root changed at its first, 32nd, 33rd and last bytes (either side of its two words' boundary).
    for k in 0..block.len() {
        for at in [0usize, 31, 32, 39] {
            let mut b = block.to_vec();
            b[k].root[at] ^= 1;
            assert!(!ok(data, &blocked(&b)), "claim {k}'s root byte {at} changed");
        }
    }
    // The frames' raw bytes (each the scheme's byte, then its 40-byte payload), as the transaction's frames 0 and 1:
    // each payload changed at one bit of its first hash's ends and of its second hash's 8 bytes', each frame cut,
    // zeroed and cut, or lengthened; a claim a payload in π2's frame (the format before 2026-12-19).
    {
        let (raw_a, raw_b) = (honest.frame_data(0), honest.frame_data(1));
        let mode = honest.mode;
        let with_raw = |a: Vec<u8>, b: Vec<u8>| {
            let mut f = PcsFrame::default();
            f.before = vec![Frame { mode, data: a }, Frame { mode, data: b }];
            f
        };
        assert!(ok(data, &with_raw(raw_a.clone(), raw_b.clone())), "the raw frames, untouched");
        let mut rejected = 0;
        for which in 0..2 {
            let pick = |a: Vec<u8>| if which == 0 { with_raw(a, raw_b.clone()) } else { with_raw(raw_a.clone(), a) };
            let raw = if which == 0 { raw_a.clone() } else { raw_b.clone() };
            for off in [0usize, 31, 32, 35, 39] {
                for bit in [0u8, 7] {
                    let mut bad = raw.clone();
                    bad[1 + off] ^= 1 << bit;
                    assert!(!ok(data, &pick(bad)), "frame {which}'s payload byte {off} bit {bit} changed");
                    rejected += 1;
                }
            }
            // The frame's length is checked (`== 1 + 40`): `FRAMEDATALOAD` pads with zeros, so a frame cut inside its
            // payload would otherwise pass when the payload's missing bytes are zero.
            for cut in [1usize, 2, 8, 9, 40] {
                assert!(!ok(data, &pick(raw[..raw.len() - cut].to_vec())), "frame {which} cut by {cut}");
                let mut zeroed = raw.clone();
                let n = zeroed.len();
                zeroed[n - cut..].fill(0);
                assert!(!ok(data, &pick(zeroed[..n - cut].to_vec())), "frame {which} zeroed and cut by {cut}");
                rejected += 2;
            }
            for junk in [1usize, 7, 39, 40] {
                assert!(!ok(data, &pick([&raw[..], &vec![0u8; junk][..]].concat())), "{junk} bytes appended");
                rejected += 1;
            }
        }
        let mut per_claim = vec![raw_b[0]];
        pi2.iter().for_each(|c| per_claim.extend(c.payload()));
        assert!(!ok(data, &with_raw(raw_a.clone(), per_claim)), "a payload a claim in the second frame");
        rejected += 1;
        println!("{rejected} raw frames changed, cut or lengthened rejected; every claim's root changed rejected");
    }
    assert!(!ok(data, &blocked(&block[..block.len() - 1])), "a claim missing");
    let mut b = block.to_vec();
    b.push(block[0].clone());
    assert!(!ok(data, &blocked(&b)), "a claim appended");
    let mut f = blocked(block);
    f.before = vec![Frame {
        mode: 4,
        data: [&[0x13u8][..], &[7u8; 40]].concat(),
    }];
    assert!(!ok(data, &f), "index 0 names a non-PCS frame");
    let mut moved = data.to_vec();
    *moved.last_mut().expect("the index") = 1;
    assert!(ok(&moved, &f), "index 1 names π2's first frame");
    let mut moved2 = data.to_vec();
    *moved2.last_mut().expect("the index") = 2;
    assert!(!ok(&moved2, &f), "index 2 names π2's second frame");
    // Two proofs in one transaction: another application's frame of PCS claims (a membership proof's, say) and π2's
    // two, in either order, the index choosing π2's first.
    let other = PcsFrame::k320((0..3).map(|j| vec![0x5a + j as u8; 8]));
    let mut f = blocked(block);
    f.before = other.frames();
    assert!(!ok(data, &f), "index 0 names the other proof's frame");
    assert!(ok(&moved, &f), "index 1 names π2's frames after the other proof's");
    let mut f = other.clone();
    f.before = blocked(block).frames();
    assert!(ok(data, &f), "index 0 names π2's frames before the other proof's");
    assert!(!ok(&moved, &f), "index 1 names π2's second frame and the other proof's");
    // Frames of the PCS scheme and the right payloads, but not dependency verification frames.
    let mut f = PcsFrame::default();
    f.before = blocked(block).frames().into_iter().map(|fr| Frame { mode: 1, ..fr }).collect();
    assert!(!ok(data, &f), "mode-1 frames with the right payloads");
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
    // The frames: π1's claims hashed in the circuit (their list's payload the contract reads as public words), then
    // the list of the others and π2's three, which the contract encodes from π2's public data and its reduction.
    let pi2_claims = prover::claims(circuit.log_n, &reduced, &roots, &setup.root(), setup.ood());
    let block: Vec<PcsClaim> = pi1_claims.iter().chain(&pi2_claims).cloned().collect();
    let expected = contract::expected_claims(&inst, &recorded, &reduced, &stream);
    let hashed_count = block.len() - expected.len();
    assert_eq!(&block[hashed_count..], &expected[..], "the claims from π2's public data and reduction are the frame's");
    let hashed: Vec<Vec<u8>> = block[..hashed_count].iter().map(PcsClaim::encode).collect();
    let words = prover::frame_words(&values);
    let list_hash: Vec<_> = (hashed_count > 0).then(|| pcs_claim::lean_pcs::k320(&hashed.concat())).into_iter().collect();
    assert_eq!(list_hash, words, "π2's public payload is the K320 of the vector's claims' list");
    println!(
        "π1's claims hashed in π2's circuit, one list: {hashed_count}; the contract encodes {} in frame {}",
        expected.len(),
        contract::claims_frame(&inst)
    );
    let data = calldata(&public_input, &stream);
    println!("pi2 calldata keccak {}", hex(&primitives::hash::hash(&data)));
    let (accepted, made) = contract::run(&inst, &recorded, &data, &block);
    assert!(accepted, "the contract accepts π2's proof of π1's real proof");
    assert_eq!(made, expected.iter().map(PcsClaim::encode).collect::<Vec<_>>(), "the claims the contract checks");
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
    if hashed_count > 0 {
        frame_and_calldata_attacks(&inst, &recorded, &data, &block);
    }
    // The transaction on the real calldata (its zero bytes are the proof's): a frame
    // transaction (EIP-8141, EIP-7976's floor), without `FRAME_TX_INTRINSIC_COST` and the per-frame costs.
    let (ok, execution) = contract::verifying_execution(&inst, &recorded, &data, &block);
    assert!(ok);
    let zero = data.iter().filter(|&&b| b == 0).count();
    let alone = contract::transaction_of(&inst, &data, execution, &[]);
    println!(
        "the real calldata: {} B ({zero} zero); execution {execution} (the verifying build); standard {}, floor {}: {}",
        data.len(),
        alone.standard,
        alone.floor,
        alone.total
    );
    let frame = contract::block(&inst, &block).data();
    let with = contract::transaction_of(&inst, &data, execution, &block);
    println!(
        "with its frames of PCS claims ({} B, {} claims) and pcs_gas ({}): standard {}, floor {}: {}",
        frame.len(),
        block.len(),
        leanvm_statement::evm::machine::pcs_gas(true),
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
    // compiler compute cannot change a byte of what is proved or deployed (re-pinned 2026-12-19 for π2v9: π1's claims
    // hashed as one list, two frames, `docs/night/listhash.md`).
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
                "10fdf904765d72bd75bea336d56fc2ee11afaa1b5354177b4d621f5e973f24bf",
                "1bcac0a6a6b968220e9db3652a15278c782ee7636b2be1c6ce3e0e4950004e55d2847af22999a6d7",
                "6e453189c42fc5e3c3aeb9618060d59681d790937f0b68dabdc9f408bc9a72dd9e290b02d6897927",
                "5008ddc72a63a987651599bb72b8a460e0b1891111860fc4f961fd07ac9ecd61",
                "d38fa931bcfe52d520e941423fe65572a02cbd83974a4d90092b3725391d93e5",
            ],
            "π2's proof and contract at the reference"
        );
        assert_eq!((execution, alone.total, with.total), (19_416, 25_412, 34_376), "π2's gas at the reference");
    }
}
