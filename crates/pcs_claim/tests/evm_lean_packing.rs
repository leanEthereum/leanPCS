// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! `evm_link`'s check of a declared list of leanPCS claims ([`evm_link::Item::DeclaredLeanClaims`]) on revm, a frame of
//! PCS claims of one 40-byte payload, `K320` of the claims concatenated: the bytes the contract packs and hashes are
//! the claims' encodings, the list declared passes, any other list (a claim changed, missing, extra,
//! reordered, moved to another frame), payload or frame reverts; two frames; and its gas.

use evm_link::op;
use evm_link::{Ending, Item, LeanClaimWords, Options, Program, assemble, declared_lean_claims};
use leanvm_statement::evm::machine::{self, PcsFrame};
use pcs_claim::lean_pcs::{PcsClaim, claim_len, k320};
use primitives::field::F192;
use rand::{Rng as _, SeedableRng as _, rngs::StdRng};

const TAG: &str = "test";

fn word(x: F192) -> [u8; 32] {
    op::word([x.c0, x.c1, x.c2])
}

fn claim(rng: &mut StdRng, n: usize, seed: u8) -> PcsClaim {
    PcsClaim {
        n: n as u8,
        root: std::array::from_fn(|i| (i as u8).wrapping_mul(37) ^ seed),
        ood: rng.random::<F192>(),
        point: (0..n).map(|_| rng.random()).collect::<Vec<F192>>(),
        value: rng.random::<F192>(),
    }
}

/// A contract whose outputs are these claims' words (copied from its code: the root's first 32 bytes, a word whose
/// top 8 bytes are its last 8 and whose others are junk, ood, point, value), checking the first `checked` as the list
/// of the frame the last calldata byte names; the even claims' ood as a storage slot holds it, the root's last 8 bytes
/// on top.
fn contract(claims: &[PcsClaim], checked: usize) -> Vec<u8> {
    contract_in(claims, &vec![0; checked])
}

/// The same, claim `k` checked in the list of frame `frames[k]` after the one named (`frames.len()` claims checked).
fn contract_in(claims: &[PcsClaim], frames: &[usize]) -> Vec<u8> {
    let checked = frames.len();
    let mut data = Vec::new();
    let mut words = Vec::new();
    for (index, c) in claims.iter().enumerate() {
        let first = data.len() / 32;
        data.extend(&c.root[..32]);
        let mut tail = [0xa5u8; 32];
        tail[..8].copy_from_slice(&c.root[32..]);
        data.extend(tail);
        let mut ood = word(c.ood);
        if index % 2 == 0 {
            ood[..8].copy_from_slice(&c.root[32..]);
        }
        data.extend(ood);
        for &x in c.point.iter().chain([&c.value]) {
            data.extend(word(x));
        }
        let n = c.point.len();
        words.push(LeanClaimWords {
            root: [first, first + 1],
            ood: first + 2,
            point: (first + 3..first + 3 + n).collect(),
            value: first + 3 + n,
            frame: frames.get(index).copied().unwrap_or(0),
        });
    }
    let outputs = data.len() / 32;
    let calldata_len = 1;
    let mut items = vec![(
        Item::CopyConst {
            first: 0,
            words: outputs,
            data: 0,
        },
        TAG,
    )];
    items.extend(
        declared_lean_claims(calldata_len, frames.iter().max().map_or(0, |f| f + 1), &words[..checked])
            .into_iter()
            .map(|item| (item, TAG)),
    );
    let program = Program {
        items,
        data,
        scratch: 0,
        outputs,
        ending: Ending::Attest,
        calldata_len,
    };
    assemble(&program, &Options::default()).code
}

fn run(code: &[u8], frame: &PcsFrame) -> machine::Outcome {
    machine::call(code, &[], &[machine::PCS_FRAME], frame)
}

fn frame(claims: &[&PcsClaim]) -> PcsFrame {
    PcsFrame::k320(claims.iter().map(|c| c.encode()))
}

/// A frame of PCS claims' payload: [`k320`] of the claims' encodings concatenated.
fn payload(claims: &[&PcsClaim]) -> [u8; 40] {
    k320(&claims.iter().flat_map(|c| c.encode()).collect::<Vec<u8>>())
}

#[test]
fn a_declared_lean_claim_is_packed_as_encoded_and_passes() {
    let mut rng = StdRng::seed_from_u64(21);
    for n in [1usize, 16, 24, 26, 28, 32] {
        let c = claim(&mut rng, n, n as u8);
        let code = contract(std::slice::from_ref(&c), 1);
        let pcs = frame(&[&c]);
        assert_eq!(pcs.data()[1..], payload(&[&c]));
        assert_eq!(payload(&[&c]), k320(&c.encode()));
        let outcome = run(&code, &pcs);
        assert!(outcome.attests(), "n = {n}");
        assert_eq!(outcome.claims, vec![c.encode()], "n = {n}: the bytes hashed");
        assert_eq!(claim_len(n), c.encode().len());
        assert_eq!(evm_link::wire::lean_claim_len(n), claim_len(n));
    }
}

#[test]
fn another_lean_claim_payload_or_frame_reverts() {
    let mut rng = StdRng::seed_from_u64(22);
    let c = claim(&mut rng, 24, 1);
    let code = contract(std::slice::from_ref(&c), 1);
    let mut others = Vec::new();
    let mut other = c.clone();
    other.value += F192::ONE;
    others.push(other);
    for at in [0usize, 31, 32, 39] {
        let mut other = c.clone();
        other.root[at] ^= 1;
        others.push(other);
    }
    let mut other = c.clone();
    other.ood += F192::ONE;
    others.push(other);
    for other in &others {
        assert!(!run(&code, &frame(&[other])).attests());
    }
    // A payload's last byte or first changed, no claim, another scheme.
    assert!(!run(&code, &PcsFrame::k320([])).attests());
    let mut bad = frame(&[&c]);
    bad.scheme = 0x10;
    assert!(!run(&code, &bad).attests());
    // The payload's bytes, one at a time: a frame of its scheme then these 40 bytes.
    for at in 0..40 {
        let mut data = frame(&[&c]).data();
        data[1 + at] ^= 1;
        let mut pcs = PcsFrame::k320([]);
        pcs.before.push(machine::Frame {
            mode: op::DEP_VERIFY_FRAME_MODE,
            data,
        });
        // The frame named is the first, the doctored one.
        assert!(!run(&code, &pcs).attests(), "payload byte {at}");
    }
}

/// A list of three claims: the frame's one payload is `K320` of their encodings concatenated; the machine splits the
/// list back. Every other list is rejected: reordered, a claim missing or extra (one repeated, another's), each claim
/// changed; and frames of another length (cut, extended) or a payload per claim (the format before 2026-12-19).
#[test]
fn lean_claims_are_checked_as_one_list_in_order() {
    let mut rng = StdRng::seed_from_u64(23);
    let claims: Vec<PcsClaim> = (0..3).map(|k| claim(&mut rng, 24 + 2 * k, k as u8)).collect();
    let code = contract(&claims, 3);
    let all: Vec<&PcsClaim> = claims.iter().collect();
    let honest = frame(&all);
    assert_eq!(honest.data().len(), 1 + 40);
    assert_eq!(honest.data()[1..], payload(&all));
    let outcome = run(&code, &honest);
    assert!(outcome.attests());
    assert_eq!(outcome.claims, claims.iter().map(PcsClaim::encode).collect::<Vec<_>>());
    for order in [[1, 0, 2], [0, 2, 1], [2, 1, 0], [1, 2, 0]] {
        assert!(!run(&code, &frame(&order.map(|k| &claims[k]))).attests(), "{order:?}");
    }
    for missing in 0..3 {
        let some: Vec<&PcsClaim> = (0..3).filter(|&k| k != missing).map(|k| &claims[k]).collect();
        assert!(!run(&code, &frame(&some)).attests(), "{missing} missing");
    }
    let extra = claim(&mut rng, 20, 9);
    for list in [vec![&claims[0], &claims[1], &claims[2], &claims[2]], vec![&extra, &claims[0], &claims[1], &claims[2]]] {
        assert!(!run(&code, &frame(&list)).attests(), "an extra claim");
    }
    for k in 0..3 {
        let mut other = claims.clone();
        other[k].point[0] += F192::ONE;
        assert!(!run(&code, &frame(&other.iter().collect::<Vec<_>>())).attests(), "claim {k} changed");
    }
    // The honest payload in frames of another length; the claims each in its own payload (one frame of 121 bytes).
    let raw = honest.data();
    let as_frame = |data: Vec<u8>| {
        let mut pcs = PcsFrame::default();
        pcs.before.push(machine::Frame { mode: op::DEP_VERIFY_FRAME_MODE, data });
        pcs
    };
    assert!(run(&code, &as_frame(raw.clone())).attests(), "the honest bytes as a raw frame");
    for cut in [1, 8, 9, 40] {
        assert!(!run(&code, &as_frame(raw[..raw.len() - cut].to_vec())).attests(), "{cut} cut");
        let mut zeroed = raw.clone();
        let n = zeroed.len();
        zeroed[n - cut..].fill(0);
        assert!(!run(&code, &as_frame(zeroed[..n - cut].to_vec())).attests(), "{cut} zeroed and cut");
    }
    for junk in [1, 32, 40] {
        assert!(!run(&code, &as_frame([&raw[..], &vec![0; junk]].concat())).attests(), "{junk} zeros appended");
    }
    let mut per_claim = vec![op::PCS_SCHEME];
    claims.iter().for_each(|c| per_claim.extend(payload(&[c])));
    assert!(!run(&code, &as_frame(per_claim)).attests(), "a payload per claim");
}

/// Two frames: claims 0 and 1 in the named frame's list, claim 2 in the next's. Accepted with both frames in order;
/// rejected with one list, the frames swapped, a claim in the other frame, the second frame missing, or the calldata
/// naming the second.
#[test]
fn lean_claims_in_two_frames() {
    let mut rng = StdRng::seed_from_u64(25);
    let claims: Vec<PcsClaim> = (0..3).map(|k| claim(&mut rng, 20 + k, k as u8)).collect();
    let code = contract_in(&claims, &[0, 0, 1]);
    let lists = |a: &[usize], b: &[usize]| {
        PcsFrame::lists([a.iter().map(|&k| claims[k].encode()).collect(), b.iter().map(|&k| claims[k].encode()).collect()])
    };
    let honest = lists(&[0, 1], &[2]);
    let outcome = run(&code, &honest);
    assert!(outcome.attests());
    assert_eq!(outcome.claims, claims.iter().map(PcsClaim::encode).collect::<Vec<_>>());
    assert!(!run(&code, &frame(&claims.iter().collect::<Vec<_>>())).attests(), "one list");
    assert!(!run(&code, &lists(&[2], &[0, 1])).attests(), "the frames swapped");
    assert!(!run(&code, &lists(&[0], &[1, 2])).attests(), "a claim in the other frame");
    assert!(!run(&code, &lists(&[0, 1, 2], &[])).attests(), "every claim in the first frame");
    assert!(!run(&code, &frame(&[&claims[0], &claims[1]])).attests(), "no second frame");
    let mut later = honest.clone();
    later.before.push(machine::Frame { mode: op::DEP_VERIFY_FRAME_MODE, data: vec![op::PCS_SCHEME; 41] });
    assert!(!run(&code, &later).attests(), "the frames after another");
    assert!(machine::call(&code, &[], &[1], &later).attests(), "named");
}

/// The gas of one more leanPCS claim in a declared list, by `n`.
#[test]
#[ignore]
fn lean_gas_per_claim() {
    let mut rng = StdRng::seed_from_u64(24);
    println!("{:>4} {:>8} {:>12}", "n", "bytes", "gas a claim");
    for n in [16usize, 24, 26, 28] {
        let claims = [claim(&mut rng, n, 1), claim(&mut rng, n, 2)];
        let gas = |checked: usize| {
            let outcome = run(
                &contract(&claims, checked),
                &frame(&claims[..checked].iter().collect::<Vec<_>>()),
            );
            assert!(outcome.attests());
            outcome.execution
        };
        println!("{n:>4} {:>8} {:>12}", claim_len(n), gas(2) - gas(1));
    }
}
