// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! `evm_link`'s check of a declared leanPCS claim ([`evm_link::Item::DeclaredLeanClaim`]) on revm, with a frame of
//! 40-byte `K320` payloads: the bytes the contract packs and hashes are [`pcs_claim::lean_pcs::PcsClaim::encode`]'s,
//! the claim declared passes, any other claim, payload or frame reverts; and its gas.

use evm_link::op;
use evm_link::{Ending, Item, LeanClaimWords, Options, Program, assemble, declared_lean_claims};
use leanvm_statement::evm::machine::{self, Payload, PcsFrame};
use pcs_claim::lean_pcs::{PcsClaim, claim_len};
use primitives::field::F192;
use primitives::test_rng::Rng;

const TAG: &str = "test";

fn word(x: F192) -> [u8; 32] {
    op::word([x.c0, x.c1, x.c2])
}

fn claim(rng: &mut Rng, n: usize, seed: u8) -> PcsClaim {
    PcsClaim {
        n: n as u8,
        root: std::array::from_fn(|i| (i as u8).wrapping_mul(37) ^ seed),
        ood: rng.ext(),
        point: rng.ext_vec(n),
        value: rng.ext(),
    }
}

/// A contract whose outputs are these claims' words (copied from its code: the root's first 32 bytes, a word whose
/// top 8 bytes are its last 8 and whose others are junk, ood, point, value), checking the first `checked` as payloads
/// `0, 1, ...` of the frame the last calldata byte names; the even claims' ood as a storage slot holds it, the root's
/// last 8 bytes on top.
fn contract(claims: &[PcsClaim], checked: usize) -> Vec<u8> {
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
            index,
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
        declared_lean_claims(calldata_len, &words[..checked])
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

#[test]
fn a_declared_lean_claim_is_packed_as_encoded_and_passes() {
    let mut rng = Rng::new(21);
    for n in [1usize, 16, 24, 26, 28, 32] {
        let c = claim(&mut rng, n, n as u8);
        let code = contract(std::slice::from_ref(&c), 1);
        let pcs = frame(&[&c]);
        assert_eq!(pcs.data()[1..], c.payload());
        let outcome = run(&code, &pcs);
        assert!(outcome.attests(), "n = {n}");
        assert_eq!(outcome.claims, vec![c.encode()], "n = {n}: the bytes hashed");
        assert_eq!(claim_len(n), c.encode().len());
        assert_eq!(evm_link::wire::lean_claim_len(n), claim_len(n));
    }
}

#[test]
fn another_lean_claim_payload_or_frame_reverts() {
    let mut rng = Rng::new(22);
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
    // Version 1's payload of the same claim, a payload's last byte or first changed, no claim, another scheme.
    let mut keccak = frame(&[&c]);
    keccak.payload = Payload::Keccak256;
    assert!(!run(&code, &keccak).attests());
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

#[test]
fn lean_claims_are_checked_as_payloads_in_order() {
    let mut rng = Rng::new(23);
    let claims: Vec<PcsClaim> = (0..3).map(|k| claim(&mut rng, 24 + 2 * k, k as u8)).collect();
    let code = contract(&claims, 3);
    let outcome = run(&code, &frame(&claims.iter().collect::<Vec<_>>()));
    assert!(outcome.attests());
    assert_eq!(outcome.claims, claims.iter().map(PcsClaim::encode).collect::<Vec<_>>());
    assert!(!run(&code, &frame(&[&claims[1], &claims[0], &claims[2]])).attests());
}

/// The gas of checking one declared leanPCS claim, by `n`.
#[test]
#[ignore]
fn lean_gas_per_claim() {
    let mut rng = Rng::new(24);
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
