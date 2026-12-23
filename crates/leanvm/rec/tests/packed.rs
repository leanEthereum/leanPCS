// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π2's PIOP on D8t with two permutations a cell (`circuit::keccak8p`, `notes/x6h-arith.md`): a cubic χ, a quotient
//! below `3N` in `Q`'s slots `H`, `A`, `C`, `B`. On a small circuit (two one-block Keccak-256 in one pair of
//! permutations, a digest bound by the statement's port):
//!
//! - the honest proof's three claims hold on the stacks, its openings are verified by `lean_pcs_verifier`, and the
//!   contract is the Rust verifier word for word (`contract::parity`);
//! - the prover's fast slots are the reference's (`PI2_SLOTS_CHECK`, set here);
//! - a changed word at a wired cell of every role of every Keccak region (another element of `GF(4)`: the other
//!   instance's bit, both bits; and a word outside `GF(4)`) is rejected by `spec::Circuit::check` and leaves a false
//!   claim on `Q`;
//! - a changed fold value or `σ(t)` in the stream leaves a false claim.
//! - another statement on the honest witness (a dishonest public side) leaves a false claim on `Q`.
//!
//! `cargo test --release -p leanvm_rec --test packed -- --nocapture`

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

use leanvm_rec::circuit::keccak::{Bit, Constants};
use leanvm_rec::circuit::keccak8p::D8p;
use leanvm_rec::circuit::layout::{Builder, Finished};
use leanvm_rec::circuit::pack4::omega;
use leanvm_rec::circuit::spec::{PublicInputs, Source};
use leanvm_rec::circuit::units::{Bools, Packer, Ports};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::contract::{self, Instance, record_verifier};
use leanvm_rec::pi2::prover::{self, Setup, claims_hold, open, prove, prove_with, verify_openings};
use leanvm_rec::pi2::verifier::{Spec, verify};
use leanvm_statement::field::K;
use leanvm_statement::transcript::{Checks, keccak256};

/// One block of Keccak-256's sponge on `message` (under 136 bytes): its bits free, the padding constant.
fn block(b: &mut Builder, bools: &mut Bools, message: &[u8]) -> Vec<Bit> {
    let mut bytes = [0u8; 200];
    bytes[..message.len()].copy_from_slice(message);
    bytes[message.len()] ^= 0x01;
    bytes[135] ^= 0x80;
    (0..1600)
        .map(|i| {
            let bit = bytes[i / 8] >> (i % 8) & 1 == 1;
            if i / 8 < message.len() {
                Bit::V(bools.bit_and_copy(b, bit).1)
            } else if bit {
                Bit::One
            } else {
                Bit::Zero
            }
        })
        .collect()
}

/// Two messages hashed in one pair; the first's digest is the statement (a four-limb port).
fn built(ma: &[u8], mb: &[u8]) -> (Finished, PublicInputs) {
    built_with(ma, mb, None)
}

/// [`built`]; with `second`, the second message's first bit is that word instead (a setup constant, no bit), and no
/// statement port is made: the circuit's only ports are the booleanity checks of the second permutation's input.
fn built_with(ma: &[u8], mb: &[u8], second: Option<K>) -> (Finished, PublicInputs) {
    let mut b = Builder::new(3);
    let mut constants = Constants::new();
    let mut bools = Bools::new(&mut b);
    let mut packer = Packer::new(&mut b);
    let mut ports = Ports::new(&mut b);
    let mut keccak = D8p::new(&mut b);
    let (ia, mut ib) = (block(&mut b, &mut bools, ma), block(&mut b, &mut bools, mb));
    if let Some(word) = second {
        ib[0] = Bit::V(constants.setup_constant(&mut b, word));
    }
    let (oa, _) = keccak.permute_pair(&mut b, &mut constants, &ia, &ib, (4, 4), None);
    // The second permutation's input bits are checked: `c² + c` of each to a zero port, three a port.
    let checks = keccak.take_checks();
    assert_eq!(checks.len(), 8 * mb.len(), "a check a bit of the second message");
    for group in checks.chunks(3) {
        let mut zeros = group.to_vec();
        while zeros.len() < 3 {
            zeros.push(constants.fresh(&mut b, K(0)));
        }
        ports.port(&mut b, &zeros, Source::Zero);
    }
    // The statement's limb `l` is its bytes `8l .. 8l + 8` big-endian: bit `e` of the limb is bit `e % 8` of byte
    // `8l + 7 - e / 8`.
    let limbs: Vec<_> = (0..4)
        .map(|l| {
            let bits: Vec<(usize, u32)> = (0..64).map(|e| (e, oa[8 * (8 * l + 7 - e / 8) + e % 8])).collect();
            packer.pack(&mut b, &mut constants, &bits)
        })
        .collect();
    if second.is_none() {
        ports.port(&mut b, &limbs, Source::Statement);
    }
    constants.close(&mut b);
    let f = b.finish();
    let public = PublicInputs {
        statement: keccak256(ma),
        roots: vec![],
        elements: vec![],
        claim_hashes: vec![],
    };
    (f, public)
}

/// The second permutation's input may depend on the first's output, which is unpacked from the pair's own cells: its
/// bits are checked. A word that is no bit there (every pull still its push, the cells outside `GF(4)`) is rejected at
/// a zero port; a bit is accepted.
#[test]
fn a_second_input_that_is_no_bit_is_rejected() {
    let (ma, mb) = (b"first".to_vec(), b"second".to_vec());
    for (word, holds) in [(K(1), true), (K(0), true), (K(5), false), (omega(), false)] {
        let (f, public) = built_with(&ma, &mb, Some(word));
        let result = f.circuit.check(&f.witness, &public);
        assert_eq!(
            result.is_ok(),
            holds,
            "the second input's first bit {:#x}: {result:?}",
            word.0
        );
    }
}

#[test]
fn packed_piop() {
    // SAFETY: set before any thread of this test reads it.
    unsafe { std::env::set_var("PI2_SLOTS_CHECK", "1") };
    let (ma, mb) = (b"two permutations".to_vec(), vec![0xa5u8; 77]);
    let (f, public) = built(&ma, &mb);
    assert_eq!(f.circuit.check(&f.witness, &public), Ok(()), "the circuit holds");
    let circuit = adapt::adapt(&f.circuit);
    assert!(circuit.cubic() && circuit.log_row == 3);
    let spec = Spec::of(&circuit);
    assert!(spec.cubic);
    let setup = Setup::new(&circuit);
    let pi1_iv = [0x11; 32];
    let iv = prover::iv(&pi1_iv, &circuit.digest(), &setup.root(), setup.ood(), circuit.log_n);
    let (statement, values) = adapt::public_values(&public);
    let claim = contract::claim_of(&statement);
    let witness = adapt::witness(&f.witness);
    println!(
        "N = 2^{}, {} positions used, {} pairs, {} groups",
        circuit.log_n,
        f.stats.positions_used,
        spec.pairs.len(),
        spec.groups.len()
    );

    // The honest proof.
    let proved = prove(&circuit, &spec, &setup, &iv, &claim, &values, &witness);
    assert_eq!(claims_hold(&proved, &setup), [true; 3], "the honest claims hold");
    let stream = proved.stream.clone();
    let (reduced, roots, openings) = open(proved, &setup);
    verify_openings(circuit.log_n, &reduced, &roots, &setup.root(), setup.ood(), &openings)
        .expect("the openings verify");
    let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &pi1_iv, &f.circuit.calls);
    let recorded = record_verifier(&spec);
    contract::parity(&inst, &recorded, &claim, &stream);
    println!("honest: the three claims hold, the openings verify, the contract is the verifier");

    // The stream: each fold value and σ(t) changed leaves a false claim (the verifier's own on the changed stream).
    let at = stream.len() - 24 * 9;
    for k in 0..9 {
        let mut bad = stream.clone();
        bad[at + 24 * k + 23] ^= 1;
        let honest = prove(&circuit, &spec, &setup, &iv, &claim, &values, &witness);
        match verify(&spec, &iv, &claim, &bad, Checks::Enforce) {
            Err(_) => {}
            Ok((other, _)) => {
                let mut proved = honest;
                proved.reduced = other;
                assert!(
                    claims_hold(&proved, &setup).contains(&false),
                    "value {k} of the stream changed: a false claim"
                );
            }
        }
    }
    println!("the stream's 8 fold values and σ(t): each changed leaves a false claim");

    // Another statement on the honest witness (the port pushes the true digest, the public side claims another): the
    // copy sum is not `c(α)`, and no slot of `Q` absorbs the difference (the layout lemma, `notes/x6h-arith.md` §4).
    for byte in [0usize, 13, 31] {
        let mut other = public.clone();
        other.statement[byte] ^= 0x40;
        let (statement, values) = adapt::public_values(&other);
        let claim = contract::claim_of(&statement);
        let proved = prove_with(&circuit, &spec, &setup, &iv, &claim, &values, &witness, false);
        let holds = claims_hold(&proved, &setup);
        assert!(
            !holds[2],
            "another statement (byte {byte}): the claim on Q is false ({holds:?})"
        );
    }
    println!("another statement on the honest witness: the claim on Q is false");

    // A changed word at a wired cell of every role of every Keccak region.
    let w = 8usize;
    let (om, mut seed, mut tried) = (omega(), 0x0123_4567_89ab_cdefu64, 0usize);
    for block in &f.circuit.blocks {
        let name = &f.circuit.regions[block.region as usize].name;
        if !name.starts_with("keccak") {
            continue;
        }
        let rows = 1usize << block.log_rows;
        for role in 0..w {
            // A row of the block whose cell of this role is wired (not a self-loop no formula reads).
            let Some(i) = (0..64)
                .map(|_| {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    (block.row as usize + seed as usize % rows) * w + role
                })
                .find(|&i| f.circuit.sigma[i] as usize != i)
            else {
                continue;
            };
            for delta in [om, om * om, K(1), K(0x1234_5678)] {
                let mut bad = f.witness.clone();
                bad[i] = bad[i] + delta;
                assert!(
                    f.circuit.check(&bad, &public).is_err(),
                    "{name} role {role}: caught by the circuit"
                );
                let proved = prove_with(
                    &circuit,
                    &spec,
                    &setup,
                    &iv,
                    &claim,
                    &values,
                    &adapt::witness(&bad),
                    false,
                );
                let holds = claims_hold(&proved, &setup);
                assert!(
                    !holds[2],
                    "{name} role {role} + {:#x}: the claim on Q is false ({holds:?})",
                    delta.0
                );
                tried += 1;
            }
        }
    }
    println!("{tried} changed cells over the Keccak regions' roles: each leaves a false claim on Q");
    assert!(tried >= 4 * 5 * 6, "every Keccak region's wired roles");
}
