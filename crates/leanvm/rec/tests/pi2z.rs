// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The sumcheck π2 (`leanvm_rec::pi2z`, `docs/pi2z.md`) on the synthetic circuits of `pi2::synth` (rows of 16):
//! the honest proof's three claims hold and its openings verify; a flipped stream byte, a broken push, a public element
//! or the public input changed leave a false claim; the contract is the Rust verifier word for word and returns the
//! statement of the honest claims; calldata flipped or cut is rejected.

mod support;

use leanvm_statement::field::E;
use leanvm_statement::transcript::{Checks, Iv, STATE_BYTES};
use support::deep;

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

use leanvm_rec::circuit::spec::CallWord;
use leanvm_rec::pi2::circuit::{Circuit, NONE};
use leanvm_rec::pi2::contract::{self, Instance, calldata, record_verifier, sample_stream};
use leanvm_rec::pi2::prover::{PublicValue, iv, public_scalars};
use leanvm_rec::pi2::synth::{self, Built, Design};
use leanvm_rec::pi2::verifier::{Fold, Spec, verify};
use leanvm_rec::pi2z::prover::{Setup, claims, claims_hold, open, prove, verify_openings};
use leanvm_statement::evm::machine::element_word;
use primitives::field::{F64, F192};

const PI1_IV: Iv = [0x11; STATE_BYTES];

struct Fixture {
    circuit: Circuit,
    witness: Vec<F64>,
    public_input: [u8; 32],
    values: Vec<PublicValue>,
    spec: Spec,
    setup: Setup,
    iv: Iv,
}

fn built(design: &Design, fold: Fold) -> Fixture {
    let Built {
        circuit,
        witness,
        public_input,
        values,
        ..
    } = synth::build(design, 0x5eed);
    let public = public_scalars(&public_input, &values);
    circuit
        .check(&witness, &public, F192::new(0x1234, 0x5678, 0x9abc))
        .expect("the witness satisfies the circuit");
    let spec = Spec::of(&circuit).with_fold(&circuit, fold).with_sumcheck(&circuit);
    let setup = Setup::new(&circuit);
    let iv = iv(&PI1_IV, &circuit.digest(), &setup.root(), setup.ood(), circuit.log_n);
    Fixture {
        circuit,
        witness,
        public_input,
        values,
        spec,
        setup,
        iv,
    }
}

/// Positions no formula reads, no pair covers and that push to themselves: their value is free.
fn unconstrained(circuit: &Circuit) -> Vec<bool> {
    let pair_of = circuit.pair_of();
    let width = circuit.width();
    let mut read = vec![false; circuit.n()];
    for (i, &p) in pair_of.iter().enumerate() {
        if p != NONE {
            let row = i & !(width - 1);
            for c in circuit.formulas[circuit.pairs[p as usize].formula].cells() {
                read[row + c] = true;
            }
        }
    }
    (0..circuit.n())
        .map(|i| pair_of[i] == NONE && circuit.sigma[i] as usize == i && !read[i])
        .collect()
}

fn proof(f: &Fixture, public_input: &[u8; 32], values: &[PublicValue], w: &[F64], check: bool) -> Vec<bool> {
    let proved = prove(
        &f.circuit,
        &f.spec,
        &f.setup,
        &f.iv,
        &contract::claim_of(public_input),
        values,
        w,
        check,
    );
    claims_hold(&proved, &f.setup)
}

fn honest_and_mutated(design: Design, fold: Fold, mutations: usize) {
    let f = built(&design, fold);
    let z = f.spec.sumcheck.clone().expect("the sumcheck spec");
    let claim = contract::claim_of(&f.public_input);
    let proved = prove(
        &f.circuit, &f.spec, &f.setup, &f.iv, &claim, &f.values, &f.witness, true,
    );
    assert_eq!(claims_hold(&proved, &f.setup), vec![true; 3], "the honest claims hold");
    let stream = proved.stream.clone();
    assert_eq!(
        stream.len(),
        f.circuit.reads.iter().map(|r| r.bytes()).sum::<usize>() + 64 + z.stream_bytes(fold)
    );
    println!(
        "2^{} positions, rows of {}: {} pairs, {} formulas; stream {} B; {:?}",
        f.circuit.log_n,
        f.circuit.width(),
        f.circuit.pairs.len(),
        z.groups.len(),
        stream.len(),
        proved.timings
    );
    let (reduced, roots, openings) = open(proved, &z, &f.setup);
    assert_eq!(
        verify_openings(&z, &reduced, &roots, &f.setup.root(), f.setup.ood(), &openings),
        Ok(())
    );
    // A flipped byte of the stream: the claims are not those the openings prove.
    for at in (0..stream.len()).step_by(97).chain([stream.len() - 1]) {
        let mut bad = stream.clone();
        bad[at] ^= 0x20;
        if let Ok((other, _)) = verify(&f.spec, &f.iv, &claim, &bad, Checks::Enforce) {
            assert!(
                verify_openings(&z, &other, &roots, &f.setup.root(), f.setup.ood(), &openings).is_err(),
                "byte {at} flipped"
            );
        }
    }
    // A broken push: some claim false.
    let free = unconstrained(&f.circuit);
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut tried = 0;
    while tried < mutations {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        let i = (state % f.circuit.n() as u64) as usize;
        if free[i] {
            continue;
        }
        tried += 1;
        let mut bad = f.witness.clone();
        bad[i] += F64(1 + (state >> 40));
        let holds = proof(&f, &f.public_input, &f.values, &bad, false);
        assert!(holds.contains(&false), "position {i} changed: {holds:?}");
    }
    // A public element changed: the copy argument's sum is not the public side's, `H`'s claim false.
    let mut values = f.values.clone();
    let k = values
        .iter()
        .position(|v| matches!(v, PublicValue::Scalar(_)))
        .expect("an element");
    if let PublicValue::Scalar(x) = &mut values[k] {
        *x += F192::new(0, 1, 0);
    }
    assert!(proof(&f, &f.public_input, &values, &f.witness, false).contains(&false));
    let mut public_input = f.public_input;
    public_input[3] ^= 4;
    assert!(proof(&f, &public_input, &f.values, &f.witness, false).contains(&false));
}

#[test]
fn small_d16v() {
    deep(|| honest_and_mutated(synth::small_d16v(11), Fold::Values, 24));
}

#[test]
fn small_block() {
    deep(|| honest_and_mutated(synth::small_block(11), Fold::Values, 24));
}

/// The block fold of the row's cells (S32's), on the small circuit whose products are in halves of the row.
#[test]
fn small_block_fold() {
    deep(|| honest_and_mutated(synth::small_block(11), Fold::Block, 24));
}

/// π1's claims for a small circuit (as `tests/pi2.rs`'s).
fn small_pi1() -> Vec<Vec<CallWord>> {
    let c = |b: u8| CallWord::Const([b; 32]);
    let t = |b: u8| {
        let mut w = [0u8; 32];
        w[..8].fill(b);
        CallWord::Const(w)
    };
    let e = |k: u64| CallWord::Const(element_word(E::new(k, 0, 0)));
    let x = CallWord::Element;
    vec![
        vec![CallWord::Root(0), CallWord::RootTail(0), x(0), x(1), x(2), x(1)],
        vec![CallWord::Root(1), CallWord::RootTail(1), x(2), x(1), x(0), x(1)],
        vec![c(9), t(9), e(3), x(0), x(2), x(2)],
        vec![c(8), t(8), e(4), x(2), e(0), x(1)],
        vec![c(7), t(7), e(5), x(2), e(0), x(0)],
    ]
}

fn contract_checks(design: Design, fold: Fold) {
    deep(move || {
        let f = built(&design, fold);
        let z = f.spec.sumcheck.clone().expect("the sumcheck spec");
        let pi1 = small_pi1();
        let inst = Instance::new(&f.circuit, &f.spec, f.setup.root(), f.setup.ood(), &PI1_IV, &pi1);
        assert_eq!(inst.iv, f.iv);
        let recorded = record_verifier(&f.spec);
        let claim = contract::claim_of(&f.public_input);
        let proved = prove(
            &f.circuit, &f.spec, &f.setup, &f.iv, &claim, &f.values, &f.witness, true,
        );
        let stream = proved.stream.clone();
        assert_eq!(stream.len(), recorded.stream_len);
        let words = contract::parity(&inst, &recorded, &claim, &stream);
        contract::parity(
            &inst,
            &recorded,
            &contract::claim_of(&[0x5a; 32]),
            &sample_stream(stream.len(), 7),
        );
        println!("parity: {words} words");
        let (reduced, roots, openings) = open(proved, &z, &f.setup);
        assert_eq!(
            verify_openings(&z, &reduced, &roots, &f.setup.root(), f.setup.ood(), &openings),
            Ok(())
        );
        let block = contract::expected_claims(&inst, &recorded, &reduced, &stream);
        let data = calldata(&claim, &stream);
        assert!(contract::accepts(&inst, &recorded, &data, &block));
        assert_eq!(
            contract::run(&inst, &recorded, &data),
            Some(leanvm_rec::pi2::verifier::statement(&f.spec, &stream, &block))
        );
        let pi2 = claims(&z, &reduced, &roots, &f.setup.root(), f.setup.ood());
        assert_eq!(block[pi1.len()..], pi2[..]);
        for at in (0..data.len()).step_by(13).chain([data.len() - 1]) {
            let mut bad = data.clone();
            bad[at] ^= 1;
            assert!(
                !contract::accepts(&inst, &recorded, &bad, &block),
                "calldata byte {at} flipped"
            );
        }
        assert_eq!(contract::run(&inst, &recorded, &data[..data.len() - 1]), None);
        assert_eq!(contract::run(&inst, &recorded, &[&data[..], &[0]].concat()), None);
        if fold == Fold::Block {
            let mut zeroed = stream.clone();
            let b_at = stream.len() - 24 * (1 << (f.circuit.log_row - 1));
            zeroed[b_at..].fill(0);
            assert_eq!(
                verify(&f.spec, &f.iv, &claim, &zeroed, Checks::Enforce).err(),
                Some(leanvm_statement::VerifierError::RecDegenerate),
                "a zero half row"
            );
            assert_eq!(
                contract::run(&inst, &recorded, &calldata(&claim, &zeroed)),
                None,
                "a zero half row: reverted"
            );
        }
        let report = contract::measure(&inst, &recorded);
        print!("{}", report.table("small circuit, sumcheck π2"));
    });
}

#[test]
fn contract_d16v() {
    contract_checks(synth::small_d16v(11), Fold::Values);
}

/// The block fold's contract = its Rust verifier word for word; a zero half row (`W_p = 0`, the `σ(ρ)` solve's
/// denominator) rejected by both.
#[test]
fn contract_block() {
    contract_checks(synth::small_block(11), Fold::Block);
}
