// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π2's PIOP (`src/pi2`, `docs/recursion.md`), end to end on synthetic circuits built with the interface, in rows of 16 (D16v's
//! row types; the PIOP is generic in the rows' width, `tests/d8t_attacks.rs` runs it in rows of 8):
//!
//! - `small_*`: the honest proof's three claims hold and their openings verify (`pcs_claim::verify_claim`, what the
//!   block proves); a witness that breaks one copy, one formula, one hole or one public element leaves a false claim;
//!   a flipped byte of the stream gives claims the openings do not prove;
//! - `the_copy_sum_from_the_layout`: no claim reads the copy argument's sum (`docs/recursion.md`): a dishonest
//!   port leaves the identity's claim false whatever the prover does with `x h`'s coefficient `N`; the negative
//!   control: the same cheat meets the relation of a layout reading `G` through `Z_V`; `G` or limb code 3 filled in an
//!   honest `Q`: a false claim; `σ(t)` or `κ(t)` sent off: the setup's claim false;
//! - `the_interface_example`: the circuit compiler's own example (`circuit::spec::example`), padded, through the
//!   adapter;
//! - `contract_*`: the verifier compiled to EVM is the Rust verifier word for word; it accepts the honest proof's
//!   proof frame, whose statement is that of the claims the openings prove, and rejects a flipped byte;
//!
//! `cargo test --release -p leanvm_rec --test pi2 -- --nocapture`.

mod support;

use support::deep;

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

use leanvm_rec::circuit::spec::{self, CallWord};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::circuit::{Circuit, NONE};
use leanvm_rec::pi2::contract::{self, Instance, calldata, record_verifier, sample_stream};
use leanvm_rec::pi2::prover::{
    self, Cheat, Proved, PublicValue, Setup, claims_hold, open, prove, prove_cheating, prove_with, public_scalars,
    verify_openings,
};
use leanvm_rec::pi2::synth::{self, Built, Design};
use leanvm_rec::pi2::verifier::{Fold, Spec};
use leanvm_statement::evm::machine::element_word;
use leanvm_statement::field::E;
use primitives::field::{F64, F192};

const PI1_IV: [u8; 32] = [0x11; 32];

struct Fixture {
    circuit: Circuit,
    witness: Vec<F64>,
    public_input: [u8; 32],
    values: Vec<PublicValue>,
    spec: Spec,
    setup: Setup,
    iv: [u8; 32],
}

fn fixture(circuit: Circuit, witness: Vec<F64>, public_input: [u8; 32], values: Vec<PublicValue>) -> Fixture {
    fixture_with(circuit, witness, public_input, values, Fold::Values)
}

fn fixture_with(
    circuit: Circuit,
    witness: Vec<F64>,
    public_input: [u8; 32],
    values: Vec<PublicValue>,
    fold: Fold,
) -> Fixture {
    let public = public_scalars(&public_input, &values);
    circuit
        .check(&witness, &public, F192::new(0x1234, 0x5678, 0x9abc))
        .expect("the witness satisfies the circuit");
    let spec = Spec::of(&circuit).with_fold(&circuit, fold);
    let setup = Setup::new(&circuit);
    let iv = prover::iv(&PI1_IV, &circuit.digest(), &setup.root(), setup.ood(), circuit.log_n);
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

fn built(design: &Design) -> Fixture {
    built_with(design, Fold::Values)
}

fn built_with(design: &Design, fold: Fold) -> Fixture {
    let Built {
        circuit,
        witness,
        public_input,
        values,
        ..
    } = synth::build(design, 0x5eed);
    fixture_with(circuit, witness, public_input, values, fold)
}

/// Positions whose value nothing constrains: spare self-loops no formula reads. (A hole's value is constrained: no push
/// reaches it, so the linear copy argument forces it to zero.)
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

/// Every claim true but `Q`'s (the third).
fn only_q_false(spec: &Spec) -> Vec<bool> {
    let mut holds = vec![true; spec.claims()];
    holds[2] = false;
    holds
}

fn honest_and_mutated(f: &Fixture, mutations: usize) {
    let proved = prove(
        &f.circuit,
        &f.spec,
        &f.setup,
        &f.iv,
        &contract::claim_of(&f.public_input),
        &f.values,
        &f.witness,
    );
    assert_eq!(
        claims_hold(&proved, &f.setup),
        vec![true; f.spec.claims()],
        "the honest proof's claims hold"
    );
    let stream = proved.stream.clone();
    println!(
        "2^{} positions, rows of {}: {} pairs, {} groups, {} public terms; stream {} B; prover {:?}",
        f.circuit.log_n,
        f.circuit.width(),
        f.circuit.pairs.len(),
        f.spec.groups.len(),
        f.circuit.public.len(),
        stream.len(),
        proved.timings
    );
    let (reduced, roots, openings) = open(proved, &f.setup);
    assert_eq!(
        verify_openings(
            f.circuit.log_n,
            &reduced,
            &roots,
            &f.setup.root(),
            f.setup.ood(),
            &openings
        ),
        Ok(())
    );

    // A flipped byte of the stream: the claims are not the ones the openings prove (with the sumcheck fold, the
    // `σ(t)` the verifier solves for is not the setup's).
    for at in [0, stream.len() / 2, stream.len() - 1] {
        let mut bad = stream.clone();
        bad[at] ^= 0x20;
        let other = match leanvm_rec::pi2::verifier::verify(
            &f.spec,
            &f.iv,
            &contract::claim_of(&f.public_input),
            &bad,
            leanvm_statement::transcript::Checks::Enforce,
        ) {
            Ok((other, _)) => other,
            Err(e) => panic!("byte {at} flipped: {e:?}"),
        };
        assert!(
            verify_openings(
                f.circuit.log_n,
                &other,
                &roots,
                &f.setup.root(),
                f.setup.ood(),
                &openings
            )
            .is_err(),
            "byte {at} flipped"
        );
    }

    // Witnesses that break one push: some claim is false.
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
        let proved = prove_with(
            &f.circuit,
            &f.spec,
            &f.setup,
            &f.iv,
            &contract::claim_of(&f.public_input),
            &f.values,
            &bad,
            false,
        );
        let holds = claims_hold(&proved, &f.setup);
        assert!(holds.contains(&false), "position {i} changed: {holds:?}");
    }
    // A public element changed.
    let mut values = f.values.clone();
    let k = values
        .iter()
        .position(|v| matches!(v, PublicValue::Scalar(_)))
        .expect("an element");
    if let PublicValue::Scalar(x) = &mut values[k] {
        *x += F192::new(0, 1, 0);
    }
    let proved = prove_with(
        &f.circuit,
        &f.spec,
        &f.setup,
        &f.iv,
        &contract::claim_of(&f.public_input),
        &values,
        &f.witness,
        false,
    );
    // The copy argument's sum is not the public side's (`docs/recursion.md`), so `x h'` does not fit `H`'s slot,
    // and the claim on `Q` is the false one.
    assert_eq!(
        claims_hold(&proved, &f.setup),
        only_q_false(&f.spec),
        "a public element changed"
    );
    let mut public_input = f.public_input;
    public_input[3] ^= 4;
    let proved = prove_with(
        &f.circuit,
        &f.spec,
        &f.setup,
        &f.iv,
        &contract::claim_of(&public_input),
        &f.values,
        &f.witness,
        false,
    );
    assert_eq!(
        claims_hold(&proved, &f.setup),
        only_q_false(&f.spec),
        "the public input changed"
    );
}

#[test]
fn small_d16v() {
    honest_and_mutated(&built(&synth::small_d16v(11)), 24);
}

/// The sumcheck fold (`docs/recursion.md`) on the small circuit: the honest proof's four claims hold and the
/// openings prove them; a flipped stream byte, a broken push, a public element or the public input changed: a false
/// claim.
#[test]
fn small_d16v_sumcheck() {
    let f = built_with(&synth::small_d16v(11), Fold::Sumcheck);
    assert_eq!(
        f.spec.values(),
        4 * 4 + 3,
        "4r + 1 coefficients, two scaled evaluations (σ(t) solved for)"
    );
    honest_and_mutated(&f, 24);
}

/// The sumcheck fold against a prover that sends a false `Θ` (what a broken witness needs for `Q`'s claim): the later
/// rounds honest, so their sums carry the error, and `ĝ(r_1) / eq(0, r_1)` solved so that the last round checks. The
/// verifier accepts the stream, but `W`'s first claim (its value `ĝ(r_1)` no longer `W`'s) and `Q`'s are false. On a
/// broken witness, likewise. A stream with a round's coefficient or an evaluation changed: the `σ(t)` the verifier solves
/// for is not the setup's, so the setup's claim is false.
#[test]
fn sumcheck_fold_rejects_a_false_theta() {
    let f = built_with(&synth::small_d16v(11), Fold::Sumcheck);
    let prove_as = |w: &[F64], cheat: Cheat| {
        prove_cheating(
            &f.circuit,
            &f.spec,
            &f.setup,
            &f.iv,
            &contract::claim_of(&f.public_input),
            &f.values,
            w,
            false,
            cheat,
        )
    };
    for e in [F192::new(1, 0, 0), F192::new(0, 7, 3)] {
        let proved = prove_as(&f.witness, Cheat::ShiftTheta(e));
        assert_eq!(claims_hold(&proved, &f.setup), [false, true, false, true], "Θ + {e:?}");
    }
    let free = unconstrained(&f.circuit);
    let i = (0..f.circuit.n())
        .rev()
        .find(|&i| !free[i])
        .expect("a constrained position");
    let mut bad = f.witness.clone();
    bad[i] += F64(3);
    let honest = prove_as(&bad, Cheat::None);
    assert_eq!(
        claims_hold(&honest, &f.setup),
        only_q_false(&f.spec),
        "a broken witness"
    );
    let shifted = prove_as(&bad, Cheat::ShiftTheta(F192::new(0, 0, 5)));
    assert_eq!(
        claims_hold(&shifted, &f.setup),
        [false, true, false, true],
        "a broken witness, Θ off"
    );
    // A round's coefficient or an evaluation changed (round 0's `c_0`, `c_1`, then later ones, `g_1`, `g_2`): the
    // `σ(t)` the verifier solves for is not the setup's, so the setup's claim (at the same point) is false.
    let stream = &prove_as(&f.witness, Cheat::None).stream;
    let verify = |s: &[u8]| {
        leanvm_rec::pi2::verifier::verify(
            &f.spec,
            &f.iv,
            &contract::claim_of(&f.public_input),
            s,
            leanvm_statement::transcript::Checks::Enforce,
        )
        .expect("a stream of the right length")
        .0
    };
    let honest_setup = verify(stream).setup;
    let values_at = stream.len() - 24 * f.spec.values();
    for k in [0usize, 1, 3, 8, 4 * 4, 4 * 4 + 1, 4 * 4 + 2] {
        let mut bad_stream = stream.clone();
        bad_stream[values_at + 24 * k + 23] ^= 1;
        let setup = verify(&bad_stream).setup;
        assert_eq!(setup.0, honest_setup.0, "value {k}: the setup's point is fixed before the sumcheck");
        assert_ne!(setup.1, honest_setup.1, "value {k} after t changed: σ(t) not the setup's");
    }
}

/// The block fold (`notes/x6h-wild.md`) on the small circuit: the honest proof's three claims hold and the openings
/// prove them; a flipped stream byte, a broken push, a public element or the public input changed: a false claim.
#[test]
fn small_d16v_block() {
    let f = built_with(&synth::small_block(11), Fold::Block);
    assert_eq!(f.spec.values(), 8 + 4, "P's four coefficients and the half row's eight values");
    assert_eq!(f.spec.claims(), 3, "W once");
    honest_and_mutated(&f, 24);
}

/// The block fold against a prover that sends a false `Θ` (`P`'s `c_1` off, the half row's values honest): the
/// verifier accepts the stream, `W`'s claim holds, but the `σ(t)` it solves for is not the setup's and `Q`'s claim is
/// false. A broken witness proved honestly: `Q`'s claim false. A stream with a coefficient changed: the setup's claim
/// false; with a value of the half row changed: `W`'s claim false.
#[test]
fn block_fold_rejects_a_false_theta() {
    let f = built_with(&synth::small_block(11), Fold::Block);
    let prove_as = |w: &[F64], cheat: Cheat| {
        prove_cheating(
            &f.circuit,
            &f.spec,
            &f.setup,
            &f.iv,
            &contract::claim_of(&f.public_input),
            &f.values,
            w,
            false,
            cheat,
        )
    };
    for e in [F192::new(1, 0, 0), F192::new(0, 7, 3)] {
        let proved = prove_as(&f.witness, Cheat::ShiftTheta(e));
        assert_eq!(claims_hold(&proved, &f.setup), [true, false, false], "Θ + {e:?}");
    }
    let free = unconstrained(&f.circuit);
    let i = (0..f.circuit.n())
        .rev()
        .find(|&i| !free[i])
        .expect("a constrained position");
    let mut bad = f.witness.clone();
    bad[i] += F64(3);
    let honest = prove_as(&bad, Cheat::None);
    assert_eq!(
        claims_hold(&honest, &f.setup),
        only_q_false(&f.spec),
        "a broken witness"
    );
    let honest_proved = prove_as(&f.witness, Cheat::None);
    let stream = &honest_proved.stream;
    let verify = |s: &[u8]| {
        leanvm_rec::pi2::verifier::verify(
            &f.spec,
            &f.iv,
            &contract::claim_of(&f.public_input),
            s,
            leanvm_statement::transcript::Checks::Enforce,
        )
        .expect("a stream of the right length")
        .0
    };
    let honest_reduced = verify(stream);
    let values_at = stream.len() - 24 * f.spec.values();
    for k in 0..f.spec.values() {
        let mut bad_stream = stream.clone();
        bad_stream[values_at + 24 * k + 23] ^= 1;
        let reduced = verify(&bad_stream);
        assert_eq!(reduced.setup.0, honest_reduced.setup.0, "value {k}: the setup's point is fixed before the fold");
        if k < 4 {
            assert_ne!(reduced.setup.1, honest_reduced.setup.1, "coefficient {k} changed: σ(t) not the setup's");
        } else {
            let (point, value) = leanvm_rec::pi2::verifier::claim(&reduced.witness);
            assert_ne!(
                pcs_claim::evaluate_lanes(honest_proved.witness.words(), &point),
                value,
                "value {k} of the half row changed: W's claim false"
            );
        }
    }
}

/// The block fold's identity (from its independent review): `P(0) + P(1) = Θ` on random fold values (no witness), the row's cells by the cube formula
/// (`cell c = Σ_κ a_κ eq(κ, y(c))`, `y_l(c) = w_l + ω_{c >> l}`), not by the verifier's tree.
#[test]
fn block_identity_on_random_values() {
    use leanvm_rec::pi2::verifier::{
        at_t, block_atoms, block_cells, pushes_bilinear, pushes_weighted, theta_coefficients,
    };
    use quotient::domain::point;
    let f = built_with(&synth::small_block(11), Fold::Block);
    let spec = &f.spec;
    let r = spec.log_row;
    let n = 1usize << r;
    let half = n / 2;
    let public: Vec<E> = public_scalars(&f.public_input, &f.values)
        .into_iter()
        .map(E::from)
        .collect();
    let mut seed = 0x1234_5678_9abc_def1u64;
    let mut rnd = move || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed ^ (seed >> 29)
    };
    let mut re = move || E::new(rnd(), rnd(), rnd());
    let one = E::new(1, 0, 0);
    let mut consts = 0;
    for round in 0..8 {
        let (alpha, gamma, t, sigma) = (re(), re(), re(), re());
        let a: Vec<E> = (0..n).map(|_| re()).collect();
        let at = at_t(spec, &public, alpha, gamma, t);
        let cells: Vec<E> = (0..n)
            .map(|c| {
                let y: Vec<E> = (0..r).map(|l| at.w[l] + E::new(point(c >> l).0, 0, 0)).collect();
                (0..n).fold(E::default(), |acc, k| {
                    acc + a[k] * (0..r).fold(one, |e, l| e * if k >> l & 1 == 1 { y[l] } else { one + y[l] })
                })
            })
            .collect();
        let (num, den) = pushes_bilinear(spec, &at, &cells, &cells);
        let (x, y) = theta_coefficients(&at, alpha, t, sigma, den);
        let theta = x * cells[0] + y * num;
        let p_at = |mu: E| {
            let b: Vec<E> = (0..half)
                .map(|k| a[k] + (at.w[r - 1] + mu) * (a[k] + a[k + half]))
                .collect();
            let u = block_cells(&at.w, &b);
            let (p, konst) = block_atoms(&u, mu);
            let (num, den2) = pushes_weighted(spec, &at, &p, &u, Some(konst));
            assert!(den2 == den, "B reads no cell");
            x * p[0] + y * num
        };
        let (p0, p1) = (p_at(E::default()), p_at(one));
        assert!(p0 + p1 == theta, "round {round}: P(0) + P(1) = Θ");
        // P is a cubic: through 0, 1, g, g + 1, then a fifth point.
        let g = E::new(2, 0, 0);
        let xs = [E::default(), one, g, g + one];
        let ys = xs.map(&p_at);
        let z = re();
        let mut want = E::default();
        for i in 0..4 {
            let mut term = ys[i];
            for j in 0..4 {
                if j != i {
                    term = term * (z + xs[j]) * leanvm_rec::pi2::verifier::inverse(xs[i] + xs[j]);
                }
            }
            want = want + term;
        }
        assert!(want == p_at(z), "round {round}: P is a cubic");
        // The zero cells: Θ's constant part (the constants' share) is not zero somewhere, so the weights matter.
        let zero = vec![E::default(); n];
        let (num0, _) = pushes_bilinear(spec, &at, &zero, &zero);
        if num0 != E::default() {
            consts += 1;
        }
    }
    println!("rounds with a nonzero constant share of A: {consts} of 8");
    // What the spec holds: products in formulas with constants, γ coefficients, κ.
    let with_const = spec
        .groups
        .iter()
        .filter(|g| g.formula.products.iter().any(|(_, a, b)| a.constant.is_some() || b.constant.is_some()))
        .count();
    let products = spec.groups.iter().filter(|g| !g.formula.products.is_empty()).count();
    let lin_const = spec.groups.iter().filter(|g| g.formula.lin.constant.is_some()).count();
    println!(
        "groups {}, with products {products}, with a constant in a product's factor {with_const}, with a constant term {lin_const}, kappa {}, sums {}",
        spec.groups.len(),
        spec.kappa.len(),
        spec.sums.is_some()
    );
}

/// The block fold refuses a circuit with a product across the halves.
#[test]
#[should_panic(expected = "the block fold")]
fn block_fold_refuses_products_across_the_halves() {
    let _ = built_with(&synth::small_d16v(11), Fold::Block);
}

/// The block fold's identity (from its independent review) on a spec whose products are given constants in their factors, several cells a factor
/// (of one half), γ coefficients and a coefficient: `formula_weighted`'s branches, against `formula`.
#[test]
fn block_identity_on_formulas_with_constants() {
    use leanvm_rec::pi2::circuit::{Coeff, Lin};
    use leanvm_rec::pi2::verifier::{
        at_t, block_atoms, block_cells, formula, formula_bilinear, pushes_bilinear, pushes_weighted,
        theta_coefficients,
    };
    use quotient::domain::point;
    let f = built_with(&synth::small_block(11), Fold::Block);
    let mut spec = f.spec.clone();
    let r = spec.log_row;
    let n = 1usize << r;
    let half = n / 2;
    let g1 = spec.max_gamma.min(1) as _;
    let mut touched = [0usize; 4];
    for (gi, g) in spec.groups.iter_mut().enumerate() {
        for (pi, (c, a, b)) in g.formula.products.iter_mut().enumerate() {
            let first = a.terms.first().or(b.terms.first()).expect("a cell").1 as usize;
            // Another cell of the same half (relative indices: the same top bit).
            let other = |k: usize| (((first ^ (1 + (gi + k) % (half - 1))) & (half - 1)) | (first & half)) as u16;
            let kind = (gi + pi) % 4;
            touched[kind] += 1;
            let k1 = Coeff { value: [5 + gi as u64, 7, 9], gamma: g1 };
            let k2 = Coeff { value: [3, 0, 0], gamma: 0 };
            match kind {
                0 => {
                    *a = Lin { terms: a.terms.clone(), constant: Some(k1) };
                    *b = Lin { terms: b.terms.clone(), constant: Some(k2) };
                }
                1 => {
                    a.constant = Some(k2);
                    a.terms.push((k1, other(0)));
                }
                2 => {
                    b.constant = Some(k1);
                    b.terms.push((k2, other(1)));
                    a.terms.push((Coeff { value: [1, 0, 0], gamma: 0 }, other(2)));
                }
                _ => {
                    a.constant = Some(k1);
                    b.constant = Some(k1);
                    *c = k2;
                }
            }
        }
        if gi % 3 == 0 {
            g.formula.lin.constant = Some(Coeff { value: [11, 0, gi as u64], gamma: g1 });
        }
    }
    println!("mutated products by kind {touched:?}");
    assert!(spec.block_diagonal(), "the mutated spec's products stay in one half");
    let public: Vec<E> = public_scalars(&f.public_input, &f.values)
        .into_iter()
        .map(E::from)
        .collect();
    let mut seed = 0x0bad_5eed_1234_5678u64;
    let mut rnd = move || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed ^ (seed >> 29)
    };
    let mut re = move || E::new(rnd(), rnd(), rnd());
    let one = E::new(1, 0, 0);
    for round in 0..8 {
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
        for g in &spec.groups {
            let cell = |c: usize| cells[c ^ g.role];
            assert!(
                formula(&g.formula, &cell, &at.gammas) == formula_bilinear(&g.formula, &cell, &cell, &at.gammas),
                "formula_bilinear at p = q is the formula"
            );
        }
        let (num, den) = pushes_bilinear(&spec, &at, &cells, &cells);
        let (x, y) = theta_coefficients(&at, alpha, t, sigma, den);
        let theta = x * cells[0] + y * num;
        let p_at = |mu: E| {
            let b: Vec<E> = (0..half)
                .map(|k| a[k] + (at.w[r - 1] + mu) * (a[k] + a[k + half]))
                .collect();
            let u = block_cells(&at.w, &b);
            let (p, konst) = block_atoms(&u, mu);
            let (num, _) = pushes_weighted(&spec, &at, &p, &u, Some(konst));
            x * p[0] + y * num
        };
        assert!(p_at(E::default()) + p_at(one) == theta, "round {round}: P(0) + P(1) = Θ (mutated spec)");
    }
    // Negative control: one product across the halves, and the identity fails (so the test can fail).
    let mut bad = spec.clone();
    let (gi, _) = bad
        .groups
        .iter()
        .enumerate()
        .find(|(_, g)| !g.formula.products.is_empty())
        .expect("a product");
    let cell0 = bad.groups[gi].formula.products[0].1.terms[0].1;
    bad.groups[gi].formula.products[0].2.terms[0].1 = cell0 ^ half as u16;
    assert!(!bad.block_diagonal(), "block_diagonal sees the cross product");
    let (alpha, gamma, t, sigma) = (re(), re(), re(), re());
    let a: Vec<E> = (0..n).map(|_| re()).collect();
    let at = at_t(&bad, &public, alpha, gamma, t);
    let cells: Vec<E> = (0..n)
        .map(|c| {
            let y: Vec<E> = (0..r).map(|l| at.w[l] + E::new(point(c >> l).0, 0, 0)).collect();
            (0..n).fold(E::default(), |acc, k| {
                acc + a[k] * (0..r).fold(one, |e, l| e * if k >> l & 1 == 1 { y[l] } else { one + y[l] })
            })
        })
        .collect();
    let (num, den) = pushes_bilinear(&bad, &at, &cells, &cells);
    let (x, y) = theta_coefficients(&at, alpha, t, sigma, den);
    let theta = x * cells[0] + y * num;
    let p_at = |mu: E| {
        let b: Vec<E> = (0..half)
            .map(|k| a[k] + (at.w[r - 1] + mu) * (a[k] + a[k + half]))
            .collect();
        let u = block_cells(&at.w, &b);
        let (p, konst) = block_atoms(&u, mu);
        let (num, _) = pushes_weighted(&bad, &at, &p, &u, Some(konst));
        x * p[0] + y * num
    };
    assert!(p_at(E::default()) + p_at(one) != theta, "a cross product breaks the identity");
}

/// `Memory::Low` (`Q`'s codeword encoded again, `σ` and `κ` on the extension coset made again, no stack kept) proves
/// what `Memory::Fast` proves, byte for byte, twice in a row (the second `Fast` proof on the stack the first kept); so
/// does `Memory::Low` with its tables in files (`Setup::map_files`; the second proof in the files the first handed
/// back), the witness taken (`prove_owned`).
#[test]
fn low_memory_proves_the_same() {
    let f = built(&synth::small_d16v(11));
    let low = Setup::with_memory(&f.circuit, prover::Memory::Low);
    assert!(
        low.root() == f.setup.root() && low.ood() == f.setup.ood(),
        "the same setup commitment"
    );
    let mut files = Setup::with_memory(&f.circuit, prover::Memory::Low);
    files
        .map_files(&std::env::temp_dir())
        .expect("files in the temporary directory");
    assert!(f.circuit.kappa.iter().any(|&k| k != F64::ZERO), "κ read on D");
    let run = |setup: &Setup| {
        let proved = prove(
            &f.circuit,
            &f.spec,
            setup,
            &f.iv,
            &contract::claim_of(&f.public_input),
            &f.values,
            &f.witness,
        );
        let stream = proved.stream.clone();
        let (_, roots, openings) = open(proved, setup);
        (stream, roots, format!("{:?}", openings.proofs))
    };
    let fast = run(&f.setup);
    for _ in 0..2 {
        assert!(run(&low) == fast, "Memory::Low's proof is Memory::Fast's");
        assert!(run(&f.setup) == fast, "Memory::Fast's proof on its kept stack");
        let proved = prover::prove_owned(
            &f.circuit,
            &f.spec,
            &files,
            &f.iv,
            &contract::claim_of(&f.public_input),
            &f.values,
            f.witness.clone(),
        );
        let stream = proved.stream.clone();
        let (_, roots, openings) = open(proved, &files);
        assert!(
            (stream, roots, format!("{:?}", openings.proofs)) == fast,
            "Memory::Low's proof with its tables in files is Memory::Fast's"
        );
    }
}

/// The circuit compiler's example (`N = 32`), on `2^log_n` positions: the rows past it in no block (forwards, self-loops
/// of 0), the ports' tags moved past the new `N`.
fn padded_example(log_n: u8) -> (spec::Circuit, spec::Witness, spec::PublicInputs) {
    let (mut c, mut w, public) = spec::example();
    let (old, n) = (c.n(), 1usize << log_n);
    c.sigma = c
        .sigma
        .iter()
        .map(|&s| {
            if (s as usize) < old {
                s
            } else {
                s - old as u32 + n as u32
            }
        })
        .chain(old as u32..n as u32)
        .collect();
    c.log_n = log_n;
    w.resize(n, leanvm_statement::field::K(0));
    (c, w, public)
}

#[test]
fn the_interface_example() {
    let (c, w, public) = padded_example(11);
    assert_eq!(c.check(&w, &public), Ok(()));
    let circuit = adapt::adapt(&c);
    let (public_input, values) = adapt::public_values(&public);
    let f = fixture(circuit, adapt::witness(&w), public_input, values);
    let proved = prove(
        &f.circuit,
        &f.spec,
        &f.setup,
        &f.iv,
        &contract::claim_of(&f.public_input),
        &f.values,
        &f.witness,
    );
    assert_eq!(claims_hold(&proved, &f.setup), [true; 3]);
    let (reduced, roots, openings) = open(proved, &f.setup);
    assert_eq!(
        verify_openings(
            f.circuit.log_n,
            &reduced,
            &roots,
            &f.setup.root(),
            f.setup.ood(),
            &openings
        ),
        Ok(())
    );
    // The value the port binds, changed: the copy sum is not the public side's, and the claim on `Q` is false.
    let mut other = public.clone();
    other.elements[0] = leanvm_statement::field::E::new(1, 0, 0);
    let (_, values) = adapt::public_values(&other);
    let proved = prove_with(
        &f.circuit,
        &f.spec,
        &f.setup,
        &f.iv,
        &contract::claim_of(&f.public_input),
        &values,
        &f.witness,
        false,
    );
    assert_eq!(claims_hold(&proved, &f.setup), [true, true, false]);
}

/// `Q`'s identity at `t`, read off the stack slot by slot: the relation the claim checks, and the one a layout reading
/// `G` through `Z_V` alone would (the negative control). With `F_s` the slot `s` at `t`'s position coordinates (`(t /
/// Z_V) f_s(t)`), `E_jk = Σ_{l<3} Y^l F_(j + 2k + 4l)`, `K_jk = F_(j + 2k + 12)` and the identity's ratios `a = z_0 / (1
/// + z_0) = t Z_V / c_h`, `b = a Z_V`: the claim holds iff `E_00 + a E_10 + b E_01 + a b E_11 = target`, `target` its
/// value over `(1 + z_0)(1 + z_1) scale` less the limb code 3's share `Y³ (K_00 + a K_10 + b K_01 + a b K_11)`. The
/// other layout (`H`, `G` at one kind, `q`'s digits at the other: `G` weighs `Z_V` against `H`) checks `E_00 + Z_V E_11
/// + a E_10 + b E_01 = target`. Returns whether each holds: (this layout's, the other's).
fn identity_relations(proved: &Proved) -> (bool, bool) {
    let (point, value) = leanvm_rec::pi2::verifier::claim(&proved.reduced.quotient);
    let q = proved.quotient.words();
    let m = point.len() - 4;
    // `u_0 = t / (1 + t)`.
    let t = point[0] * (F192::ONE + point[0]).inv();
    let z = (0..m).fold(t, |x, _| x * x + x);
    let ratio = |c: F192| c * (F192::ONE + c).inv();
    let (a, b) = (ratio(point[m]), ratio(point[m + 1]));
    assert_eq!(b, a * z, "the identity's digit ratio");
    let at = |slot: usize| {
        let bits: Vec<F192> = (0..4).map(|k| F192::from(F64(((slot >> k) & 1) as u64))).collect();
        pcs_claim::evaluate_lanes(q, &[&point[..m], &bits[..]].concat())
    };
    let f: Vec<F192> = (0..16).map(at).collect();
    let y = F192::Y;
    let y3 = y * y * y;
    let e = |j: usize, k: usize| f[j + 2 * k] + y * f[j + 2 * k + 4] + y * y * f[j + 2 * k + 8];
    let kp = |j: usize, k: usize| f[j + 2 * k + 12];
    let (_, scale) = leanvm_rec::pi2::verifier::extension();
    let weights = (F192::ONE + point[m]) * (F192::ONE + point[m + 1]) * scale;
    let target = value * weights.inv() + y3 * (kp(0, 0) + a * kp(1, 0) + b * kp(0, 1) + a * b * kp(1, 1));
    let this = e(0, 0) + a * e(1, 0) + b * e(0, 1) + a * b * e(1, 1);
    let other = e(0, 0) + z * e(1, 1) + a * e(1, 0) + b * e(0, 1);
    (this == target, other == target)
}

/// No claim reads the copy argument's sum (`docs/recursion.md`): `H = x h'` in one slot of `N` words, the
/// claim reading `G` through `t² Z_V³ / c_h` (as the polynomial `x² Z_V³` after its product by `c_h`), force `H(0) =
/// 0`, so `h' = H / x` has degree below `N - 1` and sums to zero on `V_m`: `Σ_V h = c(α)`.
///
/// - A dishonest port (a public element changed): the sum is not `c(α)`, and whatever the prover does with `δ`, `x h +
///   c(α) Z_V`'s coefficient `N` (drops it, which moves `h'(0)`; keeps it in `q`; drops it and puts it in `G` or in a
///   limb-code-3 alias), the claim on `Q` is false and the other two hold.
/// - The negative control: `Cheat::AbsorbInG` meets the identity's relation of a layout that reads `G` through `Z_V`
///   (`H` and `G` at one kind, `q`'s two digits at the other): there `D Z_V G` cancels `δ D Z_V` as polynomials. Here it
///   does not. On a witness (`δ = 0`) the cheats are the honest proof: every claim holds.
/// - A broken internal copy, with the sum absorbed: a false claim each.
/// - An honest `Q` with `G` or a limb-code-3 slot filled, or `H(0)` moved: the claim on `Q` is false. `σ(t)` or `κ(t)`
///   sent off: the setup's claim (`κ(t) + ρ σ(t)`, `ρ` drawn after both) is false.
#[test]
fn the_copy_sum_from_the_layout() {
    // `2^12` positions: `Q` is then a whole stack of `2^16` words (leanPCS's smallest), as `identity_relations` reads it.
    let f = built(&synth::small_d16v(12));
    let prove_as = |values: &[PublicValue], w: &[F64], cheat: Cheat| {
        prove_cheating(
            &f.circuit,
            &f.spec,
            &f.setup,
            &f.iv,
            &contract::claim_of(&f.public_input),
            values,
            w,
            false,
            cheat,
        )
    };
    // On a witness: the cheats that act on the sum are the honest proof.
    for cheat in [
        Cheat::None,
        Cheat::AbsorbInG,
        Cheat::OverflowInQ,
        Cheat::AbsorbInK(12),
        Cheat::AbsorbInK(15),
    ] {
        let proved = prove_as(&f.values, &f.witness, cheat);
        assert_eq!(claims_hold(&proved, &f.setup), [true; 3], "{cheat:?} on a witness");
        assert_eq!(identity_relations(&proved), (true, true), "{cheat:?} on a witness");
    }
    // A dishonest port.
    let mut values = f.values.clone();
    let k = values
        .iter()
        .position(|v| matches!(v, PublicValue::Scalar(_)))
        .expect("an element");
    if let PublicValue::Scalar(x) = &mut values[k] {
        *x += F192::new(7, 0, 1);
    }
    for cheat in [Cheat::None, Cheat::AbsorbInG, Cheat::OverflowInQ] {
        let proved = prove_as(&values, &f.witness, cheat);
        assert_eq!(
            claims_hold(&proved, &f.setup),
            [true, true, false],
            "{cheat:?}: a dishonest port"
        );
        let (this, other) = identity_relations(&proved);
        assert!(!this, "{cheat:?}: the identity's relation");
        assert_eq!(
            other,
            cheat == Cheat::AbsorbInG,
            "{cheat:?}: the other layout's relation (the negative control)"
        );
    }
    // The sum absorbed in the limb-code-3 aliases (of `H`: 12; of `G`: 15).
    for cheat in [Cheat::AbsorbInK(12), Cheat::AbsorbInK(13), Cheat::AbsorbInK(15)] {
        let proved = prove_as(&values, &f.witness, cheat);
        assert_eq!(
            claims_hold(&proved, &f.setup),
            [true, true, false],
            "{cheat:?}: a dishonest port"
        );
    }
    // A broken internal copy (a witness position changed), with the sum absorbed: a false claim each.
    let free = unconstrained(&f.circuit);
    let i = (0..f.circuit.n())
        .find(|&i| !free[i] && i > 100)
        .expect("a constrained position");
    let mut bad = f.witness.clone();
    bad[i] += F64(3);
    for cheat in [Cheat::None, Cheat::AbsorbInG, Cheat::AbsorbInK(12), Cheat::OverflowInQ] {
        let proved = prove_as(&f.values, &bad, cheat);
        assert!(
            claims_hold(&proved, &f.setup).contains(&false),
            "{cheat:?}: position {i} changed"
        );
    }
    // A hole's value moved off zero: a false claim (nothing pushes to it).
    let pulls = f.circuit.pulls();
    let hole = (0..f.circuit.n()).find(|&i| !pulls[i]).expect("a hole");
    let mut bad = f.witness.clone();
    bad[hole] += F64(1);
    let proved = prove_as(&f.values, &bad, Cheat::None);
    assert_eq!(
        claims_hold(&proved, &f.setup),
        [true, true, false],
        "the hole {hole} moved off zero"
    );
    // Slots an honest `Q` leaves zero, filled; `H(0)` moved.
    let proved = prove_as(&f.values, &f.witness, Cheat::FillG(F192::new(1, 2, 3)));
    assert_eq!(claims_hold(&proved, &f.setup), [true, true, false], "G filled");
    for slot in [12, 13, 14, 15] {
        let proved = prove_as(&f.values, &f.witness, Cheat::FillK(slot, F64(5)));
        assert_eq!(
            claims_hold(&proved, &f.setup),
            [true, true, false],
            "limb-code-3 slot {slot} filled"
        );
    }
    let proved = prove_as(&f.values, &f.witness, Cheat::ConstH(F192::new(3, 0, 1)));
    assert_eq!(
        claims_hold(&proved, &f.setup),
        [true, true, false],
        "H's constant moved"
    );
    assert!(!identity_relations(&proved).0, "H's constant moved");
    let proved = prove_as(&values, &f.witness, Cheat::ConstH(F192::new(3, 0, 1)));
    assert!(
        claims_hold(&proved, &f.setup).contains(&false),
        "H's constant moved: a dishonest port"
    );
    // `σ(t)` off: the setup's claim, `σ(t)`, is false (and the claim on `Q`, whose point and value the verifier computes
    // from it). `κ(t)` is the verifier's own (π2v8, `docs/recursion.md`): nothing to send off.
    for cheat in [
        Cheat::ShiftSigma(F192::new(0, 0, 9)),
        Cheat::ShiftSigma(F192::new(1, 0, 0)),
    ] {
        let proved = prove_as(&f.values, &f.witness, cheat);
        assert_eq!(claims_hold(&proved, &f.setup), [true, false, false], "{cheat:?}");
    }
}

/// π1's claims for a small circuit: five claims of the real ones' kinds (each its root, out-of-domain answer, point
/// and value: the two roots, constants, elements).
fn small_pi1() -> Vec<Vec<CallWord>> {
    let c = |b: u8| CallWord::Const([b; 32]);
    // A root's tail word: its last 8 bytes on top.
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
        let f = built_with(&design, fold);
        let pi1 = small_pi1();
        let inst = Instance::new(&f.circuit, &f.spec, f.setup.root(), f.setup.ood(), &PI1_IV, &pi1);
        assert_eq!(inst.iv, f.iv, "the instance's IV is the prover's");
        let recorded = record_verifier(&f.spec);
        let proved = prove(
            &f.circuit,
            &f.spec,
            &f.setup,
            &f.iv,
            &contract::claim_of(&f.public_input),
            &f.values,
            &f.witness,
        );
        let stream = proved.stream.clone();
        assert_eq!(stream.len(), recorded.stream_len);
        // Word for word, on the honest stream and on a random one.
        let words = contract::parity(&inst, &recorded, &contract::claim_of(&f.public_input), &stream);
        contract::parity(
            &inst,
            &recorded,
            &contract::claim_of(&[0x5a; 32]),
            &sample_stream(stream.len(), 7),
        );
        println!("parity: {words} words");

        // The honest proof: the contract checks π1's claims and those the openings prove, declared.
        let (reduced, roots, openings) = open(proved, &f.setup);
        assert_eq!(
            verify_openings(
                f.circuit.log_n,
                &reduced,
                &roots,
                &f.setup.root(),
                f.setup.ood(),
                &openings
            ),
            Ok(())
        );
        let block = contract::expected_claims(&inst, &recorded, &reduced, &stream);
        let data = calldata(&contract::claim_of(&f.public_input), &stream);
        assert!(
            contract::accepts(&inst, &recorded, &data, &block),
            "the contract returns the honest proof's statement"
        );
        assert_eq!(
            contract::run(&inst, &recorded, &data),
            Some(leanvm_rec::pi2::verifier::statement(&f.spec, &stream, &block)),
            "the contract's statement is the Rust verifier's"
        );
        // π2's claims are those `pcs_claim::verify_claim` accepted.
        let pi2 = prover::claims(f.circuit.log_n, &reduced, &roots, &f.setup.root(), f.setup.ood());
        assert_eq!(block[pi1.len()..], pi2[..]);
        assert_eq!(pi2[0].value, F192::from(reduced.witness.1));
        // Every byte of the resolved claim (its lengths, the key, the message) and some of the transcript.
        let mut ats: Vec<usize> = (0..contract::STREAM_AT).collect();
        ats.extend([contract::STREAM_AT, data.len() / 2, data.len() - 2, data.len() - 1]);
        for at in ats {
            let mut bad = data.clone();
            bad[at] ^= 1;
            assert!(
                !contract::accepts(&inst, &recorded, &bad, &block),
                "calldata byte {at} flipped"
            );
        }
        // Calldata cut or extended by a byte: reverted.
        assert_eq!(
            contract::run(&inst, &recorded, &data[..data.len() - 1]),
            None,
            "calldata cut"
        );
        assert_eq!(
            contract::run(&inst, &recorded, &[&data[..], &[0]].concat()),
            None,
            "calldata extended"
        );
        // The sumcheck fold: `g_1 = 0` makes `p_0`, so the denominator `σ(t)` is solved with, zero: the verifier and the
        // contract reject (`RecDegenerate`), the one reject path a flipped byte does not reach.
        if fold == Fold::Sumcheck {
            let mut zeroed = stream.clone();
            let g1_at = stream.len() - 2 * 24;
            zeroed[g1_at..g1_at + 24].fill(0);
            assert_eq!(
                leanvm_rec::pi2::verifier::verify(
                    &f.spec,
                    &f.iv,
                    &contract::claim_of(&f.public_input),
                    &zeroed,
                    leanvm_statement::transcript::Checks::Enforce,
                )
                .err(),
                Some(leanvm_statement::VerifierError::RecDegenerate),
                "g_1 = 0"
            );
            assert_eq!(
                contract::run(&inst, &recorded, &calldata(&contract::claim_of(&f.public_input), &zeroed)),
                None,
                "g_1 = 0: reverted"
            );
        }
    });
}

#[test]
fn contract_d16v() {
    contract_checks(synth::small_d16v(11), Fold::Values);
}

/// The block fold's contract = its Rust verifier (word for word), its statement the honest claims'.
#[test]
fn contract_d16v_block() {
    contract_checks(synth::small_block(11), Fold::Block);
}

/// The sumcheck fold's contract = its Rust verifier (word for word), its statement the honest claims'.
#[test]
fn contract_d16v_sumcheck() {
    contract_checks(synth::small_d16v(11), Fold::Sumcheck);
}
