// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! v5z's tests: completeness, the claims against the committed tables, the layouts (the masks invisible to the
//! claims, present in the openings' rows), the cheating prover's absorbed errors, the index's correction
//! polynomials, the coins of the openings of `W` and `T` for `pcs_claim::mask`'s real-coins tests (adopted from the
//! adversarial review of the switch to leanPCS), and (ignored by default) the real membership circuit.

use primitives::field::{F64, F192};
use rand::{Rng as _, RngCore as _, SeedableRng as _, rngs::StdRng};

use super::circuit::{HalfCircuit, gamma1, pins, pole_condition_holds};
use super::index::Index;
use super::layout::{self, MASK_GROUPS, kernel_index, mask_run};
use super::prover::{Proved, Randomness, prove_with_randomness, prove_with_seed};
use super::verifier::{Openings, open, stream, verify, verify_openings};
use crate::circuit::{Builder, Circuit, Gates, PUBLIC_ROWS, Src, anchor_cell, pinned_cell, public_words};
use crate::domain::{chain, point};
use crate::half::cell_at;
use crate::opening::{self, Commitment};
use crate::statement::Statement;
use crate::transcript::Proof;

/// A small circuit with the membership statement's shape: the message is the node `h40("membership-node", x ‖ x)` of
/// the input `x` (40 bytes).
fn toy() -> Circuit {
    let mut b = Builder::new();
    let x: Vec<Src> = (0..320).map(|_| b.input()).collect();
    let digest = b.h40(crate::statement::NODE_TAG, &[&x[..], &x[..]].concat());
    b.finish(17, &public_words(&digest))
}

fn toy_statement(x: &[u8; 40]) -> Statement {
    Statement {
        msg: crate::statement::pair(x, x),
        piop: [0; 32],
    }
}

fn toy_cells(circuit: &Circuit, x: &[u8; 40]) -> Vec<F64> {
    circuit.cells(&crate::circuit::input_bits(x))
}

/// The tests' cheating prover: the honest prover with a bad witness's errors absorbed into `h` after `α`
/// ([`cheat::absorb`], [`cheat::spill`]).
pub(crate) mod cheat {
    use std::cell::Cell;

    use primitives::field::{F64, F192};

    use super::super::circuit::HalfCircuit;
    use super::super::circuit::{pins, rows_vanishing};
    use super::super::verifier::y3;
    use crate::circuit::{PUBLIC_ROWS, anchor_values};
    use crate::domain::point;
    use crate::statement::Statement;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) enum Cheat {
        Honest,
        /// The errors absorbed into `h` on `T'`, `y h`'s coefficient `n'` dropped.
        Absorb,
        /// The same, the coefficient `n'` put in `P`'s digit 1 (read through `ζ = Z' y`, not `Z'`).
        AbsorbSpill,
        /// The same, then `Σ_{T'} h` made zero at one point, which the identity then misses.
        AbsorbBalance,
    }

    thread_local! {
        static HOW: Cell<Cheat> = const { Cell::new(Cheat::Honest) };
    }

    pub(crate) fn with<R>(how: Cheat, f: impl FnOnce() -> R) -> R {
        HOW.set(how);
        let out = f();
        HOW.set(Cheat::Honest);
        out
    }

    /// `h(y) += Y^3 e(y) / (D_u D_v)(y)` at every error: a row's gate error `G_r` at `y = point(2r)` times
    /// `Z_{R'}(1) = τ_0`, a pin's `ũ(p_k) + v_k` at `p_k` times `(Z'/Z_{P'})(p_k) D_v(p_k) = λ_k D_v(p_k)` (`Z'`'s
    /// linear coefficient is 1), so that `q` is a polynomial whatever the witness.
    pub(crate) fn absorb(
        circuit: &HalfCircuit,
        statement: &Statement,
        u: &[F64],
        v: &[F64],
        alpha: F192,
        mut h: [&mut [F64]; 3],
    ) {
        let how = HOW.get();
        if how == Cheat::Honest {
            return;
        }
        let np = u.len();
        let gamma = super::super::circuit::gamma1(np);
        let tau0 = rows_vanishing(np.trailing_zeros() as usize)[0];
        let (_, lambda) = pins();
        let values = anchor_values(&statement.words());
        let d = |j: usize| {
            let y = point(j);
            let sigma = |cell: usize| crate::half::label(circuit.sigma[cell] as usize, 2 * np);
            let du = (alpha + F192::from(y)) * (alpha + F192::from(sigma(crate::half::cell_at(j, 0))));
            let dv = (alpha + F192::from(y + gamma)) * (alpha + F192::from(sigma(crate::half::cell_at(j ^ 1, 1))));
            (du, dv)
        };
        let mut add = |j: usize, e: F192| {
            for (h, c) in h.iter_mut().zip([e.c0, e.c1, e.c2]) {
                h[j] += F64(c);
            }
        };
        for r in 0..np / 2 {
            let j = 2 * r;
            let g = v[j] + u[j + 1] + v[j + 1] + u[j] * v[j + 1];
            if !g.is_zero() {
                let (du, dv) = d(j);
                add(j, (y3() * F192::from(tau0 * g)) * (du * dv).inv());
            }
        }
        for k in 0..PUBLIC_ROWS {
            let j = 2 * k + 1;
            let e = lambda[k] * (u[j] + values[k]);
            if !e.is_zero() {
                let (du, _) = d(j);
                add(j, (y3() * F192::from(e)) * du.inv());
            }
        }
        if how == Cheat::AbsorbBalance {
            for h in h.iter_mut() {
                let sum = h.iter().fold(F64::ZERO, |acc, &x| acc + x);
                h[np / 2] += sum;
            }
        }
    }

    pub(crate) fn spill(overflow: [F64; 3]) -> [F64; 3] {
        if HOW.get() == Cheat::AbsorbSpill {
            overflow
        } else {
            [F64::ZERO; 3]
        }
    }
}

use cheat::Cheat;

struct Setup {
    circuit: HalfCircuit,
    index: Index,
    commitment: Commitment,
    statement: Statement,
    cells: Vec<F64>,
}

fn setup(rng: &mut StdRng) -> Setup {
    let circuit = HalfCircuit::of(&toy());
    let index = Index::new(&circuit);
    let commitment = index.commitment();
    let x: [u8; 40] = std::array::from_fn(|_| rng.next_u64() as u8);
    let statement = toy_statement(&x);
    let cells = toy_cells(&toy(), &x);
    Setup {
        circuit,
        index,
        commitment,
        statement,
        cells,
    }
}

impl Setup {
    /// An honest proof, its seed drawn from `rng`.
    fn prove(&self, rng: &mut StdRng) -> Proved {
        prove_with_seed(
            &self.circuit,
            &self.index,
            &self.commitment,
            &self.statement,
            &self.cells,
            &seed(rng),
        )
    }

    /// A proof with the randomness given.
    fn prove_with(&self, randomness: &Randomness) -> Proved {
        prove_with_randomness(
            &self.circuit,
            &self.index,
            &self.commitment,
            &self.statement,
            &self.cells,
            randomness,
        )
    }
}

fn seed(rng: &mut StdRng) -> [u8; 32] {
    std::array::from_fn(|_| rng.random::<u8>())
}

fn random_e(rng: &mut StdRng) -> F192 {
    F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64())
}

/// A table's `2^n` words from the committed leading lanes.
fn whole(words: &[F64], n: usize) -> Vec<F64> {
    let mut w = words.to_vec();
    w.resize(1 << n, F64::ZERO);
    w
}

/// Whether each claim holds on its committed table.
fn truth(index: &Index, proved: &Proved) -> [bool; 3] {
    let c = &proved.claims;
    [
        (&proved.tables.witness_words()[..], &c.witness),
        (index.wiring(), &c.wiring),
        (proved.tables.table.words(), &c.copy),
    ]
    .map(|(words, claim)| opening::evaluate(words, &claim.point) == claim.value)
}

/// `T` without its masks: in every group and position, the `a = 0` slots less `μ κ` (`μ` the slot `(1,1)` word) and
/// the `a = 1` slots cleared.
fn unmask(t: &[F64], m: usize) -> Vec<F64> {
    let mut d = t.to_vec();
    let run = 1usize << layout::kernel_bits(m);
    for g in 0..32 {
        for x in 0..run {
            let mu = d[kernel_index(m, 3, 0, g, x)];
            d[kernel_index(m, 0, 0, g, x)] += mu;
            d[kernel_index(m, 2, 0, g, x)] += mu;
            d[kernel_index(m, 3, 0, g, x)] = F64::ZERO;
            for f in 0..4 {
                d[kernel_index(m, f, 1, g, x)] = F64::ZERO;
            }
        }
    }
    d
}

/// The prover's output, pinned: the proof and its three openings on the toy circuit ([`super::verifier::digest`]), so
/// that a change to how the prover computes cannot change a byte of what it proves.
#[test]
fn proofs_are_pinned() {
    let mut rng = StdRng::seed_from_u64(0x1D);
    let s = setup(&mut rng);
    let proved = s.prove(&mut rng);
    let openings = open(proved.tables, &proved.claims, &s.index);
    let hex: String = super::verifier::digest(&proved.proof, &openings)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    // Pinned at v5g: its label (the name `membership-v5g`, the circuit's IV, the proof frame's resolved claim) and the
    // PIOPs' chain fix every challenge and the masks' key; leanPCS's WHIR shape (`crates/upstream/README.md`) the
    // openings.
    assert_eq!(hex, "ce8bee912c8cf906dd8e03c1ffcb7389b163a0a3e12475ed2aac70723d389f47");
}

/// An honest proof on the toy circuit leaves three true claims whose openings verify; the stream holds what
/// [`stream`] says; an opening of one claim does not open another; a changed revealed value leaves a false witness
/// or wiring claim; a proof read against another statement leaves a false claim.
#[test]
fn claims_hold_for_a_witness() {
    let mut rng = StdRng::seed_from_u64(0x5A);
    let s = setup(&mut rng);
    let proved = s.prove(&mut rng);
    assert_eq!(truth(&s.index, &proved), [true; 3]);
    let st = &proved.proof.stream;
    assert_eq!(st.len(), stream::LEN);
    assert_eq!(
        [st[stream::WITNESS_OOD], st[stream::TABLE_OOD]],
        [proved.commitments.witness.ood, proved.commitments.table.ood]
    );
    let log_rows = s.circuit.log_rows;
    let witness_words = proved.tables.witness_words();
    let openings = open(proved.tables, &proved.claims, &s.index);
    assert_eq!(
        verify_openings(log_rows, &s.commitment, &proved.commitments, &proved.claims, &openings),
        Ok(())
    );
    let mut swapped = Openings(openings.0.clone());
    swapped.0.swap(0, 2);
    assert!(verify_openings(log_rows, &s.commitment, &proved.commitments, &proved.claims, &swapped).is_err());

    // A revealed value changed: X, C, S fail the witness claim, next_u, next_v the wiring claim.
    for at in stream::ROW_VALUES..stream::LEN {
        let mut changed = proved.proof.stream.clone();
        changed[at] += random_e(&mut rng);
        let (_, claims) =
            verify(&s.commitment, &s.statement, &Proof { stream: changed }, log_rows).expect("a reduction");
        let (words, claim) = if at < stream::NEXT {
            (&witness_words[..], &claims.witness)
        } else {
            (s.index.wiring(), &claims.wiring)
        };
        assert_ne!(opening::evaluate(words, &claim.point), claim.value, "scalar {at}");
    }

    // Another statement.
    let mut other = s.statement;
    other.msg[5] ^= 0x01;
    let wrong = prove_with_seed(&s.circuit, &s.index, &s.commitment, &other, &s.cells, &seed(&mut rng));
    assert!(truth(&s.index, &wrong).contains(&false));
}

/// The layouts: `W`'s data sits at [`pcs_claim::mask::data_index`] and every other word is a mask; `T`'s masks are
/// in the kernel `N` (the `a = 0` slots' mask a multiple of `κ`, the slot `(1,1)` empty of data), dense in the first
/// [`MASK_GROUPS`] groups and below [`mask_run`] elsewhere, and **invisible to `T`'s claim** (the unmasked table
/// takes the claim's value) though not to a random point; `P = B_0 + ζ B_1` has `B_0(0) = 0` and `B_1` constant.
#[test]
fn the_tables_are_laid_out() {
    let mut rng = StdRng::seed_from_u64(0x1A);
    let s = setup(&mut rng);
    let proved = s.prove(&mut rng);
    let m = s.circuit.cells().trailing_zeros() as usize;
    let np = 1usize << (m - 1);

    // W: the data words are the columns' coefficients (ũ's top one, coefficient n' − 1, in place).
    let w = whole(&proved.tables.witness_words(), m + 2);
    // Below the padding rows the columns are the cells'.
    let used = 2 * s.circuit.used_rows;
    let data: Vec<F64> = (0..2 * np).map(|j| w[pcs_claim::mask::data_index(m + 2, j)]).collect();
    let (mut du, mut dv) = (data[..np].to_vec(), data[np..].to_vec());
    crate::ntt::values(&mut du, F64::ZERO);
    crate::ntt::values(&mut dv, F64::ZERO);
    assert_eq!(
        &du[..used],
        (0..used).map(|j| s.cells[cell_at(j, 0)]).collect::<Vec<_>>()
    );
    assert_eq!(
        &dv[..used],
        (0..used).map(|j| s.cells[cell_at(j, 1)]).collect::<Vec<_>>()
    );
    // The padding rows' gates hold, their cells not the witness's zeros.
    for r in s.circuit.padding_rows() {
        let (x, y, c, v) = (du[2 * r], dv[2 * r], dv[2 * r + 1], du[2 * r + 1]);
        assert_eq!(v, y + c + x * c);
        assert!(!x.is_zero() && !y.is_zero() && !c.is_zero());
    }
    // T.
    let t = whole(proved.tables.table.words(), m + 4);
    let run = 1usize << layout::kernel_bits(m);
    let sparse = mask_run(m);
    assert!(sparse < run, "the toy's T has positions past the sparse masks");
    for g in 0..32 {
        let dense = g < MASK_GROUPS;
        for x in [0, 1, sparse - 1, sparse, run - 1] {
            let masked = dense || x < sparse;
            for f in 0..4 {
                assert_eq!(
                    !t[kernel_index(m, f, 1, g, x)].is_zero(),
                    masked && layout::t_lane_masked(1, g),
                    "a = 1, group {g}, position {x}, slot {f}"
                );
            }
            assert_eq!(
                !t[kernel_index(m, 3, 0, g, x)].is_zero(),
                masked && layout::t_lane_masked(0, g),
                "μ, group {g}, position {x}"
            );
        }
    }
    // The pruned layouts' zero lanes (`docs/membership.md`): 29 of T's (22 with `MASK_EMPTY_GROUPS`), 22 of W's.
    let lane_t = 1usize << (m - 2);
    let zero_t = pcs_claim::zero_lanes(&t, lane_t);
    assert!(
        (0..64).all(|l| zero_t[l] == !layout::t_lane_masked(l & 1, l >> 1)),
        "T's zero lanes"
    );
    assert_eq!(
        zero_t.iter().filter(|&&z| z).count(),
        if layout::MASK_EMPTY_GROUPS { 22 } else { 29 }
    );
    let zero_w = pcs_claim::zero_lanes(&w, 1 << (m - 4));
    assert!(
        (0..64).all(|l| zero_w[l] == !layout::w_lane_masked(l)),
        "W's zero lanes"
    );
    // W's masks only in their runs: h = 0 below the short run, h = 1 of a short partner lane below H_RUN.
    let (lane_w, half_w) = (1usize << (m - 4), 1usize << (m - 5));
    let run_w = pcs_claim::mask::short_run(m + 2).min(half_w);
    for l in 0..64 {
        let words = &w[l * lane_w..(l + 1) * lane_w];
        assert!(
            words[run_w..half_w].iter().all(|x| x.is_zero()),
            "W lane {l}: h = 0 past the run"
        );
        if l & 1 == 1 && pcs_claim::mask::PARTNER_SHORT.contains(&(l >> 1)) {
            assert!(
                words[half_w + pcs_claim::mask::H_RUN..].iter().all(|x| x.is_zero()),
                "W lane {l}: h = 1"
            );
        }
        // And the masks are there, to the end of their runs (a smaller mask space would break the coupling).
        if !zero_w[l] {
            assert!(
                !words[0].is_zero() && !words[run_w - 1].is_zero(),
                "W lane {l}: its h = 0 run"
            );
            if l & 1 == 1 {
                let end = if pcs_claim::mask::PARTNER_DENSE.contains(&(l >> 1)) {
                    2 * half_w
                } else {
                    half_w + pcs_claim::mask::H_RUN
                };
                assert!(
                    !words[half_w].is_zero() && !words[end - 1].is_zero(),
                    "W lane {l}: its h = 1 masks"
                );
            }
        }
    }
    let d = unmask(&t, m);
    let claim = &proved.claims.copy;
    assert_eq!(
        opening::evaluate(&d, &claim.point),
        claim.value,
        "the unmasked table takes the claim's value"
    );
    let diff: Vec<F64> = t.iter().zip(&d).map(|(&a, &b)| a + b).collect();
    assert_eq!(
        opening::evaluate(&diff, &claim.point),
        F192::ZERO,
        "the masks are invisible to the claim"
    );
    let z: Vec<F192> = (0..m + 4).map(|_| random_e(&mut rng)).collect();
    assert_ne!(opening::evaluate(&diff, &z), F192::ZERO, "but not to a random point");
    // P's digit 0 has no constant term (`y h`); its digit 1 is one word (b) a limb.
    for l in 0..3 {
        let f = layout::LIMB_SLOT[l];
        assert!(d[kernel_index(m, f, 0, 16, 0)].is_zero(), "B_0(0) = 0, limb {l}");
        assert!(!d[kernel_index(m, f, 0, 24, 0)].is_zero(), "b, limb {l}");
        for g in 24..32 {
            assert!(
                (0..run).all(|x| (g == 24 && x == 0) || d[kernel_index(m, f, 0, g, x)].is_zero()),
                "B_1, group {g}"
            );
        }
    }
}

/// The openings' level-0 rows show the masks: in a row of `W` or `T` every lane the pruned layout masks is nonzero
/// (`T`'s partner lanes and its group 24 would be zero without them) and every other lane is zero; `W`'s and `T`'s
/// openings are of `m + 2` and `m + 4` variables.
#[test]
fn the_openings_rows_carry_the_masks() {
    let mut rng = StdRng::seed_from_u64(0x0E);
    let s = setup(&mut rng);
    let proved = s.prove(&mut rng);
    let m = s.circuit.cells().trailing_zeros() as usize;
    // Without the masks, half of T's lanes (a = 1) are zero: their rows' words would be.
    let unmasked = unmask(&whole(proved.tables.table.words(), m + 4), m);
    let openings = open(proved.tables, &proved.claims, &s.index);
    assert_eq!(proved.claims.witness.point.len(), m + 2);
    assert_eq!(proved.claims.copy.point.len(), m + 4);
    let pcs_claims = proved.claims.pcs_claims(&s.commitment, &proved.commitments);
    for k in [0, 2] {
        let (_, rows) = pcs_claim::lean_pcs::first_level_rows(&pcs_claims[k], &openings.0[k]).expect("rows");
        assert!(rows.len() > 100, "queried rows");
        for row in rows {
            assert_eq!(row.len(), 64);
            // Row word 63 − l is lane l (the codeword leads with the last lane).
            for (i, w) in row.iter().enumerate() {
                let l = 63 - i;
                let masked = if k == 0 {
                    layout::w_lane_masked(l)
                } else {
                    layout::t_lane_masked(l & 1, l >> 1)
                };
                assert_eq!(!w.is_zero(), masked, "opening {k}: lane {l} is masked or data, or zero");
            }
        }
    }
    let zero = pcs_claim::zero_lanes(&unmasked, 1 << (m - 2));
    assert_eq!(zero.iter().filter(|&&z| z).count(), 32 + 7);
}

/// The index: `D_u D_v = Σ_k α^k E_k` from its coefficients equals the product of `σ_u, σ_v` at a random point; the
/// `b` correction's denominator is a nonzero polynomial; the pole condition holds.
#[test]
fn the_index_holds_d_u_d_v() {
    let mut rng = StdRng::seed_from_u64(0x1D);
    let circuit = HalfCircuit::of(&toy());
    assert!(pole_condition_holds(&circuit.sigma));
    let index = Index::new(&circuit);
    let np = circuit.cells() / 2;
    let (z, alpha) = (random_e(&mut rng), random_e(&mut rng));
    let novel =
        |f: &[F64], at: F192| crate::poly::evaluate_interleaved(f, 1, &chain(at, f.len().trailing_zeros() as usize))[0];
    let (su_c, sv_c) = index.sigma_coefficients();
    let (su, sv) = (novel(su_c, z), novel(sv_c, z));
    let gamma = F192::from(gamma1(np));
    let direct = (alpha + z) * (alpha + su) * (alpha + z + gamma) * (alpha + sv);
    // X_{2n'} at z: w_{m}(z).
    let m = np.trailing_zeros() as usize + 1;
    let x2n = chain(z, m + 1)[m];
    let e_k = super::index::e_coefficients(su_c, sv_c);
    let e: Vec<F192> = (0..3).map(|k| novel(&e_k[k], z)).collect();
    assert_eq!(index.b_denominator(), [e_k[0][np] + index.top, e_k[1][np], e_k[2][np]]);
    // The coefficient n' read off the coset's values (`Index::coefficient_weights`) is the interpolation's.
    {
        let weights = index.coefficient_weights();
        let mut values: Vec<F64> = (0..2 * np).map(|_| F64(rng.next_u64())).collect();
        let by_weights = (0..2 * np).fold(F64::ZERO, |acc, i| {
            let y = super::index::coset(m) + point(i);
            acc + values[i] * weights[i / np] * y.inv()
        });
        crate::ntt::coefficients_cols(&mut [&mut values[..]], super::index::coset(m));
        assert_eq!(by_weights, values[np]);
    }
    // E_3 = σ_u + σ_v + 1 + γ.
    let mut e3: Vec<F64> = su_c.iter().zip(sv_c).map(|(&a, &b)| a + b).collect();
    e3[0] += gamma1(np);
    e3.resize(2 * np, F64::ZERO);
    let via = e[0]
        + x2n.mul_base(index.top)
        + alpha * e[1]
        + alpha * alpha * e[2]
        + alpha * alpha * alpha * novel(&e3, z)
        + alpha * alpha * alpha * alpha;
    assert_eq!(via, direct);
    assert!(index.b_denominator().iter().any(|c| !c.is_zero()));
    // The pins are ũ-positions of the first rows' V cells.
    let (p, _) = pins();
    assert!((0..PUBLIC_ROWS).all(|k| p[k] == point(crate::half::label_index(pinned_cell(k), 2 * np))));
}

/// A cheating prover absorbs a bad witness's errors into `h` after `α` ([`cheat`]): the witness and wiring claims
/// hold and the copy claim fails, whether it drops `y h`'s coefficient `n'`, spills it into `P`'s digit 1, or zeroes
/// the sum at one point; for a gate's error (a row's output and its readers), a pin's, a copy's, a copy alone, and
/// two equal gate errors in two padding rows. The negative control: two padding rows' `X` and `C` cells made two
/// 2-cycles (a wiring the pole condition refuses, and so [`Index::new`]): the same two errors cancel and every claim
/// holds.
#[test]
fn absorbed_errors_fail_the_copy_claim() {
    let mut rng = StdRng::seed_from_u64(0xAB5);
    let s = setup(&mut rng);
    let base = Randomness::derive(&seed(&mut rng), &s.circuit, &s.commitment, &s.statement, &s.cells);
    let run = |circuit: &HalfCircuit, index: &Index, cells: &[F64], randomness: &Randomness, how: Cheat| {
        let commitment = index.commitment();
        let proved = cheat::with(how, || {
            prove_with_randomness(circuit, index, &commitment, &s.statement, cells, randomness)
        });
        truth(index, &proved)
    };
    const CHEATS: [Cheat; 3] = [Cheat::Absorb, Cheat::AbsorbSpill, Cheat::AbsorbBalance];
    for how in CHEATS {
        assert_eq!(
            run(&s.circuit, &s.index, &s.cells, &base, how),
            [true; 3],
            "{how:?}: a witness has no errors"
        );
    }
    let sigma = &s.circuit.sigma;
    let cycle_of = |start: usize| {
        let mut cycle = vec![start];
        let mut i = sigma[start] as usize;
        while i != start {
            cycle.push(i);
            i = sigma[i] as usize;
        }
        cycle
    };
    let some_row = PUBLIC_ROWS + 256 + 9000;
    assert!(some_row < s.circuit.used_rows);
    let (r1, r2) = (s.circuit.used_rows + 1, s.circuit.used_rows + 2);
    let first = s.circuit.used_rows;
    type Tamper<'a> = &'a dyn Fn(&mut Vec<F64>, &mut Randomness);
    let cases: [(&str, Tamper); 5] = [
        ("gate", &|cells, _| {
            cycle_of(4 * some_row + 3)
                .into_iter()
                .for_each(|i| cells[i] += F64::ONE)
        }),
        ("pin", &|cells, _| {
            // The anchored word and the anchor's output: its gate holds, its pin does not.
            cycle_of(anchor_cell(2)).into_iter().for_each(|i| cells[i] += F64::ONE);
            cells[pinned_cell(2)] += F64::ONE;
        }),
        ("copy", &|cells, _| cells[4 * some_row] += F64::ONE),
        ("copy only", &|cells, _| {
            cells[4 * some_row + 1] += F64::ONE;
            cells[4 * some_row + 3] += F64::ONE;
        }),
        ("two padding gates", &|_, r| {
            r.padding[r1 - first][3] += F64::ONE;
            r.padding[r2 - first][3] += F64::ONE;
        }),
    ];
    for (name, tamper) in cases {
        let (mut cells, mut randomness) = (s.cells.clone(), base.clone());
        tamper(&mut cells, &mut randomness);
        for how in CHEATS {
            assert_eq!(
                run(&s.circuit, &s.index, &cells, &randomness, how),
                [true, true, false],
                "{name}, {how:?}"
            );
        }
    }

    // The negative control.
    let mut broken = s.circuit.clone();
    for (a, b) in [(4 * r1, 4 * r2), (4 * r1 + 2, 4 * r2 + 2)] {
        broken.sigma[a] = b as u32;
        broken.sigma[b] = a as u32;
    }
    assert!(!pole_condition_holds(&broken.sigma));
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| Index::new(&broken)));
    assert!(refused.is_err(), "the index refuses the wiring");
    let unchecked = Index::new_unchecked(&broken);
    let mut randomness = base.clone();
    // The two rows' X and C equal (their copies hold), their gates honest: a witness of the broken circuit.
    let [x, y, c, _] = randomness.padding[r1 - first];
    randomness.padding[r2 - first] = [x, y, c, y + c + x * c];
    assert_eq!(
        run(&broken, &unchecked, &s.cells, &randomness, Cheat::Absorb),
        [true; 3],
        "a witness"
    );
    randomness.padding[r1 - first][3] += F64::ONE;
    randomness.padding[r2 - first][3] += F64::ONE;
    assert_eq!(
        run(&broken, &unchecked, &s.cells, &randomness, Cheat::Absorb),
        [true; 3],
        "the two errors cancel"
    );
}

/// `D_u D_v(s)` and `ζ` from a copy claim's last two coordinates, `ζ/(1 + ζ)` and `κ = D_u D_v/(ζ + D_u D_v)`.
fn copy_coins(claims: &super::verifier::Claims) -> (F192, F192) {
    let point = &claims.copy.point;
    let (t, kappa) = (point[point.len() - 2], point[point.len() - 1]);
    let zeta = t * (F192::ONE + t).inv();
    (kappa * zeta * (F192::ONE + kappa).inv(), zeta)
}

/// The `next_u` that makes `ζ + D_u D_v(s) = 0`, from the claims of two choices of it (`α`, `s` drawn before it;
/// `D_u D_v` affine in it).
fn degenerate_next_u(commitment: &Commitment, statement: &Statement, proof: &Proof, log_rows: usize) -> F192 {
    let at = |next_u: F192| {
        let mut stream = proof.stream.clone();
        stream[stream::NEXT] = next_u;
        let (_, claims) = verify(commitment, statement, &Proof { stream }, log_rows).expect("a reduction");
        copy_coins(&claims)
    };
    let n1 = proof.stream[stream::NEXT];
    let n2 = n1 + F192::ONE;
    let ((d1, zeta), (d2, _)) = (at(n1), at(n2));
    let slope = (d1 + d2) * (n1 + n2).inv();
    n1 + (zeta + d1) * slope.inv()
}

/// A proof whose `next_u` sets `ζ + D_u D_v(s) = 0` is `Degenerate`, and one value off it is not.
#[test]
fn a_degenerate_copy_denominator_is_rejected() {
    let mut rng = StdRng::seed_from_u64(0xDE);
    let s = setup(&mut rng);
    let proved = s.prove(&mut rng);
    let log_rows = s.circuit.log_rows;
    let next_u = degenerate_next_u(&s.commitment, &s.statement, &proved.proof, log_rows);
    let mut stream = proved.proof.stream.clone();
    stream[stream::NEXT] = next_u;
    assert_eq!(
        verify(&s.commitment, &s.statement, &Proof { stream: stream.clone() }, log_rows).err(),
        Some(crate::scalar::VerifyError::Degenerate)
    );
    stream[stream::NEXT] = next_u + F192::ONE;
    assert!(verify(&s.commitment, &s.statement, &Proof { stream }, log_rows).is_ok());
}

/// `T`'s sparse masks run `2^{r+3}` positions (one out-of-domain answer), `2^r ≥ |Q| + 2` the least, at every
/// supported size; `2^12` at the deployed `2^22` rows.
#[test]
fn the_sparse_mask_run_is_derived() {
    for log_rows in super::MIN_LOG_ROWS..=super::MAX_LOG_ROWS {
        let m = log_rows + 2;
        let q = pcs_claim::lean_pcs::first_level_queries(m + 4);
        let r = mask_run(m) >> 3;
        assert!(
            r.is_power_of_two() && r >= q + 2 && r / 2 < q + 2,
            "2^{log_rows} rows: |Q| = {q}"
        );
    }
    assert_eq!(mask_run(24), 1 << 12);
}

/// A size outside `2^14 .. 2^22` rows is rejected before anything is read.
#[test]
fn unsupported_sizes_are_rejected() {
    let statement = Statement {
        msg: [1; 40],
        piop: [3; 32],
    };
    let index = Commitment {
        root: [0; 40],
        ood: F192::ZERO,
    };
    let proof = Proof {
        stream: vec![F192::ZERO; stream::LEN],
    };
    for log_rows in [0, 12, 13, 23, 40] {
        assert_eq!(
            verify(&index, &statement, &proof, log_rows).err(),
            Some(crate::scalar::VerifyError::Shape)
        );
    }
    for log_rows in super::MIN_LOG_ROWS..=super::MAX_LOG_ROWS {
        assert!(
            super::table_vars(log_rows)
                .iter()
                .all(|&n| (opening::MIN_VARIABLES..=opening::MAX_VARIABLES).contains(&n))
        );
    }
}

/// The plain variant (v5p) on the toy circuit: its proof is deterministic and pinned, its claims are true and their
/// openings verify; a proof read against another statement or with a changed value, the openings swapped, or the
/// proof read as v5z's leaves a claim whose opening fails; sizes outside `2^14 .. 2^23` rows are rejected.
#[test]
fn the_plain_variant() {
    use super::Variant;
    use super::prover::prove_plain;
    use super::verifier::{open_plain, verify_openings_with, verify_with};
    let s = setup(&mut StdRng::seed_from_u64(0x7031));
    let (plain, rows) = (Variant::Plain, s.circuit.log_rows);
    let proved = prove_plain(&s.circuit, &s.index, &s.commitment, &s.statement, s.cells.clone());
    let openings = open_plain(proved.tables, &proved.claims, &s.index);
    let digest: String = super::verifier::digest(&proved.proof, &openings)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    assert_eq!(
        digest, "46ca01f25fd1a7d4787736aae5a174c216bd5777889ec6e81674c34d4cc0e6c4",
        "v5p's proof"
    );
    let check = |statement: &Statement, proof: &Proof, variant: Variant, openings: &Openings| {
        let (commitments, claims) = verify_with(variant, &s.commitment, statement, proof, rows).expect("a stream");
        verify_openings_with(variant, rows, &s.commitment, &commitments, &claims, openings)
    };
    let (commitments, claims) = verify_with(plain, &s.commitment, &s.statement, &proved.proof, rows).unwrap();
    assert_eq!((&commitments, &claims), (&proved.commitments, &proved.claims));
    assert_eq!(check(&s.statement, &proved.proof, plain, &openings), Ok(()));

    let mut other = s.statement;
    other.msg[0] ^= 1;
    assert!(
        check(&other, &proved.proof, plain, &openings).is_err(),
        "another statement"
    );
    let mut proof = proved.proof.clone();
    proof.stream[8] += F192::ONE;
    assert!(
        check(&s.statement, &proof, plain, &openings).is_err(),
        "a changed value"
    );
    let mut swapped = Openings(openings.0.clone());
    swapped.0.swap(0, 2);
    assert!(
        check(&s.statement, &proved.proof, plain, &swapped).is_err(),
        "the openings swapped"
    );
    assert!(
        check(&s.statement, &proved.proof, Variant::Zk, &openings).is_err(),
        "read as v5z"
    );

    for log_rows in [12, 13, 24, 40] {
        assert_eq!(
            verify_with(plain, &s.commitment, &s.statement, &proved.proof, log_rows).err(),
            Some(crate::scalar::VerifyError::Shape)
        );
    }
    for log_rows in super::MIN_LOG_ROWS..=plain.max_log_rows() {
        assert!(
            plain
                .table_vars(log_rows)
                .iter()
                .all(|&n| (opening::MIN_VARIABLES..=opening::MAX_VARIABLES).contains(&n))
        );
    }
}

/// The real membership circuit (`2^22` rows), its index and commitment, and a proof for a random secret.
fn membership_proof() -> (HalfCircuit, Index, Commitment, Proved) {
    use crate::circuit::{membership, membership_inputs};
    use crate::statement::Secret;
    let mut rng = StdRng::seed_from_u64(0x7E);
    let circuit = membership();
    let half = HalfCircuit::of(&circuit);
    let index = Index::new(&half);
    let commitment = index.commitment();
    let secret = Secret::random(&mut rng, None);
    let cells = circuit.cells(&membership_inputs(&secret));
    let proved = prove_with_seed(&half, &index, &commitment, &secret.statement(), &cells, &seed(&mut rng));
    (half, index, commitment, proved)
}

/// The real membership circuit (`2^22` rows) and a random secret: three true claims, the openings verify, the pole
/// condition and the index's checks hold; the index commitment and the proof with its openings
/// ([`super::verifier::digest`]) are pinned, so that a change to how the prover computes cannot change a byte of the
/// real proof. Ignored by default (`cargo test --release -p quotient --lib v5z -- --ignored`).
#[test]
#[ignore = "the real circuit: cargo test --release -p quotient --lib v5z -- --ignored"]
fn completeness_on_membership() {
    let (half, index, commitment, proved) = membership_proof();
    assert_eq!(truth(&index, &proved), [true; 3]);
    let openings = open(proved.tables, &proved.claims, &index);
    let hex = |bytes: &[u8]| bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let (root, ood) = (hex(&commitment.root), commitment.ood);
    let digest = hex(&super::verifier::digest(&proved.proof, &openings));
    println!("index root {root}, ood {:016x} {:016x} {:016x}", ood.c0, ood.c1, ood.c2);
    println!("proof digest {digest}");
    assert_eq!(
        (root.as_str(), [ood.c0, ood.c1, ood.c2]),
        (
            "b7419357c93db1ec3f4ebcd41b116dc8f21acf7dd0184f1d1fb8ae56a7cf0d0400ff907227dc969b",
            [0xcc8bef21a91bfe54, 0x343efafec4aa831f, 0x6cc9c820e6183980]
        ),
        "the index commitment"
    );
    assert_eq!(
        digest, "d8ae0c9feb36a80e80c7ffcc22f6d47531cdd26d4e9db98e7b1407c2de2a5e1d",
        "the proof (the pruned masks, docs/membership.md; v5g's label and chain, docs/frame.md; leanPCS's WHIR shape, \
         crates/upstream/README.md)"
    );
    assert_eq!(
        verify_openings(
            half.log_rows,
            &commitment,
            &proved.commitments,
            &proved.claims,
            &openings
        ),
        Ok(())
    );
    println!("padding rows: {}", half.padding_rows().len());
}

/// The rank over `K` of `columns`, each a vector of `K`-coordinates.
fn rank(mut columns: Vec<Vec<F64>>) -> usize {
    let rows = columns.first().map_or(0, Vec::len);
    let mut rank = 0;
    for row in 0..rows {
        let Some(pivot) = (rank..columns.len()).find(|&c| !columns[c][row].is_zero()) else {
            continue;
        };
        columns.swap(rank, pivot);
        let inverse = columns[rank][row].inv();
        let pivot_column = columns[rank].clone();
        for (c, column) in columns.iter_mut().enumerate() {
            if c != rank && !column[row].is_zero() {
                let factor = column[row] * inverse;
                for (x, &p) in column.iter_mut().zip(&pivot_column) {
                    *x += factor * p;
                }
            }
        }
        rank += 1;
    }
    rank
}

fn coordinates(xs: &[F192]) -> Vec<F64> {
    xs.iter().flat_map(|x| [F64(x.c0), F64(x.c1), F64(x.c2)]).collect()
}

/// The revealed values are uniform by the padding rows (`docs/membership.md`), and how: on `T'` the
/// Lagrange basis is `L_j(s) = Z'(s) / (s + point(j))` (`Z'`'s linear coefficient is 1), and `L_j(s + 1) =
/// L_{j ⊕ 1}(s)`. A padding row `r` sits at `ũ[2r] = X`, `ṽ[2r] = Y`, `ṽ[2r + 1] = C`, `ũ[2r + 1] = V`, and the
/// revealed values are `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)`. With `a, b = L_{2r}(s), L_{2r+1}(s)` and
/// the rows' `X` words fixed, a `C` word moves `(X, C, S)` by `((1 + X_r) b, a, (1 + X_r) a + b)` (`V = Y + C (1 +
/// X)`): rank 9 over `K`, all of `E^3`. A `Y` word moves it by `(b, b, 0)`. Checked against the prover: one padding
/// word changed, every challenge fixed, the revealed values move as the formulas say.
#[test]
fn revealed_values_are_uniform_by_the_padding_rows() {
    use crate::transcript::FIXED;
    let mut rng = StdRng::seed_from_u64(0x41D);
    let st = setup(&mut rng);
    let np = st.circuit.cells() / 2;
    let h = np.trailing_zeros() as usize;
    let challenges: Vec<F192> = (0..4).map(|_| random_e(&mut rng)).collect();
    let s = challenges[1];
    let z = chain(s, h + 1)[h];
    let lag = |j: usize| z * (s + F192::from(point(j))).inv();
    let base = Randomness::derive(&seed(&mut rng), &st.circuit, &st.commitment, &st.statement, &st.cells);
    let first = st.circuit.used_rows;
    let rows: Vec<usize> = st.circuit.padding_rows().skip(1000).take(12).collect();

    // With the X words fixed, the C words: rank 9 onto (X, C, S).
    let c_move = |r: usize, delta: F64| {
        let (a, b) = (lag(2 * r), lag(2 * r + 1));
        let g = delta * (F64::ONE + base.padding[r - first][0]);
        [b.mul_base(g), a.mul_base(delta), a.mul_base(g) + b.mul_base(delta)]
    };
    let c_columns: Vec<Vec<F64>> = rows.iter().map(|&r| coordinates(&c_move(r, F64::ONE))).collect();
    assert_eq!(rank(c_columns), 9);

    // Against the prover.
    FIXED.with(|fixed| *fixed.borrow_mut() = Some(challenges.clone()));
    let revealed = |randomness: &Randomness| {
        let proved = st.prove_with(randomness);
        let v = &proved.proof.stream[stream::ROW_VALUES..stream::NEXT];
        [v[0], v[1], v[2]]
    };
    let before = revealed(&base);
    let r = rows[3];
    let delta = F64(rng.next_u64());
    let b = lag(2 * r + 1).mul_base(delta);
    for (word, expect) in [(2, c_move(r, delta)), (1, [b, b, F192::ZERO])] {
        let mut changed = base.clone();
        let row = &mut changed.padding[r - first];
        row[word] += delta;
        row[3] = row[1] + row[2] + row[0] * row[2];
        let after = revealed(&changed);
        let moved: [F192; 3] = std::array::from_fn(|i| after[i] + before[i]);
        assert_eq!(moved, expect, "padding word {word}");
    }
    FIXED.with(|fixed| *fixed.borrow_mut() = None);
}

/// The coins of an opening of `claim` (leanPCS) read off `proof`, in the format `pcs_claim::mask`'s ignored tests
/// `lemma_6_at_the_real_coins_of_t` and `lemma_3_at_the_real_coins_of_w` read (`MASK_COINS_T`, `MASK_COINS_W`): `n`,
/// level 0's six fold challenges, the commitment's out-of-domain point, the claim's point (each element `c0 c1 c2` in
/// hex), the level-0 queries as drawn. A word of a row the opening shows is nonzero exactly when its lane is masked
/// (`masked`, by lane: masks and data; the pruned layouts' other lanes zero).
/// Returns the text and the query count, distinct and not. [Adopted from the adversarial review of the switch to
/// leanPCS.]
fn level0_coins(
    claim: &pcs_claim::lean_pcs::PcsClaim,
    proof: &[u8],
    masked: impl Fn(usize) -> bool,
) -> (String, usize, usize) {
    use std::fmt::Write;
    let n = claim.n as usize;
    let shape = pcs_claim::lean_pcs::config(n);
    let [iv, public_input] = pcs_claim::lean_pcs::seed(claim).map(|words| {
        let mut digest = [0u8; 32];
        for (k, word) in words.iter().enumerate() {
            digest[8 * k..8 * k + 8].copy_from_slice(&word.to_le_bytes());
        }
        leanvm_verifier::Digest(digest)
    });
    let mut tr = leanvm_verifier::Transcript::new(proof, iv, public_input, false);
    tr.sample();
    let mut out = format!("{n}\n");
    for _ in 0..shape.folds[0] {
        tr.next_scalars(2).expect("a round's message");
        tr.grind_check(shape.fold_grinding_bits[0]).expect("the grind");
        let a = tr.sample();
        writeln!(out, "{:x} {:x} {:x}", a.c0, a.c1, a.c2).unwrap();
    }
    for x in pcs_claim::lean_pcs::ood_point(n, &claim.root)
        .iter()
        .chain(&claim.point)
    {
        writeln!(out, "{:x} {:x} {:x}", x.c0, x.c1, x.c2).unwrap();
    }
    let (queries, rows) = pcs_claim::lean_pcs::first_level_rows(claim, proof).expect("the rows");
    assert_eq!(queries.len(), pcs_claim::lean_pcs::first_level_queries(n));
    assert!(
        rows.iter()
            .all(|row| row.len() == 64 && row.iter().enumerate().all(|(i, w)| (*w != F64::ZERO) == masked(63 - i))),
        "a word of an opened row nonzero exactly in the masked lanes"
    );
    let mut distinct = queries.clone();
    distinct.sort_unstable();
    distinct.dedup();
    let line: Vec<String> = queries.iter().map(|q| q.to_string()).collect();
    writeln!(out, "{}", line.join(" ")).unwrap();
    (out, queries.len(), distinct.len())
}

/// `W`'s and `T`'s openings (claims 0 and 2): their coins ([`level0_coins`]), written to `V5Z_COINS_DIR` as
/// `<prefix>_w.txt`, `<prefix>_t.txt` if it is set.
fn write_level0_coins(
    prefix: &str,
    index: &Commitment,
    claims: &super::verifier::Claims,
    commitments: &super::verifier::Commitments,
    openings: &Openings,
) {
    let claims = claims.pcs_claims(index, commitments);
    for (k, name) in [(0, "w"), (2, "t")] {
        let masked = |l: usize| {
            if k == 0 {
                layout::w_lane_masked(l)
            } else {
                layout::t_lane_masked(l & 1, l >> 1)
            }
        };
        let (text, count, distinct) = level0_coins(&claims[k], &openings.0[k], masked);
        println!(
            "{prefix} {name}: n = {}, {count} queries, {distinct} distinct",
            claims[k].n
        );
        if let Some(dir) = std::env::var_os("V5Z_COINS_DIR") {
            let path = std::path::Path::new(&dir).join(format!("{prefix}_{name}.txt"));
            std::fs::write(&path, text).expect("the coins file");
        }
    }
}

/// The coins of a toy proof's openings of `W` and `T`, read off the proof; with `V5Z_COINS_DIR` set, written there
/// for `pcs_claim::mask`'s real-coins tests:
/// `V5Z_COINS_DIR=$d cargo test --release -p quotient --lib v5z_level0_coins -- --include-ignored`, then
/// `MASK_COINS_W=$d/toy_w.txt MASK_COINS_T=$d/toy_t.txt cargo test --release -p pcs_claim --lib -- --ignored
/// real_coins` (`full_*` the real circuit's).
#[test]
fn v5z_level0_coins() {
    let mut rng = StdRng::seed_from_u64(0x0E);
    let s = setup(&mut rng);
    let proved = s.prove(&mut rng);
    let openings = open(proved.tables, &proved.claims, &s.index);
    write_level0_coins("toy", &s.commitment, &proved.claims, &proved.commitments, &openings);
}

/// [`v5z_level0_coins`] on the real membership circuit.
#[test]
#[ignore = "the real circuit: V5Z_COINS_DIR=<dir> cargo test --release -p quotient --lib -- --ignored v5z_level0_coins"]
fn v5z_level0_coins_on_membership() {
    let (half, index, commitment, proved) = membership_proof();
    let openings = open(proved.tables, &proved.claims, &index);
    assert_eq!(
        verify_openings(
            half.log_rows,
            &commitment,
            &proved.commitments,
            &proved.claims,
            &openings
        ),
        Ok(())
    );
    write_level0_coins("full", &commitment, &proved.claims, &proved.commitments, &openings);
}

/// Attack tests written by the adversarial review of the deployed benchmark (v5c with the pruned masks,
/// 2026-12-19): the prover's secret words (no keystream word drawn twice, in one proof or across proofs; no mask
/// outside the pruned spaces), and the witness claim's conic (its kernel at a known `t`, closed by the transcript's
/// order alone).
mod review_deployed {
    use std::collections::HashSet;

    use pcs_claim::mask::{H_RUN, PARTNER_DENSE, PARTNER_SHORT, short_run};

    use super::*;

    /// Every secret word a proof draws: the padding rows' `X, Y, C`, `W`'s masks and `T`'s (its `μ` words and its
    /// partner lanes' words), read off the tables the prover commits. Asserts on the way that no word outside the
    /// pruned mask spaces `M'` (`docs/membership.md`) is set: zero lanes zero, short runs short.
    fn secret_words(s: &Setup, randomness: &Randomness) -> Vec<u64> {
        let proved = s.prove_with(randomness);
        let m = s.circuit.cells().trailing_zeros() as usize;
        let mut out: Vec<u64> = randomness
            .padding
            .iter()
            .flat_map(|row| [row[0].0, row[1].0, row[2].0])
            .collect();
        // W.
        let n = m + 2;
        let d = n - pcs_claim::LANE_FOLD;
        let half = 1usize << (d - 1);
        let run = short_run(n);
        assert!(run < half, "the toy circuit's W has short h = 0 runs");
        // The committed words: all but the trailing zero lane, which the commitment leaves out (zero).
        let mut w = proved.tables.witness_words();
        assert_eq!(w.len(), 63 << d, "W's words but its last lane");
        w.resize(1 << n, F64::ZERO);
        for lane in 0..64 {
            let (h0, h1) = w[lane << d..(lane + 1) << d].split_at(half);
            let g = lane >> 1;
            let (masked0, masked1) = if lane & 1 == 0 {
                (run, 0)
            } else if PARTNER_DENSE.contains(&g) {
                (run, half)
            } else if PARTNER_SHORT.contains(&g) {
                (run, H_RUN)
            } else {
                (0, 0)
            };
            assert!(
                h0[masked0..].iter().all(|w| w.is_zero()),
                "W lane {lane}: h = 0 past its run"
            );
            out.extend(h0[..masked0].iter().map(|w| w.0));
            if lane & 1 == 1 {
                assert!(
                    h1[masked1..].iter().all(|w| w.is_zero()),
                    "W lane {lane}: h = 1 past its masks"
                );
                out.extend(h1[..masked1].iter().map(|w| w.0));
            }
        }
        // T: `μ` is the slot `(1,1)` word of an `a = 0` lane; a partner lane's four slots are masks.
        let t = whole(proved.tables.table.words(), m + 4);
        let xb = layout::kernel_bits(m);
        let short = mask_run(m);
        assert!(short < 1 << xb, "the toy circuit's T has short runs");
        for g in 0..32 {
            for a in 0..2 {
                let masked = if !layout::t_lane_masked(a, g) {
                    0
                } else if g < MASK_GROUPS {
                    1 << xb
                } else {
                    short
                };
                for f in if a == 0 { 3..4 } else { 0..4 } {
                    for x in 0..1usize << xb {
                        let word = t[kernel_index(m, f, a, g, x)];
                        if x < masked {
                            out.push(word.0);
                        } else {
                            assert!(
                                word.is_zero(),
                                "T: a mask outside M' (a {a}, group {g}, slot {f}, x'' {x})"
                            );
                        }
                    }
                }
            }
        }
        out
    }

    /// No keystream word serves twice: within a proof (the padding rows, `W`'s masks and `T`'s are disjoint streams
    /// of one ChaCha12 key) and across two proofs of one statement and witness with fresh seeds. And the key binds
    /// the seed, the statement and the witness: a seed used again for another witness gives another key.
    #[test]
    fn no_mask_or_padding_word_is_drawn_twice() {
        let mut rng = StdRng::seed_from_u64(0xFAB1E);
        let s = setup(&mut rng);
        let sd = seed(&mut rng);
        let first = Randomness::derive(&sd, &s.circuit, &s.commitment, &s.statement, &s.cells);
        let words = secret_words(&s, &first);
        assert!(words.len() > 500_000, "{} secret words", words.len());
        assert!(words.iter().all(|&w| w != 0), "a mask position left zero");
        let mut seen: HashSet<u64> = words.iter().copied().collect();
        assert_eq!(seen.len(), words.len(), "a keystream word used twice in one proof");

        let other = Randomness::derive(&seed(&mut rng), &s.circuit, &s.commitment, &s.statement, &s.cells);
        assert_ne!(other.key, first.key);
        let again = secret_words(&s, &other);
        assert_eq!(again.len(), words.len());
        seen.extend(again.iter().copied());
        assert_eq!(seen.len(), 2 * words.len(), "two proofs share a mask or padding word");

        // The seed used again: for another statement and witness, for one cell changed, against another index
        // commitment. (For the same inputs it gives the same key: the seed must be fresh, `prove` draws it.)
        let s2 = setup(&mut rng);
        let mut cells = s.cells.clone();
        cells[4 * s.circuit.used_rows - 1] += F64::ONE;
        let mut index = s.commitment;
        index.root[0] ^= 1;
        for key in [
            Randomness::derive(&sd, &s2.circuit, &s2.commitment, &s2.statement, &s2.cells).key,
            Randomness::derive(&sd, &s.circuit, &s.commitment, &s.statement, &cells).key,
            Randomness::derive(&sd, &s.circuit, &index, &s.statement, &s.cells).key,
        ] {
            assert_ne!(key, first.key);
        }
        assert_eq!(
            Randomness::derive(&sd, &s.circuit, &s.commitment, &s.statement, &s.cells).key,
            first.key
        );
    }

    /// The witness claim binds `(X, C, S)` through one quadratic in `t`, `ΔX + t ΔS + t² (ΔX + ΔC + ΔS)`: at a `t`
    /// known before the revealed values (the coins fixed) a wrong triple on its kernel leaves the very same claim,
    /// true on `W`. So the binding is the transcript's order and nothing else: with the real chain the forged triple
    /// moves `t` (and `r`), and the claim is false; every revealed scalar moves both, and `T`'s answer moves `s`.
    #[test]
    fn the_conics_kernel_is_closed_by_the_transcript_alone() {
        use crate::transcript::FIXED;
        let mut rng = StdRng::seed_from_u64(0xC091C);
        let st = setup(&mut rng);
        let log_rows = st.circuit.log_rows;
        let randomness = Randomness::derive(&seed(&mut rng), &st.circuit, &st.commitment, &st.statement, &st.cells);
        let prove = || st.prove_with(&randomness);
        let claims_of = |scalars: Vec<F192>| {
            verify(&st.commitment, &st.statement, &Proof { stream: scalars }, log_rows)
                .expect("a reduction")
                .1
        };
        // A wrong triple on the conic's kernel at `t`.
        let forge = |scalars: &[F192], t: F192, rng: &mut StdRng| {
            let (dx, dc) = (random_e(rng), random_e(rng));
            let t2 = t * t;
            let ds = ((F192::ONE + t2) * dx + t2 * dc) * (t + t2).inv();
            let mut forged = scalars.to_vec();
            for (k, delta) in [dx, dc, ds].into_iter().enumerate() {
                forged[stream::ROW_VALUES + k] += delta;
            }
            forged
        };

        // The coins fixed: the forged triple leaves the honest witness claim.
        let challenges: Vec<F192> = (0..4).map(|_| random_e(&mut rng)).collect();
        FIXED.with(|fixed| *fixed.borrow_mut() = Some(challenges.clone()));
        let proved = prove();
        let w = proved.tables.witness_words();
        let honest = claims_of(proved.proof.stream.clone()).witness;
        let forged = claims_of(forge(&proved.proof.stream, challenges[2], &mut rng)).witness;
        FIXED.with(|fixed| *fixed.borrow_mut() = None);
        assert_eq!(
            honest.point.last(),
            Some(&challenges[2]),
            "the witness point's last coordinate is t"
        );
        assert_eq!(opening::evaluate(&w, &honest.point), honest.value);
        assert_eq!(forged, honest, "at a known t the conic's claim does not see its kernel");

        // The real chain: t is drawn after X, C, S.
        let proved = prove();
        let w = proved.tables.witness_words();
        let honest = claims_of(proved.proof.stream.clone());
        assert_eq!(opening::evaluate(&w, &honest.witness.point), honest.witness.value);
        let t = *honest.witness.point.last().unwrap();
        let forged = claims_of(forge(&proved.proof.stream, t, &mut rng)).witness;
        assert_ne!(forged.point.last(), Some(&t), "t moves with X, C, S");
        assert_ne!(
            opening::evaluate(&w, &forged.point),
            forged.value,
            "the forged triple's claim is false"
        );
        for at in stream::ROW_VALUES..stream::LEN {
            let mut changed = proved.proof.stream.clone();
            changed[at] += F192::ONE;
            let other = claims_of(changed);
            assert_ne!(
                other.witness.point.last(),
                honest.witness.point.last(),
                "scalar {at}: t"
            );
            assert_ne!(other.wiring.point.last(), honest.wiring.point.last(), "scalar {at}: r");
            assert_eq!(
                other.wiring.point[0], honest.wiring.point[0],
                "scalar {at}: s is drawn before it"
            );
        }
        for at in [stream::WITNESS_OOD, stream::TABLE_OOD] {
            let mut changed = proved.proof.stream.clone();
            changed[at] += F192::ONE;
            assert_ne!(
                claims_of(changed).wiring.point[0],
                honest.wiring.point[0],
                "scalar {at}: s"
            );
        }
    }
}

/// v5p against the cheating prover ([`cheat`]: the errors absorbed into `h`, spilled into `B_1`, balanced) and against
/// violated assertions: on the toy circuit a gate, a pin, a copy and padding rows' gates broken, and on a circuit with
/// `assert_eq` (an input asserted equal to another, a free cell pinned to an input, outputs asserted constant) each
/// assertion broken, a free cell holding a non-bit value among them; every cheat leaves the witness and wiring claims
/// true and the copy claim false, as in v5z.
#[test]
fn plain_cheats_fail_the_copy_claim() {
    use super::prover::{TablesPlain, prove_plain};
    use cheat::Cheat;
    let mut rng = StdRng::seed_from_u64(0xAB5);
    let s = setup(&mut rng);
    let truth = |index: &Index, proved: &Proved<TablesPlain>| -> [bool; 3] {
        let c = &proved.claims;
        [
            (proved.tables.witness.words(), &c.witness),
            (index.wiring(), &c.wiring),
            (proved.tables.table.words(), &c.copy),
        ]
        .map(|(words, claim)| opening::evaluate(words, &claim.point) == claim.value)
    };
    let run = |circuit: &HalfCircuit, index: &Index, statement: &Statement, cells: &[F64], how: Cheat| {
        let commitment = index.commitment();
        let proved = cheat::with(how, || prove_plain(circuit, index, &commitment, statement, cells.to_vec()));
        truth(index, &proved)
    };
    const CHEATS: [Cheat; 3] = [Cheat::Absorb, Cheat::AbsorbSpill, Cheat::AbsorbBalance];
    for how in CHEATS {
        assert_eq!(run(&s.circuit, &s.index, &s.statement, &s.cells, how), [true; 3], "{how:?}: honest");
    }
    let sigma = &s.circuit.sigma;
    let cycle_of = |sigma: &[u32], start: usize| {
        let mut cycle = vec![start];
        let mut i = sigma[start] as usize;
        while i != start {
            cycle.push(i);
            i = sigma[i] as usize;
        }
        cycle
    };
    let some_row = PUBLIC_ROWS + 256 + 9000;
    let (r1, r2) = (s.circuit.used_rows + 1, s.circuit.used_rows + 2);
    type Tamper<'a> = &'a dyn Fn(&mut Vec<F64>);
    let cases: [(&str, Tamper); 6] = [
        ("gate", &|cells| cycle_of(sigma, 4 * some_row + 3).into_iter().for_each(|i| cells[i] += F64::ONE)),
        ("pin", &|cells| {
            cycle_of(sigma, anchor_cell(2)).into_iter().for_each(|i| cells[i] += F64::ONE);
            cells[pinned_cell(2)] += F64::ONE;
        }),
        ("copy", &|cells| cells[4 * some_row] += F64::ONE),
        ("copy only", &|cells| {
            cells[4 * some_row + 1] += F64::ONE;
            cells[4 * some_row + 3] += F64::ONE;
        }),
        ("two padding gates", &|cells| {
            cells[4 * r1 + 3] += F64::ONE;
            cells[4 * r2 + 3] += F64::ONE;
        }),
        ("padding K gate", &|cells| {
            cells[4 * r1] = F64(0x1234);
            cells[4 * r1 + 2] = F64(0x77);
            cells[4 * r1 + 3] = F64(5);
        }),
    ];
    for (name, tamper) in cases {
        let mut cells = s.cells.clone();
        tamper(&mut cells);
        for how in CHEATS {
            let got = run(&s.circuit, &s.index, &s.statement, &cells, how);
            assert_eq!(got, [true, true, false], "{name}, {how:?}");
        }
    }

    // A circuit with assertions: an input asserted equal to another, a free cell pinned to an input, an output
    // asserted to a constant.
    let mut b = Builder::new();
    let x: Vec<Src> = (0..320).map(|_| b.input()).collect();
    let extra = b.input();
    b.assert_eq(extra, x[0]);
    let free = b.cell();
    b.assert_eq(free, x[1]);
    let diff = b.xor(extra, x[0]);
    b.assert_eq(diff, Src::Zero);
    let nx = b.not(x[2]);
    let t = b.xor(x[2], nx);
    b.assert_eq(t, Src::One);
    let reader = b.xor(free, x[5]);
    let digest = b.h40(crate::statement::NODE_TAG, &[&x[..], &x[..]].concat());
    let circuit = b.finish(17, &public_words(&digest));
    let row = |s: Src| match s {
        Src::Row(r) => r as usize,
        _ => unreachable!(),
    };
    let xb: [u8; 40] = std::array::from_fn(|i| (i as u8).wrapping_mul(37) ^ 0x5b);
    let statement = toy_statement(&xb);
    let bits = crate::circuit::input_bits(&xb);
    let witness = |extra_bit: bool, free_val: F64| {
        let mut inputs = bits.clone();
        inputs.push(extra_bit);
        let outs = circuit.outputs(&inputs);
        let mut v: Vec<F64> = outs.iter().map(|&b| F64(b as u64)).collect();
        v[row(free)] = free_val;
        v[row(reader)] = free_val + v[row(x[5])];
        circuit.cells_from_outputs(v)
    };
    let half = HalfCircuit::of(&circuit);
    assert!(pole_condition_holds(&half.sigma));
    let index = Index::new(&half);
    let good = witness(bits[0], F64(bits[1] as u64));
    assert!((0..good.len()).all(|i| good[half.sigma[i] as usize] == good[i]), "copies hold");
    for how in [Cheat::Honest, Cheat::Absorb, Cheat::AbsorbSpill, Cheat::AbsorbBalance] {
        assert_eq!(run(&half, &index, &statement, &good, how), [true; 3], "assert circuit honest {how:?}");
    }
    let bad: [(&str, Vec<F64>); 3] = [
        ("extra != x0", witness(!bits[0], F64(bits[1] as u64))),
        ("free != x1", witness(bits[0], F64(bits[1] as u64 ^ 1))),
        ("free in K", witness(bits[0], F64(0xdead_beef))),
    ];
    for (name, cells) in &bad {
        for how in [Cheat::Honest, Cheat::Absorb, Cheat::AbsorbSpill, Cheat::AbsorbBalance] {
            // The honest prover may refuse cells that break the gate (a challenge the verifier rejects).
            let proving = std::panic::AssertUnwindSafe(|| run(&half, &index, &statement, cells, how));
            if let Ok(got) = std::panic::catch_unwind(proving) {
                assert_eq!(got, [true, true, false], "{name}, {how:?}");
            }
        }
    }
}
