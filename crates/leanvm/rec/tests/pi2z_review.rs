// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Review of the sumcheck π2 (p4, `docs/pi2z.md`): the verifier's pushes `P(ρ)` (`pi2z::verifier::pushes_at`, its
//! multilinear selectors) against the circuit's own pushes (`Circuit::pushes`, the univariate layout's assignment) at
//! every position of the synthetic circuits and at sampled positions (every pair's first and last rows, and random
//! ones) of the real circuits; and the block fold's line identity `P(0) + P(1) = Θ` at random points and random cells.

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::pi2::circuit::Circuit;
use leanvm_rec::pi2::synth;
use leanvm_rec::pi2::verifier::{Fold, Spec};
use leanvm_rec::pi2z::verifier::{ZSpec, block_cells, eq_table, kappa_at, pushes_at};
use leanvm_statement::field::E;
use leanvm_statement::scalar::{Scalar, powers};
use primitives::field::{F64, F192};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn e(&mut self) -> E {
        E::new(self.next(), self.next(), self.next())
    }
}

fn bits(x: usize, len: usize) -> Vec<E> {
    (0..len).map(|j| if x >> j & 1 == 1 { E::one() } else { E::zero() }).collect()
}

/// `pushes_at` at the cube point of position `i` against `Circuit::pushes`.
fn check_positions(circuit: &Circuit, w: &[F64], positions: &[usize]) {
    let z = ZSpec::of(circuit);
    let gamma = F192::new(0x1234_5678, 0x9abc_def0, 0x0fed_cba9);
    let gammas = powers(E::from(gamma), circuit.max_gamma() + 1);
    let pushes = circuit.pushes(w, gamma);
    let (m, r) = (circuit.log_n, circuit.log_row);
    let width = 1 << r;
    for &i in positions {
        let (k, y) = (i & (width - 1), i >> r);
        let rho_k = bits(k, r);
        let rho_y = bits(y, m - r);
        let eqk = eq_table(&rho_k);
        let v: Vec<E> = (0..width).map(|j| E::new(w[(y << r) + j].0, 0, 0)).collect();
        let rho: Vec<E> = [&rho_k[..], &rho_y[..]].concat();
        let got = pushes_at(&z, &eqk, &rho_y, &v, &gammas, None) + kappa_at(&z, &rho);
        assert_eq!(got, E::from(pushes[i]), "position {i} (role {k}, row {y})");
    }
}

/// `P(0) + P(1) = Θ` for the block fold's cells: `Θ`'s pushes at random cells `v` and a random point, against the
/// weighted pushes on the line through the two halves at `μ = 0, 1`.
fn check_block_line(circuit: &Circuit, trials: usize, rng: &mut Rng) {
    let z = ZSpec::of(circuit);
    let gammas = powers(rng.e(), circuit.max_gamma() + 1);
    let (m, r) = (circuit.log_n, circuit.log_row);
    let width = 1 << r;
    for _ in 0..trials {
        let rho_k: Vec<E> = (0..r).map(|_| rng.e()).collect();
        let rho_y: Vec<E> = (0..m - r).map(|_| rng.e()).collect();
        let rho: Vec<E> = [&rho_k[..], &rho_y[..]].concat();
        let eqk = eq_table(&rho_k);
        let v: Vec<E> = (0..width).map(|_| rng.e()).collect();
        let kappa = kappa_at(&z, &rho);
        let theta = pushes_at(&z, &eqk, &rho_y, &v, &gammas, None) + kappa;
        let w_at = (0..width).fold(E::zero(), |a, j| a + eqk[j] * v[j]);
        let mut sum = E::zero();
        let mut w_sum = E::zero();
        for mu in [E::zero(), E::one()] {
            let b: Vec<E> = (0..width / 2)
                .map(|j| (E::one() + mu) * v[j] + mu * v[j + width / 2])
                .collect();
            let (p, u, k) = block_cells(&b, mu);
            sum += pushes_at(&z, &eqk, &rho_y, &p, &gammas, Some((&u, k))) + k * kappa;
            w_sum += (0..width).fold(E::zero(), |a, j| a + eqk[j] * p[j]);
        }
        assert_eq!(sum, theta, "P_w(0) + P_w(1) = P(ρ)");
        assert_eq!(w_sum, w_at, "W_p(0) + W_p(1) = W(ρ)");
    }
}

#[test]
fn synthetic_pushes_at_every_position() {
    for (design, block) in [(synth::small_d16v(11), false), (synth::small_block(11), true)] {
        let built = synth::build(&design, 0x5eed);
        let n = built.circuit.n();
        check_positions(&built.circuit, &built.witness, &(0..n).collect::<Vec<_>>());
        // Random words: the identity of the polynomials, not of a witness.
        let mut rng = Rng(7);
        let w: Vec<F64> = (0..n).map(|_| F64(rng.next())).collect();
        check_positions(&built.circuit, &w, &(0..n).collect::<Vec<_>>());
        if block {
            let _ = Spec::of(&built.circuit).with_fold(&built.circuit, Fold::Block);
            check_block_line(&built.circuit, 64, &mut rng);
        }
    }
}

/// The real circuits (`PI2_VECTOR`, `PI2_ROWS` as `pi2z_real.rs`).
#[test]
#[ignore]
fn real_pushes_at_positions() {
    vectors::deep(|| {
        use leanvm_rec::circuit::compile::{Inputs, log_width_from_env, pi2};
        use leanvm_rec::pi2::adapt;
        use leanvm_statement::shapes::PROGRAM_IV;
        let name = std::env::var("PI2_VECTOR").unwrap_or_else(|_| "keccak8_rec4".into());
        let v = vectors::committed(&name);
        let roots = vectors::setup_roots(&v);
        let recorded1 =
            leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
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
        let circuit = adapt::adapt(&c.finished.circuit);
        let witness = adapt::witness(&c.finished.witness);
        drop(c);
        let spec = Spec::of(&circuit);
        let width = circuit.width();
        let mut positions = Vec::new();
        for p in &circuit.pairs {
            let last = p.first_row + (1 << p.log_rows) - 1;
            for y in [p.first_row, last] {
                positions.push((y << circuit.log_row) + p.role);
                // The row's other roles too (forwards next to the slot).
                positions.extend((0..width).map(|k| (y << circuit.log_row) + k));
            }
        }
        let mut rng = Rng(11);
        positions.extend((0..20_000).map(|_| (rng.next() % circuit.n() as u64) as usize));
        positions.sort_unstable();
        positions.dedup();
        println!(
            "2^{} positions, rows of {}, {} pairs: {} positions checked",
            circuit.log_n,
            width,
            circuit.pairs.len(),
            positions.len()
        );
        check_positions(&circuit, &witness, &positions);
        let w: Vec<F64> = (0..circuit.n()).map(|_| F64(rng.next())).collect();
        check_positions(&circuit, &w, &positions);
        if spec.fold == Fold::Block {
            check_block_line(&circuit, 16, &mut rng);
        }
        println!("the verifier's pushes are the circuit's at every position checked");
    });
}
