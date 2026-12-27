// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Review of p6 (the sumcheck π2 with one setup commitment, `docs/pi2z.md` §7): p6's circuit is not p4's (π1's `C1`
//! and `C2` hashed, `F`'s claim left to the contract: its point and value public data, bound by ports), so p4's
//! review of the verifier's pushes is repeated on it: `pi2z::verifier::pushes_at` against `Circuit::pushes` at every
//! pair's first and last rows, every port's position, and random positions, for the witness of the committed real
//! π1-rec4 proof and for random words; the setup's constants `κ` none (the sumcheck π2's last check adds `κ(ρ)`).
//!
//! `PI2_ROWS=32 cargo test --release -p leanvm_rec --test pi2z_one_setup_review -- --ignored --nocapture`

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::pi2::circuit::Circuit;
use leanvm_rec::pi2::circuit::Read;
use leanvm_rec::pi2z::verifier::{ZSpec, eq_table, kappa_at, pushes_at};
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
}

fn bits(x: usize, len: usize) -> Vec<E> {
    (0..len).map(|j| if x >> j & 1 == 1 { E::one() } else { E::zero() }).collect()
}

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

#[test]
#[ignore]
fn one_setup_pushes_at_positions() {
    vectors::deep(|| {
        use leanvm_rec::circuit::compile::{Inputs, log_width_from_env, pi2_with};
        use leanvm_rec::pi2::{adapt, one_setup};
        use leanvm_statement::shapes::PROGRAM_IV;
        let v = vectors::committed("keccak8_rec4");
        let roots = vectors::setup_roots(&v);
        let recorded1 =
            leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
        let stream1 = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
        let c = pi2_with(
            &recorded1,
            &Inputs {
                program_iv: PROGRAM_IV,
                public: v.public,
                stream: &stream1,
            },
            &one_setup::HASHED,
            log_width_from_env(),
        );
        assert_eq!(c.finished.circuit.hashed, [0u32, 1], "C1 and C2 hashed");
        let circuit = adapt::adapt(&c.finished.circuit);
        let witness = adapt::witness(&c.finished.witness);
        drop(c);
        assert!(circuit.kappa.iter().all(|&k| k == F64::ZERO), "no setup constants");
        assert!(ZSpec::of(&circuit).kappa.is_empty(), "κ none");
        let scalars = circuit.reads.iter().filter(|r| **r == Read::Scalar).count();
        let width = circuit.width();
        let mut positions = Vec::new();
        for p in &circuit.pairs {
            let last = p.first_row + (1 << p.log_rows) - 1;
            for y in [p.first_row, last] {
                positions.extend((0..width).map(|k| (y << circuit.log_row) + k));
            }
        }
        let ports: Vec<usize> = circuit.public.iter().map(|t| t.tag as usize).collect();
        for &t in ports.iter().filter(|&&t| t < circuit.n()) {
            let y = t >> circuit.log_row;
            positions.extend((0..width).map(|k| (y << circuit.log_row) + k));
        }
        let mut rng = Rng(13);
        positions.extend((0..20_000).map(|_| (rng.next() % circuit.n() as u64) as usize));
        positions.sort_unstable();
        positions.dedup();
        println!(
            "p6's circuit: 2^{} positions, rows of {}, {} pairs, {} ports ({} on the cube; {} scalar reads): {} positions checked",
            circuit.log_n,
            width,
            circuit.pairs.len(),
            ports.len(),
            ports.iter().filter(|&&t| t < circuit.n()).count(),
            scalars,
            positions.len()
        );
        check_positions(&circuit, &witness, &positions);
        let w: Vec<F64> = (0..circuit.n()).map(|_| F64(rng.next())).collect();
        check_positions(&circuit, &w, &positions);
        println!("the verifier's pushes are the circuit's at every position checked");
    });
}
