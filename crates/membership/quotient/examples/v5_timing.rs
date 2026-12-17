// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A timing prototype of `docs/membership/V5.md`'s prover (not the protocol: no transcript, random challenges, the
//! pins, the slack words and the `b` correction left out, all negligible): the real membership witness as two columns
//! over the half domain, the gate quotient, the copy argument's `h` and quotient `q`, `W` and `T` committed and opened
//! with `pcs_claim` as the real prover does. Checks on the way: `h` sums to zero (the copies hold), the gate quotient
//! divides exactly, `q` has degree `< 2n'`.
//!
//! `cargo run --release -p quotient --example v5_timing` (`LEANVM_NUM_THREADS=4` to time on four threads).

use std::time::Instant;

use pcs_claim::{Codeword, commit, open, open_batch};
use primitives::field::{F64, F192};
use primitives::test_rng::Rng;
use quotient::circuit::{membership, membership_inputs};
use quotient::domain::{beta_ext, point};
use quotient::ntt::{self, Ex8, Kx8};
use quotient::statement::{DEPTH, Secret};

#[global_allocator]
static ALLOCATOR: bench::Jemalloc = bench::Jemalloc;

/// `W_U(x)` for the subspace `U` spanned by `basis`: `W(x) = Π_{u ∈ U} (x + u)`, by `W_{i+1}(x) = W_i(x)(W_i(x) +
/// W_i(u_{i+1}))`.
fn vanishing(basis: &[F64], x: F64) -> F64 {
    let mut at_basis: Vec<F64> = basis.to_vec();
    let mut w = x;
    for i in 0..basis.len() {
        let c = at_basis[i];
        w = w * (w + c);
        for b in &mut at_basis[i + 1..] {
            *b = *b * (*b + c);
        }
    }
    w
}

fn limbs(len: usize) -> [Vec<F64>; 3] {
    std::array::from_fn(|_| vec![F64::ZERO; len])
}

fn main() {
    let threads = std::env::var("LEANVM_NUM_THREADS").unwrap_or_default();
    let mut rng = Rng::new(0x5EC);
    let circuit = membership();
    let n = 4usize << circuit.log_rows; // cells
    let m = n.trailing_zeros() as usize;
    let np = n / 2; // the half domain T' = span(β_0 .. β_{m-2})
    let gamma = point(np); // β_{m-1}: the ṽ-positions' labels y + γ
    let offset = beta_ext()[m]; // the quotients' coset: β_m + span(β_0 .. β_{m-1}), two halves of n'
    let half = |k: usize| offset + point(k * np);

    // The index (precomputed, as today's `Index` caches σ on the coset): the successors' labels.
    let relabel = |c: u32| (c as usize >> 1) | ((c as usize & 1) << (m - 1));
    let su_vals: Vec<F64> = parallel::map_collect(np, |j| point(relabel(circuit.sigma[2 * j])));
    let sv_vals: Vec<F64> = parallel::map_collect(np, |j| point(relabel(circuit.sigma[2 * j + 1])));
    let mut su_c = su_vals.clone();
    let mut sv_c = sv_vals.clone();
    ntt::coefficients(&mut su_c, F64::ZERO);
    ntt::coefficients(&mut sv_c, F64::ZERO);
    let index_words: Vec<F64> = su_c.iter().chain(&sv_c).copied().collect();
    let sigma_on: Vec<[Vec<F64>; 2]> = (0..2)
        .map(|k| {
            let (mut a, mut b) = (vec![F64::ZERO; np], vec![F64::ZERO; np]);
            ntt::values_from(&su_c, &mut a, half(k));
            ntt::values_from(&sv_c, &mut b, half(k));
            [a, b]
        })
        .collect();
    let index = commit(index_words, true);
    let t_basis: Vec<F64> = (0..m - 1).map(|b| beta_ext()[b]).collect();
    let r_basis: Vec<F64> = (1..m - 1).map(|b| beta_ext()[b]).collect();
    let z_t: [F64; 2] = std::array::from_fn(|k| vanishing(&t_basis, half(k)));
    // Z_{R'} on half k at an even or odd index (its kernel R' misses β_0 and β_{m-1} only).
    let z_r: [[F64; 2]; 2] = std::array::from_fn(|k| std::array::from_fn(|b| vanishing(&r_basis, half(k) + point(b))));

    let secret = Secret {
        x: std::array::from_fn(|_| rng.next_u64() as u8),
        siblings: std::array::from_fn::<_, DEPTH, _>(|_| std::array::from_fn(|_| rng.next_u64() as u8)),
        directions: rng.next_u64() as u32,
    };
    let cells = circuit.cells(&membership_inputs(&secret));
    let mut stages: Vec<(&'static str, f64)> = Vec::new();
    let lap = |name: &'static str, start: Instant, stages: &mut Vec<(&'static str, f64)>| {
        stages.push((name, start.elapsed().as_secs_f64()));
    };
    let total = Instant::now();

    // 1. The two columns over T' and their coefficients.
    let start = Instant::now();
    // W's words in place: ũ, ṽ, then ĝ's two digits.
    let u_vals: Vec<F64> = parallel::map_collect(np, |j| cells[2 * j]);
    let v_vals: Vec<F64> = parallel::map_collect(np, |j| cells[2 * j + 1]);
    // SAFETY: every word is written below (ũ, ṽ by their transforms, ĝ's digits by the coset's).
    let mut w_words = unsafe { pcs_claim::mapped_words(4 * np) };
    let (uv, g_all) = w_words.split_at_mut(2 * np);
    let (u_c, v_c) = uv.split_at_mut(np);
    ntt::coefficients_from_cols(&[&u_vals[..], &v_vals[..]], &mut [&mut *u_c, &mut *v_c], F64::ZERO);
    lap("columns", start, &mut stages);

    // 2. The gate quotient on the coset, then its coefficients (degree < 1.5 n').
    let start = Instant::now();
    let mut on: Vec<[Vec<F64>; 2]> = Vec::new();
    for k in 0..2 {
        let (mut uk, mut vk) = (vec![F64::ZERO; np], vec![F64::ZERO; np]);
        ntt::values_from_cols(&[&*u_c, &*v_c], &mut [uk.as_mut_slice(), vk.as_mut_slice()], half(k));
        let inv_r = [z_r[k][0].inv(), z_r[k][1].inv()];
        let g: Vec<F64> = parallel::map_collect(np, |i| {
            let (u0, u1, v0, v1) = (uk[i], uk[i ^ 1], vk[i], vk[i ^ 1]);
            (v0 + v1 + u1 + u0 * u1) * inv_r[i & 1]
        });
        g_all[k * np..(k + 1) * np].copy_from_slice(&g);
        on.push([uk, vk]);
    }
    ntt::coefficients(g_all, offset);
    let g_top_zero = g_all[3 * np / 2..].iter().all(|w| w.is_zero());
    lap("gate quotient", start, &mut stages);

    // 3. W = (ũ, ṽ, ĝ's two digits): 2^(m+1) words.
    let start = Instant::now();
    let w = commit(w_words, std::env::var("KEEP").is_ok());
    lap("W commit", start, &mut stages);

    // 4. h on T' (one inverse a point, of D_u D_v), its coefficients, and its sum (its top coefficient).
    // `(α + a)(α + b) = α^2 + α (a + b) + a b`: one product in `E` by `K`.
    let start = Instant::now();
    let alpha = F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
    let a2 = alpha * alpha;
    let (alpha8, a28, gamma8) = (Ex8::splat(alpha), Ex8::splat(a2), Kx8::splat(gamma));
    let points8 = Kx8::new(std::array::from_fn(point));
    // `(α + a)(α + b)` on eight lanes.
    let pair8 = move |a: Kx8, b: Kx8| a28 + alpha8.mul_k(a + b) + Ex8::from_k(a * b);
    // T's words in place: q's limb l (two digits) at slots 2l, 2l + 1; P's (here h's) at slot 8 + 2l.
    // SAFETY: q's six slots and P's three are written below; the seven others are cleared here, as the prover does.
    let mut t_words = unsafe { pcs_claim::mapped_words(16 * np) };
    for slot in [6, 7, 9, 11, 13, 14, 15] {
        parallel::chunks_mut(&mut t_words[slot * np..(slot + 1) * np], 1 << 16, |_, c| c.fill(F64::ZERO));
    }
    {
        let (qs, ps) = t_words.split_at_mut(8 * np);
        let mut h_slots = ps.chunks_exact_mut(2 * np).map(|c| &mut c[..np]);
        let (h0, h1, h2) = (h_slots.next().unwrap(), h_slots.next().unwrap(), h_slots.next().unwrap());
        let _ = qs;
        parallel::chunks_mut3(h0, h1, h2, 1 << 12, |chunk, h0, h1, h2| {
            // h = num / (D_u D_v), the denominators inverted by Montgomery's trick, one chain a lane.
            let base = chunk << 12;
            let steps = h0.len() / 8;
            let (mut dds, mut nums, mut prefix) =
                (Vec::with_capacity(steps), Vec::with_capacity(steps), Vec::with_capacity(steps));
            let mut acc = Ex8::splat(F192::ONE);
            for st in 0..steps {
                let i = base + 8 * st;
                let y = Kx8::splat(point(i)) + points8;
                let (su, sv) = (Kx8::load(&su_vals[i..]), Kx8::load(&sv_vals[i..]));
                let (u, v) = (Kx8::load(&u_vals[i..]), Kx8::load(&v_vals[i..]));
                let (du, dv) = (pair8(y, su), pair8(y + gamma8, sv));
                let dd = du * dv;
                nums.push(du.mul_k(v * (y + gamma8 + sv)) + dv.mul_k(u * (y + su)));
                prefix.push(acc);
                acc = acc * dd;
                dds.push(dd);
            }
            let last = acc.to_array().map(|x| x.inv());
            let mut inv = Ex8::from_limbs(std::array::from_fn(|l| {
                Kx8::new(std::array::from_fn(|j| F64([last[j].c0, last[j].c1, last[j].c2][l])))
            }));
            for st in (0..steps).rev() {
                let out = inv * prefix[st] * nums[st];
                inv = inv * dds[st];
                for (h, c) in [&mut h0[..], &mut h1[..], &mut h2[..]].into_iter().zip(out.limbs()) {
                    c.store_to(&mut h[8 * st..8 * st + 8]);
                }
            }
        });
        ntt::coefficients_cols(&mut [&mut *h0, &mut *h1, &mut *h2], F64::ZERO);
    }
    let h_at = |t: &[F64], l: usize| -> std::ops::Range<usize> { let s = (8 + 2 * l) * np; let _ = t; s..s + np };
    let h_sum_zero = (0..3).all(|l| t_words[h_at(&t_words, l)][np - 1].is_zero());
    lap("h", start, &mut stages);

    // 5. q on the coset (two halves), then its coefficients (degree < 2 n').
    let start = Instant::now();
    let (qs, ps) = t_words.split_at_mut(8 * np);
    let hcols: Vec<&[F64]> = ps.chunks_exact(2 * np).take(3).map(|c| &c[..np]).collect();
    let mut qcols: Vec<&mut [F64]> = qs.chunks_exact_mut(2 * np).take(3).collect();
    for k in 0..2 {
        let mut hk = limbs(np);
        {
            let [a, b, c] = &mut hk;
            ntt::values_from_cols(&hcols, &mut [a.as_mut_slice(), b.as_mut_slice(), c.as_mut_slice()], half(k));
        }
        let ([uk, vk], [suk, svk]) = (&on[k], &sigma_on[k]);
        let inv_z = Kx8::splat(z_t[k].inv());
        let start_k = half(k);
        let base = k * np;
        let [q0, q1, q2] = &mut qcols[..] else { unreachable!() };
        ntt::fill_limbs8(
            [&mut q0[base..base + np], &mut q1[base..base + np], &mut q2[base..base + np]],
            |j| {
                let i = 8 * j;
                let y = Kx8::splat(start_k + point(i)) + points8;
                let (su, sv) = (Kx8::load(&suk[i..]), Kx8::load(&svk[i..]));
                let (du, dv) = (pair8(y, su), pair8(y + gamma8, sv));
                let hv = Ex8::from_limbs([Kx8::load(&hk[0][i..]), Kx8::load(&hk[1][i..]), Kx8::load(&hk[2][i..])]);
                let rhs = hv * (du * dv)
                    + dv.mul_k(Kx8::load(&uk[i..]) * (y + su))
                    + du.mul_k(Kx8::load(&vk[i..]) * (y + gamma8 + sv));
                rhs.mul_k(inv_z)
            },
        );
    }
    {
        let [q0, q1, q2] = &mut qcols[..] else { unreachable!() };
        ntt::coefficients_cols(&mut [&mut **q0, &mut **q1, &mut **q2], offset);
    }
    let q_degree_ok = qcols.iter().all(|q| q[2 * np - 1].is_zero());
    drop((qcols, hcols));
    lap("q", start, &mut stages);

    // 6. T = (q's two digits, P's first) x three limbs, the fourth limb zero: 2^(m+3) words, 40 lanes nonzero.
    let start = Instant::now();
    let t = commit(t_words, std::env::var("KEEP").is_ok());
    lap("T commit", start, &mut stages);

    // 7. The openings: W twice (batched), T once, the index once.
    let random_point = |rng: &mut Rng, vars: usize| -> Vec<F192> {
        (0..vars).map(|_| F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64())).collect()
    };
    let keep = if std::env::var("KEEP").is_ok() { Codeword::Free } else { Codeword::Free };
    let start = Instant::now();
    let (pw1, pw2) = (random_point(&mut rng, w.n), random_point(&mut rng, w.n));
    let w_claims = [w.claim_at(pw1), w.claim_at(pw2)];
    let w_proofs = open_batch(w.words(), &w, &w_claims, keep);
    lap("W openings", start, &mut stages);
    let start = Instant::now();
    let t_claim = t.claim_at(random_point(&mut rng, t.n));
    let t_proof = open(t.words(), &t, &t_claim, keep);
    lap("T opening", start, &mut stages);
    let start = Instant::now();
    let i_claim = index.claim_at(random_point(&mut rng, index.n));
    let i_proof = open(index.words(), &index, &i_claim, Codeword::Keep);
    lap("index opening", start, &mut stages);
    let total = total.elapsed().as_secs_f64();

    for (claim, proof) in w_claims.iter().zip(&w_proofs).chain([(&t_claim, &t_proof), (&i_claim, &i_proof)]) {
        assert!(pcs_claim::verify_claim(claim, &pcs_claim::wire_proof(proof)).is_ok(), "an opening verifies");
    }
    println!("v5 prover prototype, n = 2^{m} cells, threads {threads}:");
    for (name, secs) in &stages {
        println!("  {name:<14} {secs:>7.3} s");
    }
    println!("  {:<14} {total:>7.3} s (the witness's cells, as today's bench, not included)", "total");
    println!(
        "  checks: h sums to zero {h_sum_zero}, gate quotient exact {g_top_zero}, q of degree < 2n' {q_degree_ok}; W 2^{}, T 2^{}",
        w.n, t.n
    );
}
