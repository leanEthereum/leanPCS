// Part of this repository. The kernels (the columns, `h` by Montgomery's trick on eight lanes, `q` on the coset's
// halves) are those of `examples/v5_timing.rs`. MIT OR Apache-2.0; see AGENTS.md.
//! v5z's prover (`docs/membership/V5Z.md` §2).
//!
//! 1. The cells, the padding rows filled ([`Randomness::padding`]), as two columns `ũ`, `ṽ` over `T'`; their
//!    coefficients `W`'s data, laid out masked ([`layout::masked_witness`], `2^(m+2)` words) and committed.
//! 2. `α`; `h = (ũ S_u D_v + ṽ S_v D_u) / (D_u D_v)` on `T'` (one inverse a point, Montgomery's trick), its
//!    coefficients.
//! 3. `q` on the quotient's coset's two halves (the identity of [`super`], the gate and the pins with `Y^3`), its
//!    coefficients (degree `< 2n'`); the `b` correction (`V5.md` §2): `b = q_{n'} / ((D_u D_v)_{n'} + c_u c_v)`,
//!    `q += b D_u D_v` from the index's `E_k`, so `q = A_0 + ζ A_1` (`ζ = Z' y`, `A_1 = Q_h / y`), and `P = y h + ζ b`
//!    (`B_0 = y h`, `B_1 = b`).
//! 4. `T` in the kernel layout with partner lanes ([`layout::kernel_table`], `2^(m+4)` words), committed.
//! 5. `s`; `X, C, Y, V = ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1)`, `next_u, next_v = σ_u(s), σ_v(s)`; `c_0, c_23, r`.

use primitives::field::{F64, F192};

use super::circuit::{HalfCircuit, pin_interpolant, rows_vanishing};
use super::index::{Index, coset, half_offset};
use super::layout::{self, STREAM_PADDING, TData, random_fill};
use super::verifier::{Claims, Commitments, label, verify};
use crate::circuit::anchor_values;
use crate::domain::{chain, point};
use crate::ntt::{self, Ex8, Kx8};
use crate::opening::{self, Commitment, Committed};
use crate::protocol::{add_mixed, cells_digest, div_x, evaluate_interleaved, fresh_seed, mul_x};
use crate::statement::Statement;
use crate::transcript::{Proof, ProverChain};

/// A proof's secret randomness: the padding rows' cells, and the key the masks are drawn from (ChaCha12, a CSPRNG:
/// [`layout`]). Fresh per proof, secret, never reused.
#[derive(Clone)]
pub struct Randomness {
    /// The padding rows' cells `(X, Y, C, V)`, from row `used_rows` on: `X, C, Y` uniform, `V = Y + C + X C`.
    pub padding: Vec<[F64; 4]>,
    /// The masks' key.
    pub key: [u8; 32],
}

const KDF_KEY: &[u8] = b"membership-v5z-kdf-key";

impl Randomness {
    /// The randomness of a proof from its 32-byte `seed`: a key `Keccak-256(tag ‖ seed ‖ label ‖ cells' digest)`
    /// (the label binds the index commitment and the statement), from which ChaCha12 draws the padding rows
    /// (stream [`STREAM_PADDING`]) and the masks. A seed reused for another witness or statement gives unrelated
    /// randomness; it must still be fresh and secret ([`prove`] draws it from the operating system).
    pub fn derive(
        seed: &[u8; 32],
        circuit: &HalfCircuit,
        index: &Commitment,
        statement: &Statement,
        cells: &[F64],
    ) -> Self {
        let key = primitives::hash::hash(&[KDF_KEY, seed, &label(index, statement), &cells_digest(cells)].concat());
        let rows = circuit.padding_rows().len();
        let mut words = vec![F64::ZERO; 3 * rows];
        random_fill(&key, STREAM_PADDING, &mut words);
        let padding = words
            .as_chunks::<3>()
            .0
            .iter()
            .map(|&[x, y, c]| [x, y, c, y + c + x * c])
            .collect();
        Self { padding, key }
    }
}

/// The two tables a proof commits.
pub struct Tables {
    pub witness: Committed,
    pub table: Committed,
}

/// A proof and what the prover keeps to open its claims.
pub struct Proved {
    pub proof: Proof,
    pub commitments: Commitments,
    pub claims: Claims,
    pub tables: Tables,
}

/// Prove `statement` from a witness's `cells` (today's [`crate::circuit::Circuit::cells`]; the padding rows'
/// overwritten), with a fresh seed from the operating system.
pub fn prove(
    circuit: &HalfCircuit,
    index: &Index,
    commitment: &Commitment,
    statement: &Statement,
    cells: &[F64],
) -> Proved {
    prove_with_seed(circuit, index, commitment, statement, cells, &fresh_seed())
}

/// [`prove`] with its seed given (tests and benchmarks).
pub fn prove_with_seed(
    circuit: &HalfCircuit,
    index: &Index,
    commitment: &Commitment,
    statement: &Statement,
    cells: &[F64],
    seed: &[u8; 32],
) -> Proved {
    let randomness =
        tracing::info_span!("randomness").in_scope(|| Randomness::derive(seed, circuit, commitment, statement, cells));
    prove_with_randomness(circuit, index, commitment, statement, cells, &randomness)
}

/// The tests' cheating prover's hooks ([`super::tests`]): here, nothing.
#[cfg(not(test))]
mod cheat {
    use primitives::field::{F64, F192};

    use super::{Index, Statement};

    #[inline(always)]
    pub(super) fn absorb(_: &Index, _: &Statement, _: &[F64], _: &[F64], _: F192, _: [&mut [F64]; 3]) {}

    #[inline(always)]
    pub(super) fn spill(_: [F64; 3]) -> [F64; 3] {
        [F64::ZERO; 3]
    }
}
#[cfg(test)]
use super::tests::cheat;

/// Whether the prover keeps `W`'s and `T`'s codewords from their commitments for their openings (which then do not
/// re-encode: about 0.3 s less at `2^22` rows on four threads, `T`'s codeword `2^29` words, 4 GiB, more memory). On,
/// but for `V5Z_KEEP_CODEWORDS=0`. The proofs are the same either way.
pub fn keep_codewords() -> bool {
    std::env::var("V5Z_KEEP_CODEWORDS").map_or(true, |v| v != "0")
}

/// `(c_0 + c_1 Y + c_2 Y^2)(1 + Y)`, the product by `Y^3`, limbwise.
#[inline(always)]
fn times_y3(e: Ex8) -> Ex8 {
    let [c0, c1, c2] = e.limbs();
    Ex8::from_limbs([c0 + c2, c0 + c1 + c2, c1 + c2])
}

/// [`prove`] with its randomness given. Panics on a challenge the verifier rejects.
pub(crate) fn prove_with_randomness(
    circuit: &HalfCircuit,
    index: &Index,
    commitment: &Commitment,
    statement: &Statement,
    cells: &[F64],
    randomness: &Randomness,
) -> Proved {
    let n = circuit.cells();
    assert_eq!(cells.len(), n);
    assert!(super::supported(circuit.log_rows), "2^{} rows", circuit.log_rows);
    assert_eq!(randomness.padding.len(), circuit.padding_rows().len());
    let m = n.trailing_zeros() as usize;
    let h_bits = m - 1;
    let np = n / 2;
    let gamma = point(np);
    let offset = coset(m);
    let half = |k: usize| half_offset(m, k);
    let key = &randomness.key;
    let mut ps = ProverChain::new(&label(commitment, statement));

    // 1. The columns over T', the padding rows filled: row r's X, Y, C, V are ũ[2r], ṽ[2r], ũ[2r + 1], ṽ[2r + 1].
    let span = tracing::info_span!("W").entered();
    let mut u_vals: Vec<F64> = parallel::map_collect(np, |j| cells[2 * j]);
    let mut v_vals: Vec<F64> = parallel::map_collect(np, |j| cells[2 * j + 1]);
    let first = circuit.used_rows;
    for (k, &[x, y, c, v]) in randomness.padding.iter().enumerate() {
        let j = 2 * (first + k);
        (u_vals[j], v_vals[j], u_vals[j + 1], v_vals[j + 1]) = (x, y, c, v);
    }
    // SAFETY: written whole by the transform.
    let mut w_data = unsafe { pcs_claim::mapped_words(n) };
    {
        let (uc, vc) = w_data.split_at_mut(np);
        ntt::coefficients_from_cols(&[&u_vals[..], &v_vals[..]], &mut [uc, vc], F64::ZERO);
    }
    let w_words = tracing::info_span!("W layout").in_scope(|| layout::masked_witness(&w_data, key));
    let witness = tracing::info_span!("W commit").in_scope(|| opening::commit(w_words, keep_codewords()));
    ps.send_root(&witness.root);
    ps.send(witness.ood);
    drop(span);
    let alpha = ps.sample();

    // 2. h on T', then its coefficients.
    let span = tracing::info_span!("h").entered();
    let a2 = alpha * alpha;
    let (alpha8, a28, gamma8) = (Ex8::splat(alpha), Ex8::splat(a2), Kx8::splat(gamma));
    let points8 = Kx8::new(std::array::from_fn(point));
    let pair8 = move |a: Kx8, b: Kx8| a28 + alpha8.mul_k(a + b) + Ex8::from_k(a * b);
    let mut hc: [Vec<F64>; 3] = std::array::from_fn(|_| unsafe { pcs_claim::mapped_words(np) });
    {
        let (su_vals, sv_vals) = (&index.su_vals, &index.sv_vals);
        let [h0, h1, h2] = &mut hc;
        parallel::chunks_mut3(h0, h1, h2, 1 << 12, |chunk, h0, h1, h2| {
            let base = chunk << 12;
            let steps = h0.len() / 8;
            let (mut dds, mut nums, mut prefix) = (
                Vec::with_capacity(steps),
                Vec::with_capacity(steps),
                Vec::with_capacity(steps),
            );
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
    }
    {
        let [h0, h1, h2] = &mut hc;
        cheat::absorb(
            index,
            statement,
            &u_vals,
            &v_vals,
            alpha,
            [&mut h0[..], &mut h1[..], &mut h2[..]],
        );
        ntt::coefficients_cols(&mut [&mut h0[..], &mut h1[..], &mut h2[..]], F64::ZERO);
    }
    drop((u_vals, v_vals));
    drop(span);

    // 3. q on the coset's two halves: (h D_u D_v + ũ S_u D_v + ṽ S_v D_u + Y^3 [ρ (ũ + v) D_v + Z_{R'+1} G]) / Z'.
    let span = tracing::info_span!("q").entered();
    let tau = rows_vanishing(h_bits);
    let interpolant = pin_interpolant(&anchor_values(&statement.words()));
    let mut qc: [Vec<F64>; 3] = std::array::from_fn(|_| unsafe { pcs_claim::mapped_words(n) });
    for k in 0..2 {
        let at = half(k);
        let ([uk, vk], [h0, h1, h2]) = {
            let (mut uk, mut vk) = (unsafe { pcs_claim::mapped_words(np) }, unsafe {
                pcs_claim::mapped_words(np)
            });
            ntt::values_from_cols(&[&w_data[..np], &w_data[np..]], &mut [&mut uk[..], &mut vk[..]], at);
            let mut hk: [Vec<F64>; 3] = std::array::from_fn(|_| unsafe { pcs_claim::mapped_words(np) });
            {
                let [a, b, c] = &mut hk;
                ntt::values_from_cols(
                    &[&hc[0][..], &hc[1][..], &hc[2][..]],
                    &mut [&mut a[..], &mut b[..], &mut c[..]],
                    at,
                );
            }
            ([uk, vk], hk)
        };
        let [suk, svk] = &index.sigma_on[k];
        let rho = &index.pin_weight[k * np..(k + 1) * np];
        let chain_at = chain(at, m);
        let inv_z = Kx8::splat(chain_at[h_bits].inv());
        // Z_{R'}(x + 1) at x = at + point(i): Z_{R'}(at) + (1 + (i & 1)) τ_0.
        let z_at: F64 = chain_at.iter().zip(&tau).fold(F64::ZERO, |acc, (&w, &t)| acc + t * w);
        let zr1 = Kx8::new(std::array::from_fn(|l| if l & 1 == 0 { z_at + tau[0] } else { z_at }));
        let [q0, q1, q2] = &mut qc;
        let range = k * np..(k + 1) * np;
        ntt::fill_limbs8([&mut q0[range.clone()], &mut q1[range.clone()], &mut q2[range]], |j| {
            let i = 8 * j;
            let y = Kx8::splat(at + point(i)) + points8;
            let (su, sv) = (Kx8::load(&suk[i..]), Kx8::load(&svk[i..]));
            let (u, v) = (Kx8::load(&uk[i..]), Kx8::load(&vk[i..]));
            let (du, dv) = (pair8(y, su), pair8(y + gamma8, sv));
            let hv = Ex8::from_limbs([Kx8::load(&h0[i..]), Kx8::load(&h1[i..]), Kx8::load(&h2[i..])]);
            let copy = hv * (du * dv) + dv.mul_k(u * (y + su)) + du.mul_k(v * (y + gamma8 + sv));
            let pv = interpolant
                .iter()
                .rev()
                .fold(Kx8::splat(F64::ZERO), |acc, &c| acc * y + Kx8::splat(c));
            let pin = Kx8::load(&rho[i..]) * (u + pv);
            let (u1, v1) = (u.xor_lanes(1), v.xor_lanes(1));
            let g = v + v1 + u1 + u * u1;
            let extra = dv.mul_k(pin) + Ex8::from_k(zr1 * g);
            (copy + times_y3(extra)).mul_k(inv_z)
        });
    }
    {
        let [q0, q1, q2] = &mut qc;
        ntt::coefficients_cols(&mut [&mut q0[..], &mut q1[..], &mut q2[..]], offset);
    }
    drop(span);

    // The b correction: q_{n'} + q_{2n'} + b ((D_u D_v)_{n'} + c_u c_v) = 0 (q_{2n'} = 0 before it).
    let span = tracing::info_span!("b").entered();
    let target = F192::new(qc[0][np].0, qc[1][np].0, qc[2][np].0);
    let [d0, d1, d2] = index.b_denominator();
    let denominator = F192::from(d0) + alpha.mul_base(d1) + a2.mul_base(d2);
    assert!(
        !denominator.is_zero(),
        "a challenge to reject: the b correction's denominator vanishes"
    );
    let b = target * denominator.inv();
    let powers = [b, b * alpha, b * a2, b * a2 * alpha, b * a2 * a2];
    {
        let mut halves = qc.iter_mut().map(|c| c.split_at_mut(np));
        let [(l0, h0), (l1, h1), (l2, h2)] = std::array::from_fn(|_| halves.next().expect("three limbs"));
        let e = &index.e;
        add_mixed(
            [&mut *l0, &mut *l1, &mut *l2],
            &[
                (powers[0], &e[0][..np]),
                (powers[1], &e[1][..np]),
                (powers[2], &e[2][..np]),
                (powers[3], &index.e3),
            ],
        );
        add_mixed(
            [&mut *h0, &mut *h1, &mut *h2],
            &[
                (powers[0], &e[0][np..]),
                (powers[1], &e[1][np..]),
                (powers[2], &e[2][np..]),
            ],
        );
        for (l, c) in [&mut *l0, &mut *l1, &mut *l2]
            .into_iter()
            .zip([powers[4].c0, powers[4].c1, powers[4].c2])
        {
            l[0] += F64(c);
        }
    }
    // q's coefficient 2n' and A_1 = Q_h / y: Q_h = (q[n'..] with q_{2n'} added at 0) + q_{2n'} Z', Z'/y = Σ_{j<n'} X_j.
    let q_top = b.mul_base(index.top);
    let top_limbs = [F64(q_top.c0), F64(q_top.c1), F64(q_top.c2)];
    {
        let mut scratch = unsafe { pcs_claim::mapped_words(np) };
        for (column, &lc) in qc.iter_mut().zip(&top_limbs) {
            let high = &mut column[np..];
            high[0] += lc;
            let remainder = div_x(high, &mut scratch);
            assert!(remainder.is_zero(), "b zeroes q's coefficient n'");
            parallel::chunks_mut_zip(high, &scratch, 1 << 16, |_, a, s| {
                for (a, &s) in a.iter_mut().zip(s) {
                    *a = s + lc;
                }
            });
        }
    }
    // P = y h + ζ b: B_0 = y h (its coefficient n' is h's top one, zero when Σ_{T'} h is), B_1 = b.
    let mut overflow = [F64::ZERO; 3];
    let pc: [Vec<F64>; 3] = std::array::from_fn(|l| {
        let mut out = unsafe { pcs_claim::mapped_words(np) };
        overflow[l] = mul_x(&hc[l], &mut out);
        out
    });
    drop(hc);
    let spill = cheat::spill(overflow);
    let b1 = [F64(b.c0) + spill[0], F64(b.c1) + spill[1], F64(b.c2) + spill[2]];
    drop(span);

    // 4. T in the kernel layout with partner lanes, committed.
    let span = tracing::info_span!("T").entered();
    let t_words = tracing::info_span!("T layout").in_scope(|| {
        layout::kernel_table(
            m,
            &TData {
                q: [&qc[0][..], &qc[1][..], &qc[2][..]],
                p: [&pc[0][..], &pc[1][..], &pc[2][..]],
                b1,
            },
            key,
        )
    });
    drop((qc, pc));
    let table = tracing::info_span!("T commit").in_scope(|| opening::commit(t_words, keep_codewords()));
    ps.send_root(&table.root);
    ps.send(table.ood);
    drop(span);

    // 5. s and the revealed values.
    let s = ps.sample();
    let digits: Vec<F192> = std::iter::successors(Some(s), |&w| Some(w * w + w))
        .take(h_bits)
        .collect();
    let pair = |coeffs: &[F64]| {
        let ab = evaluate_interleaved(coeffs, 2, &digits[1..]);
        (ab[0] + s * ab[1], ab[0] + (s + F192::ONE) * ab[1])
    };
    let (x, c) = pair(&w_data[..np]);
    let (y, v) = pair(&w_data[np..]);
    let next_u = evaluate_interleaved(&index.su_c, 1, &digits)[0];
    let next_v = evaluate_interleaved(&index.sv_c, 1, &digits)[0];
    [x, c, y, v, next_u, next_v].into_iter().for_each(|e| ps.send(e));
    for _ in 0..3 {
        ps.sample();
    }

    let proof = ps.into_proof();
    let (commitments, claims) = verify(commitment, statement, &proof, circuit.log_rows).expect("a challenge to reject");
    Proved {
        proof,
        commitments,
        claims,
        tables: Tables { witness, table },
    }
}
