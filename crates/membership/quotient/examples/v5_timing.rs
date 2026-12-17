// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A timing prototype of `docs/membership/V5.md`'s prover (not the protocol: no transcript, random challenges, the
//! pins, the slack words and the `b` correction left out, all negligible): the real membership witness as two columns
//! over the half domain, the gate quotient, the copy argument's `h` and quotient `q`, `W` and `T` committed and opened
//! with `pcs_claim` as the real prover does. Checks on the way: `h` sums to zero (the copies hold), the gate quotient
//! divides exactly, `q` has degree `< 2n'`.
//!
//! `cargo run --release -p quotient --example v5_timing` (`LEANVM_NUM_THREADS=4` to time on four threads).
//!
//! `MASK` selects zero knowledge over plain WHIR (`docs/membership/V5.md` §6): `none` (v5 as designed, `ĝ` in `W`);
//! `m2` and `m3` fold the gate into `q` (`W = (ũ, ṽ)`, one claim) and commit `W` in `docs/ZK_PLAIN_WHIR.md`'s masked
//! layout (`2^26`); `m2` commits `T` in the limb-kernel layout with partner lanes (`2^28`), `m3` in v5's own (`2^27`),
//! its masks the padding rows' random cycles (no table space); `m4` as `m3` with the limb kernel on `T`'s limb lanes
//! (v5's layout: the limbs are lane bits), limb 3 uniform. `m5` is v5z (`docs/membership/V5Z.md`): the gate merged
//! into `q` with the fixed `Y^3`, `T` (`2^28`) in the kernel layout with partner lanes, `q`'s and `h`'s coefficients
//! transformed in place in it ([`ntt::coefficients_blocks`]: no scatter pass), its masks sparse (every `x''` in lane
//! groups 0..3, `x'' < 2^11` in the others), its zero runs never written (fresh pages). The masks are ChaCha8 words.

use std::time::Instant;

use pcs_claim::{Codeword, Commitment, Committed, commit, commit_words, evaluate_lanes, open, open_batch};
use primitives::field::{F64, F192};
use primitives::test_rng::Rng;
use quotient::circuit::{membership, membership_inputs};
use quotient::domain::{beta_ext, point};
use quotient::ntt::{self, Blocks, Ex8, Kx8};
use quotient::statement::{DEPTH, Secret};
use rand_chacha::ChaCha8Rng;
use rand_chacha::rand_core::{RngCore, SeedableRng};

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

/// Uniform words into `out`, from the stream `stream` of the key `seed`.
fn random_fill(seed: [u8; 32], stream: u64, out: &mut [F64]) {
    let mut rng = ChaCha8Rng::from_seed(seed);
    rng.set_stream(stream);
    // SAFETY: `F64` is `repr(transparent)` over `u64`; every bit pattern is a word.
    let bytes = unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr().cast::<u8>(), out.len() * 8) };
    rng.fill_bytes(bytes);
}

fn limbs(len: usize) -> [Vec<F64>; 3] {
    std::array::from_fn(|_| vec![F64::ZERO; len])
}

/// Fresh anonymous memory, transparent huge pages, zero until written: `m5`'s `T`, whose zero runs (most of the
/// partner lanes) are never written, so neither cleared nor copied; reading them maps the zero page.
struct Fresh {
    map: *mut libc::c_void,
    bytes: usize,
    words: *mut F64,
    len: usize,
}

impl Fresh {
    fn new(len: usize) -> Self {
        const HUGE: usize = 2 << 20;
        let bytes = len * 8 + HUGE;
        // SAFETY: a new private anonymous mapping; its pages are zero.
        let map = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                bytes,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                -1,
                0,
            )
        };
        assert_ne!(map, libc::MAP_FAILED, "mmap");
        let aligned = (map as usize).next_multiple_of(HUGE);
        // SAFETY: inside the mapping (a hint: its failure changes no value).
        #[cfg(target_os = "linux")]
        unsafe {
            libc::madvise(aligned as *mut libc::c_void, len * 8, libc::MADV_HUGEPAGE)
        };
        Self { map, bytes, words: aligned as *mut F64, len }
    }

    fn words(&self) -> &[F64] {
        // SAFETY: `len` words of the mapping, zero or written.
        unsafe { std::slice::from_raw_parts(self.words, self.len) }
    }
}

impl Drop for Fresh {
    fn drop(&mut self) {
        // SAFETY: the mapping `new` made.
        unsafe { libc::munmap(self.map, self.bytes) };
    }
}

/// `T` committed: by `commit` (its words moved in), or `m5`'s fresh table.
enum TTable {
    Words(Committed),
    Fresh(Fresh, Commitment),
}

impl TTable {
    fn words(&self) -> &[F64] {
        match self {
            TTable::Words(c) => c.words(),
            TTable::Fresh(f, _) => f.words(),
        }
    }

    fn commitment(&self) -> &Commitment {
        match self {
            TTable::Words(c) => c,
            TTable::Fresh(_, c) => c,
        }
    }
}

/// `m5`'s `T` (`2^28` words, `d = 22`): runs of `2^20` words (`x''`, the coefficient's bits 0..19), at slot `f + 4 a`
/// (`f` the limb bits 20, 21; `a` bit 22) of lane group `g` (bits 23..27: the coefficient's bits 20..22, the digit,
/// the kind). Word offset of the run.
const RUN: usize = 1 << 20;
fn run_at(f: usize, a: usize, g: usize) -> usize {
    (f | (a << 2) | (g << 3)) * RUN
}
/// The slot `f` (limb bit 0 read `Y^2`, limb bit 1 read `Y`) of limb `l` of `c_0 + c_1 Y + c_2 Y^2`.
const LIMB_SLOT: [usize; 3] = [0, 2, 1];
/// `len` words of the run of `(f, a, g)` from its word `from`, in the table at address `base`.
///
/// # Safety
/// The table holds `2^28` words at `base` and outlives the slice, which no other live borrow overlaps.
unsafe fn run_slice<'a>(base: usize, f: usize, a: usize, g: usize, from: usize, len: usize) -> &'a mut [F64] {
    assert!(from + len <= RUN);
    // SAFETY: the caller's.
    unsafe { std::slice::from_raw_parts_mut((base as *mut F64).add(run_at(f, a, g) + from), len) }
}
/// Lane groups 0..3 masked at every `x''`; the others at `x'' < SPARSE`.
const DENSE_GROUPS: usize = 4;
const SPARSE: usize = 1 << 11;

fn main() {
    if std::env::var("TRACE").is_ok() {
        bench::init_tracing(); // the PCS's spans, a tree at exit (a diagnostic: not for the timings)
    }
    let threads = std::env::var("LEANVM_NUM_THREADS").unwrap_or_default();
    let mode = std::env::var("MASK").unwrap_or_else(|_| "none".into());
    assert!(["none", "m2", "m3", "m4", "m5"].contains(&mode.as_str()), "MASK = none | m2 | m3 | m4 | m5");
    let masked = mode != "none";
    let v5z = mode == "m5";
    let keep_t = std::env::var("KEEP").is_ok();
    // Time spent on checks, left out of the total.
    let mut check_secs = 0.0;
    let seed: [u8; 32] = rand::random();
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
    let mut w_words = unsafe { pcs_claim::mapped_words(if masked { 2 * np } else { 4 * np }) };
    let (uv, g_all) = w_words.split_at_mut(2 * np);
    let (u_c, v_c) = uv.split_at_mut(np);
    ntt::coefficients_from_cols(&[&u_vals[..], &v_vals[..]], &mut [&mut *u_c, &mut *v_c], F64::ZERO);
    lap("columns", start, &mut stages);

    // 2. The gate quotient on the coset, then its coefficients (degree < 1.5 n').
    let start = Instant::now();
    let mut on: Vec<[Vec<F64>; 2]> = Vec::new();
    // Masked modes: `G(y) Z_{R'}(y + 1)` on the coset, `q`'s gate term (it vanishes on `T'` iff the gates hold).
    let mut gz: Vec<Vec<F64>> = Vec::new();
    for k in 0..2 {
        let (mut uk, mut vk) = (vec![F64::ZERO; np], vec![F64::ZERO; np]);
        ntt::values_from_cols(&[&*u_c, &*v_c], &mut [uk.as_mut_slice(), vk.as_mut_slice()], half(k));
        if masked {
            let zr = z_r[k];
            gz.push(parallel::map_collect(np, |i| {
                let (u0, u1, v0, v1) = (uk[i], uk[i ^ 1], vk[i], vk[i ^ 1]);
                (v0 + v1 + u1 + u0 * u1) * zr[(i & 1) ^ 1]
            }));
        } else {
            let inv_r = [z_r[k][0].inv(), z_r[k][1].inv()];
            let g: Vec<F64> = parallel::map_collect(np, |i| {
                let (u0, u1, v0, v1) = (uk[i], uk[i ^ 1], vk[i], vk[i ^ 1]);
                (v0 + v1 + u1 + u0 * u1) * inv_r[i & 1]
            });
            g_all[k * np..(k + 1) * np].copy_from_slice(&g);
        }
        on.push([uk, vk]);
    }
    let g_top_zero = if masked {
        true
    } else {
        ntt::coefficients(g_all, offset);
        g_all[3 * np / 2..].iter().all(|w| w.is_zero())
    };
    lap("gate quotient", start, &mut stages);

    // 3. W = (ũ, ṽ, ĝ's two digits): 2^(m+1) words.
    let start = Instant::now();
    let w_words = if masked {
        // The masked layout: (ũ, ṽ) at h = 1, a = 0 (runs of 2^(d-1)), every other word uniform.
        let n = (8 * np).trailing_zeros() as usize;
        let d = n - pcs_claim::LANE_FOLD;
        let half = 1usize << (d - 1);
        let mut table = unsafe { pcs_claim::mapped_words(8 * np) };
        let data = &w_words;
        parallel::chunks_mut(&mut table, 1 << d, |lane, block| {
            if lane & 1 == 1 {
                random_fill(seed, lane as u64, block);
            } else {
                random_fill(seed, lane as u64, &mut block[..half]);
                let r = lane >> 1;
                block[half..].copy_from_slice(&data[r * half..(r + 1) * half]);
            }
        });
        lap("W layout", start, &mut stages);
        table
    } else {
        w_words
    };
    let start = Instant::now();
    let w = commit(w_words, std::env::var("KEEP").is_ok());
    lap("W commit", start, &mut stages);

    // 4. h on T' (one inverse a point, of D_u D_v), its coefficients, and its sum (its top coefficient).
    // `(α + a)(α + b) = α^2 + α (a + b) + a b`: one product in `E` by `K`.
    let start = Instant::now();
    let alpha = F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
    // The gate's coefficient: random in m2..m4, the fixed `Y^3 = Y + 1` in m5 (a sum of limbs, no product).
    let lam8 = Ex8::splat(F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64()));
    assert_eq!(F192::Y * F192::Y * F192::Y, F192::Y + F192::ONE, "Y^3 = Y + 1");
    let a2 = alpha * alpha;
    let (alpha8, a28, gamma8) = (Ex8::splat(alpha), Ex8::splat(a2), Kx8::splat(gamma));
    let points8 = Kx8::new(std::array::from_fn(point));
    // `(α + a)(α + b)` on eight lanes.
    let pair8 = move |a: Kx8, b: Kx8| a28 + alpha8.mul_k(a + b) + Ex8::from_k(a * b);
    // h = num / (D_u D_v) on chunk `chunk` (2^12 points of T'), its three limbs into `h0, h1, h2`: the denominators
    // inverted by Montgomery's trick, one chain a lane.
    let h_chunk = |chunk: usize, h0: &mut [F64], h1: &mut [F64], h2: &mut [F64]| {
        let base = chunk << 12;
        let steps = h0.len() / 8;
        let (mut dds, mut nums, mut prefix) = (Vec::with_capacity(steps), Vec::with_capacity(steps), Vec::with_capacity(steps));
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
    };
    // q on half `k` of the coset at its points `8 j .. 8 j + 8`, from h's values there (`hk`, three limbs).
    let inv_z: [Kx8; 2] = std::array::from_fn(|k| Kx8::splat(z_t[k].inv()));
    let zero8 = Kx8::splat(F64::ZERO);
    let q_row = |k: usize, hk: [&[F64]; 3], j: usize| -> Ex8 {
        let i = 8 * j;
        let ([uk, vk], [suk, svk]) = (&on[k], &sigma_on[k]);
        let y = Kx8::splat(half(k) + point(i)) + points8;
        let (su, sv) = (Kx8::load(&suk[i..]), Kx8::load(&svk[i..]));
        let (du, dv) = (pair8(y, su), pair8(y + gamma8, sv));
        let hv = Ex8::from_limbs([Kx8::load(&hk[0][i..]), Kx8::load(&hk[1][i..]), Kx8::load(&hk[2][i..])]);
        let mut rhs = hv * (du * dv)
            + dv.mul_k(Kx8::load(&uk[i..]) * (y + su))
            + du.mul_k(Kx8::load(&vk[i..]) * (y + gamma8 + sv));
        if masked {
            let g = Kx8::load(&gz[k][i..]);
            rhs = rhs + if v5z { Ex8::from_limbs([g, g, zero8]) } else { lam8.mul_k(g) };
        }
        rhs.mul_k(inv_z[k])
    };
    let random_point = |rng: &mut Rng, vars: usize| -> Vec<F192> {
        (0..vars).map(|_| F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64())).collect()
    };

    let (t, t_point, h_sum_zero, q_degree_ok, t_claim_ok) = if v5z {
        // `T` fresh, `2^28` words. h's limbs at P's digit 0 (lane groups 16..23, `a = 0`), q's at kind 0 (groups 0..15:
        // the coefficient's bits 20..22 and its digit), each limb a column of runs of 2^20 words ([`Blocks`]).
        let table = Fresh::new(1 << 28);
        let base = table.words as usize;
        // SAFETY (for `run` and `cols`): every run lies in `table`, which outlives them; the runs of distinct
        // `(f, a, g)` are disjoint, and a run is borrowed by one column or one task at a time.
        let run = |f: usize, a: usize, g: usize, from: usize, len: usize| unsafe { run_slice(base, f, a, g, from, len) };
        let cols = |g0: usize, count: usize| -> Vec<Blocks<'static>> {
            (0..3).map(|l| Blocks::new((0..count).map(|j| run(LIMB_SLOT[l], 0, g0 + j, 0, RUN)).collect())).collect()
        };
        parallel::for_each(np >> 12, |chunk| {
            let (w, g) = ((chunk << 12) & (RUN - 1), 16 + ((chunk << 12) >> 20));
            let [h0, h1, h2] = LIMB_SLOT.map(|f| run(f, 0, g, w, 1 << 12));
            h_chunk(chunk, h0, h1, h2);
        });
        let mut p_cols = cols(16, np / RUN);
        ntt::coefficients_blocks(&mut p_cols, F64::ZERO);
        let h_sum_zero = p_cols.iter().all(|c| c.word(np - 1).is_zero());
        lap("h", start, &mut stages);

        // 5. q on the coset (two halves) into q's runs, then its coefficients in place (degree < 2 n').
        let start = Instant::now();
        // SAFETY: every word written by the transforms.
        let mut hk: [[Vec<F64>; 3]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| unsafe { pcs_claim::mapped_words(np) }));
        for (l, col) in p_cols.iter().enumerate() {
            let [h0, h1] = &mut hk;
            ntt::values_from_blocks(col, &mut [&mut h0[l][..], &mut h1[l][..]], &[half(0), half(1)]);
        }
        const ROWS: usize = 128;
        for (k, hk) in hk.iter().enumerate() {
            let hk = [&hk[0][..], &hk[1][..], &hk[2][..]];
            parallel::for_each(np / 8 / ROWS, |b| {
                let pos = k * np + 8 * ROWS * b;
                let (w, g) = (pos & (RUN - 1), pos >> 20);
                let mut outs = LIMB_SLOT.map(|f| run(f, 0, g, w, 8 * ROWS));
                for r in 0..ROWS {
                    for (out, limb) in outs.iter_mut().zip(q_row(k, hk, ROWS * b + r).limbs()) {
                        limb.store_to(&mut out[8 * r..8 * r + 8]);
                    }
                }
            });
        }
        drop(hk);
        let mut q_cols = cols(0, 2 * np / RUN);
        ntt::coefficients_blocks(&mut q_cols, offset);
        let q_degree_ok = q_cols.iter().all(|c| c.word(2 * np - 1).is_zero());
        lap("q", start, &mut stages);

        // Check (not timed): T's claim point, and its value from q's digits and P at s, computed before the masks.
        let check = Instant::now();
        let s = F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
        let w: Vec<F192> = std::iter::successors(Some(s), |&x| Some(x * x + x)).take(m).collect(); // w_k(s)
        let ratio = |r: F192| r * (F192::ONE + r).inv();
        // The polynomial of the coefficients `c(i)` (three limbs, `i < n'`) at s, as a fold by `w_k(s)`.
        let at_s = |c: &(dyn Fn(usize) -> F192 + Sync)| -> F192 {
            let mut f: Vec<F192> = parallel::map_collect(np / 2, |i| c(2 * i) + w[0] * c(2 * i + 1));
            for &wk in &w[1..m - 1] {
                f = parallel::map_collect(f.len() / 2, |i| f[2 * i] + wk * f[2 * i + 1]);
            }
            f[0]
        };
        let e_at = |cols: &[Blocks<'static>], i: usize| {
            F192::new(cols[0].word(i).0, cols[1].word(i).0, cols[2].word(i).0)
        };
        let (q0, q1, ps) =
            (at_s(&|i| e_at(&q_cols, i)), at_s(&|i| e_at(&q_cols, np + i)), at_s(&|i| e_at(&p_cols, i)));
        let fixed = [ratio(F192::Y * F192::Y), ratio(F192::Y), F192::ZERO];
        let zeta = w[m - 1] * s; // Z'(s) s, Z' = w_23
        let (p_digit, p_kind) = (ratio(zeta), F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64()));
        let mut t_point = vec![F192::ZERO; 28];
        for j in 0..m - 1 {
            t_point[if j < 20 { j } else { j + 3 }] = ratio(w[j]);
        }
        t_point[20..23].copy_from_slice(&fixed);
        t_point[26] = p_digit;
        t_point[27] = p_kind;
        let one = F192::ONE;
        let scale = (0..m - 1).fold(one, |acc, j| acc * (one + ratio(w[j]))) * (one + fixed[0]) * (one + fixed[1]);
        let want = scale
            * ((one + p_kind) * ((one + p_digit) * q0 + p_digit * q1) + p_kind * (one + p_digit) * ps);
        drop((q_cols, p_cols));
        check_secs += check.elapsed().as_secs_f64();

        // 6. The masks: in lane group g and position x'', a multiple of κ = (1, 0, 1, 1) on the four limb slots at
        // a = 0 (1 + Y + Y^3 = 0: the claim's limb weights (1, Y^2, Y, Y^3) do not see it), the four at a = 1 free;
        // every x'' in groups 0..3, x'' < 2^11 in the others. The rest of the partner lanes stays zero (unwritten).
        let start = Instant::now();
        const TASK: usize = 1 << 14;
        let jobs: Vec<(usize, usize, usize)> = (0..32)
            .flat_map(|g| {
                let (len, count) = if g < DENSE_GROUPS { (TASK, RUN / TASK) } else { (SPARSE, 1) };
                (0..count).map(move |c| (g, c * len, len))
            })
            .collect();
        parallel::for_each(jobs.len(), |t| {
            let (g, x0, len) = jobs[t];
            let mut rng = ChaCha8Rng::from_seed(seed);
            rng.set_stream(3000 + t as u64);
            let mut fill = |out: &mut [F64]| {
                // SAFETY: `F64` is `repr(transparent)` over `u64`; every bit pattern is a word.
                rng.fill_bytes(unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr().cast::<u8>(), out.len() * 8) })
            };
            let m3 = run(3, 0, g, x0, len);
            fill(m3);
            for f in [0, 2] {
                for (o, &k) in run(f, 0, g, x0, len).iter_mut().zip(m3.iter()) {
                    *o += k;
                }
            }
            for f in 0..4 {
                fill(run(f, 1, g, x0, len));
            }
        });
        lap("T layout", start, &mut stages);
        let start = Instant::now();
        let commitment = commit_words(table.words(), 28, keep_t);
        lap("T commit", start, &mut stages);

        let check = Instant::now();
        let got = evaluate_lanes(table.words(), &t_point);
        // At `a ≠ 0` the point reads `(1 + a)` times the lanes `a = 0` (their masks unseen) and `a` times the partner
        // lanes' masks.
        let mut seen = t_point.clone();
        seen[22] = F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
        let masks_seen = evaluate_lanes(table.words(), &seen) != want * (one + seen[22]);
        check_secs += check.elapsed().as_secs_f64();
        (TTable::Fresh(table, commitment), t_point, h_sum_zero, q_degree_ok, got == want && masks_seen)
    } else {
        // T's words in place: q's limb l (two digits) at slots 2l, 2l + 1; P's (here h's) at slot 8 + 2l.
        // SAFETY: q's six slots and P's three are written below; the seven others are cleared here, as the prover does.
        let mut t_words = unsafe { pcs_claim::mapped_words(16 * np) };
        for slot in [6, 7, 9, 11, 13, 14, 15] {
            parallel::chunks_mut(&mut t_words[slot * np..(slot + 1) * np], 1 << 16, |_, c| c.fill(F64::ZERO));
        }
        {
            let (_, ps) = t_words.split_at_mut(8 * np);
            let mut h_slots = ps.chunks_exact_mut(2 * np).map(|c| &mut c[..np]);
            let (h0, h1, h2) = (h_slots.next().unwrap(), h_slots.next().unwrap(), h_slots.next().unwrap());
            parallel::chunks_mut3(h0, h1, h2, 1 << 12, |chunk, h0, h1, h2| h_chunk(chunk, h0, h1, h2));
            ntt::coefficients_cols(&mut [&mut *h0, &mut *h1, &mut *h2], F64::ZERO);
        }
        let h_sum_zero = (0..3).all(|l| t_words[(8 + 2 * l) * np + np - 1].is_zero());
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
            let base = k * np;
            let [q0, q1, q2] = &mut qcols[..] else { unreachable!() };
            ntt::fill_limbs8(
                [&mut q0[base..base + np], &mut q1[base..base + np], &mut q2[base..base + np]],
                |j| q_row(k, [&hk[0][..], &hk[1][..], &hk[2][..]], j),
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
        let t_words = if mode == "m2" {
            // The limb-kernel layout with partner lanes, 2^(m+4) words: in-lane = (coefficient bits 0..19, limb), lane =
            // (a, kind, digit, coefficient bits 20..22). Data at a = 0; limb 3 a uniform `m`, limb l += κ_l m (the claim's
            // fixed limb weights annihilate (κ_0, κ_1, κ_2, 1)); lanes a = 1 uniform.
            let start = Instant::now();
            let kappa: [F64; 3] = std::array::from_fn(|_| F64(rng.next_u64()));
            let run = 1usize << 20;
            let mut table = unsafe { pcs_claim::mapped_words(32 * np) };
            let src = &t_words;
            parallel::chunks_mut(&mut table, 4 * run, |lane, block| {
                if lane & 1 == 1 {
                    random_fill(seed, 1000 + lane as u64, block);
                    return;
                }
                let (kind, digit, c) = ((lane >> 1) & 1, (lane >> 2) & 1, lane >> 3);
                let (data, m) = block.split_at_mut(3 * run);
                random_fill(seed, 1000 + lane as u64, m);
                for (l, out) in data.chunks_exact_mut(run).enumerate() {
                    let slot = 8 * kind + 2 * l + digit;
                    let from = &src[slot * np + c * run..slot * np + (c + 1) * run];
                    let kl = kappa[l];
                    for ((o, &f), &mw) in out.iter_mut().zip(from).zip(m.iter()) {
                        *o = f + kl * mw;
                    }
                }
            });
            drop(t_words);
            lap("T layout", start, &mut stages);
            table
        } else if mode == "m4" {
            // In place: slots 8 kind + 2 l + digit; limb 3 (l = 3) uniform, limbs 0..2 += κ_l m.
            let start = Instant::now();
            let kappa: [Kx8; 3] = std::array::from_fn(|_| Kx8::splat(F64(rng.next_u64())));
            let mut t_words = t_words;
            let chunk = 1usize << 16;
            let per_slot = np / chunk;
            // Task (kind, digit, chunk): the four limb slots' chunk.
            let base = t_words.as_mut_ptr() as usize;
            parallel::for_each(4 * per_slot, |task| {
                let (kd, c) = (task / per_slot, task % per_slot);
                let (kind, digit) = (kd >> 1, kd & 1);
                // SAFETY: tasks touch disjoint chunks of the four limb slots of their (kind, digit).
                let at = |l: usize| unsafe {
                    std::slice::from_raw_parts_mut(
                        (base as *mut F64).add((8 * kind + 2 * l + digit) * np + c * chunk),
                        chunk,
                    )
                };
                let m = at(3);
                random_fill(seed, 1000 + task as u64, m);
                for l in 0..3 {
                    let out = at(l);
                    for i in (0..chunk).step_by(8) {
                        (Kx8::load(&out[i..]) + kappa[l] * Kx8::load(&m[i..])).store_to(&mut out[i..i + 8]);
                    }
                }
            });
            lap("T layout", start, &mut stages);
            t_words
        } else {
            t_words
        };
        let start = Instant::now();
        let t = commit(t_words, keep_t);
        lap("T commit", start, &mut stages);
        let t_point = random_point(&mut rng, t.n);
        (TTable::Words(t), t_point, h_sum_zero, q_degree_ok, true)
    };

    // 7. The openings: W twice (batched), T once, the index once.
    let keep = Codeword::Free;
    let start = Instant::now();
    let w_claims: Vec<_> = if masked {
        vec![w.claim_at(pcs_claim::mask::embed_point(&random_point(&mut rng, w.n - 2)))]
    } else {
        vec![w.claim_at(random_point(&mut rng, w.n)), w.claim_at(random_point(&mut rng, w.n))]
    };
    let w_proofs = open_batch(w.words(), &w, &w_claims, keep);
    lap("W openings", start, &mut stages);
    let start = Instant::now();
    let t_claim = t.commitment().claim(t_point.clone(), evaluate_lanes(t.words(), &t_point));
    lap("T claim value", start, &mut stages);
    let start = Instant::now();
    let t_proof = open(t.words(), t.commitment(), &t_claim, keep);
    lap("T opening", start, &mut stages);
    let start = Instant::now();
    let i_claim = index.claim_at(random_point(&mut rng, index.n));
    let i_proof = open(index.words(), &index, &i_claim, Codeword::Keep);
    lap("index opening", start, &mut stages);
    let total = total.elapsed().as_secs_f64() - check_secs;

    for (claim, proof) in w_claims.iter().zip(&w_proofs).chain([(&t_claim, &t_proof), (&i_claim, &i_proof)]) {
        assert!(pcs_claim::verify_claim(claim, &pcs_claim::wire_proof(proof)).is_ok(), "an opening verifies");
    }
    println!("v5 prover prototype, n = 2^{m} cells, threads {threads}, MASK={mode}:");
    for (name, secs) in &stages {
        println!("  {name:<14} {secs:>7.3} s");
    }
    println!("  {:<14} {total:>7.3} s (the witness's cells, as today's bench, not included; checks {check_secs:.2} s left out)", "total");
    println!(
        "  checks: openings verify, h sums to zero {h_sum_zero}, gate quotient exact {g_top_zero}, q of degree < 2n' {q_degree_ok}, T's claim the digits' and P's value at s, masks unseen there and seen at a != 0 {t_claim_ok}; W 2^{}, T 2^{}",
        w.n,
        t.commitment().n
    );
    assert!(h_sum_zero && g_top_zero && q_degree_ok && t_claim_ok, "a check failed");
}
