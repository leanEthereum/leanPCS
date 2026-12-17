// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! v5z's two committed layouts and their masks.
//!
//! - **`W`** in the masked layout of `docs/ZK_PLAIN_WHIR.md` §2 ([`pcs_claim::mask::data_index`]): `(ũ, ṽ)`'s
//!   coefficients (`2^m` words) at `h = 1, a = 0` of a `2^(m+2)`-word table, every other word uniform.
//! - **`T`** in the kernel layout with partner lanes (§9 there; `V5Z.md` §2), `2^(m+4)` words, `x'' = m − 4`
//!   in-lane coefficient bits: word `x'' + 2^{x''bits} (f_0 + 2 f_1) + 2^{x''bits + 2} (a + 2 g)`, the group
//!   `g = c_hi + 8 digit + 16 kind` (`c_hi` the coefficient's top three bits). Data at `a = 0` only: slot
//!   `f = (0,0), (1,0), (0,1)` holds limb `0, 2, 1` of the `E`-coefficient (`f_0` is read with weight `Y^2`, `f_1`
//!   with `Y`, so the slots read `c_0 + Y^2 c_2 + Y c_1`); slot `(1,1)` (weight `Y^3`) holds no data. The masks:
//!   in every group and in-lane position the eight slots `(f, a)` get a vector of `N`, the `K`-kernel of the claim's
//!   fixed weights (dimension 5): a multiple `μ κ` of `κ = (1, 0, 1, 1)` on the `a = 0` slots (`1 + Y + Y^3 = 0`), the
//!   four `a = 1` slots uniform. **Dense** in the groups `0 .. MASK_GROUPS` (every position), **sparse** elsewhere
//!   (positions `x'' < MASK_RUN`), as §9.4 there: the masks Lemma 6's construction needs.
//!
//! **Randomness.** Every mask word, and the padding rows' words, come from ChaCha12 keyed by the proof's 32-byte key
//! ([`super::prover::Randomness`]), one stream a task. This is a **CSPRNG**: zero knowledge is then computational
//! (statistical zero knowledge, as `V5Z.md` §4 states it, needs the masks truly random).

use primitives::field::F64;
use rand_chacha::ChaCha12Rng;
use rand_chacha::rand_core::{RngCore, SeedableRng};

/// `T`'s groups whose masks are dense ([`self`], `ZK_PLAIN_WHIR.md` §9.4).
pub const MASK_GROUPS: usize = 4;

/// The in-lane positions of `T`'s sparse masks: `2^{r+3}`, `2^r > |Q| + 1` (`|Q| ≤ 225` queries at rate `1/2`).
pub const MASK_RUN: usize = 1 << 11;

/// The streams of the key: `W`'s masks, `T`'s, the padding rows.
pub(crate) const STREAM_W: u64 = 1 << 56;
pub(crate) const STREAM_T: u64 = 2 << 56;
pub(crate) const STREAM_PADDING: u64 = 3 << 56;

/// Uniform words into `out`, from stream `stream` of `key` (ChaCha12: a CSPRNG).
pub fn random_fill(key: &[u8; 32], stream: u64, out: &mut [F64]) {
    let mut rng = ChaCha12Rng::from_seed(*key);
    rng.set_stream(stream);
    // SAFETY: `F64` is `repr(transparent)` over `u64`; every bit pattern is a word.
    let bytes = unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr().cast::<u8>(), std::mem::size_of_val(out)) };
    rng.fill_bytes(bytes);
}

/// `W`: `data` (`2^m` words: `ũ`'s coefficients then `ṽ`'s) in the masked layout, `2^(m+2)` words, the other words
/// uniform (stream [`STREAM_W`] + lane).
pub fn masked_witness(data: &[F64], key: &[u8; 32]) -> Vec<F64> {
    let len = 4 * data.len();
    let n = len.trailing_zeros() as usize;
    let d = n - pcs_claim::LANE_FOLD;
    let half = 1usize << (d - 1);
    // SAFETY: every word is written below, by a lane's task.
    let mut table = unsafe { pcs_claim::mapped_words(len) };
    parallel::chunks_mut(&mut table, 1 << d, |lane, block| {
        if lane & 1 == 1 {
            random_fill(key, STREAM_W + lane as u64, block);
        } else {
            random_fill(key, STREAM_W + lane as u64, &mut block[..half]);
            let r = lane >> 1;
            block[half..].copy_from_slice(&data[r * half..(r + 1) * half]);
        }
    });
    debug_assert!({
        let j = data.len() / 3;
        table[pcs_claim::mask::data_index(n, j)] == data[j]
    });
    table
}

/// `T`'s shape for `2^m` cells: the in-lane coefficient bits `x''` (`m − 4`).
pub fn kernel_bits(m: usize) -> usize {
    m - 4
}

/// The index in `T` of limb slot `f` (`f_0 + 2 f_1`), partner bit `a`, group `g`, in-lane position `x`.
pub fn kernel_index(m: usize, f: usize, a: usize, g: usize, x: usize) -> usize {
    let xb = kernel_bits(m);
    x + (f << xb) + ((a + 2 * g) << (xb + 2))
}

/// The slot holding limb `l` of a coefficient: limbs `0, 1, 2` at `f = 0, 2, 1`.
pub const LIMB_SLOT: [usize; 3] = [0, 2, 1];

/// `T`'s data polynomials, three `K`-limbs each: `q`'s two digits (`A_0`, `A_1`: `q[l][..n']`, `q[l][n'..]`), `P`'s
/// digit 0 (`B_0`, `p[l]`), `P`'s digit 1 the constant `B_1 = b1`.
pub struct TData<'a> {
    pub q: [&'a [F64]; 3],
    pub p: [&'a [F64]; 3],
    pub b1: [F64; 3],
}

impl TData<'_> {
    /// The source run of limb `l` of group `g`'s data (`2^{x''bits}` coefficients from `c_hi 2^{x''bits}`), or `None`
    /// for `P`'s digit 1 (one word).
    fn run(&self, l: usize, g: usize, run: usize) -> Option<&[F64]> {
        let (c_hi, digit, kind) = (g & 7, (g >> 3) & 1, g >> 4);
        let np = self.p[0].len();
        let at = c_hi * run;
        match (kind, digit) {
            (0, _) => Some(&self.q[l][digit * np + at..digit * np + at + run]),
            (1, 0) => Some(&self.p[l][at..at + run]),
            _ => None,
        }
    }
}

/// `T` in the kernel layout with partner lanes ([`self`]): `2^(m+4)` words, the masks from stream [`STREAM_T`].
pub fn kernel_table(m: usize, data: &TData, key: &[u8; 32]) -> Vec<F64> {
    let xb = kernel_bits(m);
    let run = 1usize << xb;
    let len = 1usize << (m + 4);
    assert_eq!(data.p[0].len(), 1 << (m - 1));
    assert!(data.q.iter().all(|q| q.len() == 2 << (m - 1)));
    // SAFETY: every word is written below: each task writes its lane's four slots at its positions.
    let mut table = unsafe { pcs_claim::mapped_words(len) };
    let ptr = parallel::SendPtr(table.as_mut_ptr());
    // A task: lane `lane`, positions `[c CHUNK, (c + 1) CHUNK)` of its four slots.
    const CHUNK: usize = 1 << 14;
    let chunk = CHUNK.min(run);
    let per_lane = run / chunk;
    let mask_run = MASK_RUN.min(run);
    parallel::for_each(64 * per_lane, |task| {
        let (lane, c) = (task / per_lane, task % per_lane);
        let (a, g) = (lane & 1, lane >> 1);
        let start = c * chunk;
        // SAFETY: slot `f`'s positions `start .. start + chunk` of lane `lane` are this task's alone.
        let slot = |f: usize| unsafe { ptr.slice(kernel_index(m, f, a, g, start), chunk) };
        let masked = if g < MASK_GROUPS {
            chunk
        } else {
            mask_run.saturating_sub(start).min(chunk)
        };
        let stream = STREAM_T + ((lane as u64) << 24) + c as u64;
        if a == 1 {
            let mut words = vec![F64::ZERO; 4 * masked];
            random_fill(key, stream, &mut words);
            for f in 0..4 {
                let out = slot(f);
                out[..masked].copy_from_slice(&words[f * masked..(f + 1) * masked]);
                out[masked..].fill(F64::ZERO);
            }
            return;
        }
        for (l, &f) in LIMB_SLOT.iter().enumerate() {
            let out = slot(f);
            match data.run(l, g, run) {
                Some(src) => out.copy_from_slice(&src[start..start + chunk]),
                None => {
                    out.fill(F64::ZERO);
                    if start == 0 && g == 16 + 8 {
                        out[0] = data.b1[l];
                    }
                }
            }
        }
        // `μ κ` on the `a = 0` slots: `+ μ` at `f = 0` and `f = 2` (weights `1`, `Y`), `μ` at `f = 3` (`Y^3`).
        let s3 = slot(3);
        s3.fill(F64::ZERO);
        if masked > 0 {
            random_fill(key, stream, &mut s3[..masked]);
            let (s0, s2) = (slot(0), slot(2));
            for i in 0..masked {
                s0[i] += s3[i];
                s2[i] += s3[i];
            }
        }
    });
    table
}
