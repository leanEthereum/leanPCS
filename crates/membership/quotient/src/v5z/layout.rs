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
//!   (positions `x'' <` [`mask_run`]: `2^{r+3}` for the one out-of-domain answer a commitment carries), as §9.4
//!   there: the masks Lemma 6's construction needs.
//!
//! **Randomness.** Every mask word, and the padding rows' words, come from ChaCha12 keyed by the proof's 32-byte key
//! ([`super::prover::Randomness`]), one stream a task. This is a **CSPRNG**: zero knowledge is then computational
//! (statistical zero knowledge, as `V5Z.md` §4 states it, needs the masks truly random).

use primitives::field::F64;
use rand_chacha::ChaCha12Rng;
use rand_chacha::rand_core::{RngCore, SeedableRng};

/// `T`'s groups whose masks are dense ([`self`], `ZK_PLAIN_WHIR.md` §9.4).
pub const MASK_GROUPS: usize = 4;

/// The out-of-domain answers a commitment of `T` carries: one ([`pcs_claim`]'s claim; the EIP draft's two would
/// need a longer [`mask_run`]).
pub const OOD_ANSWERS: usize = 1;

/// The in-lane positions of `T`'s sparse masks for `2^m` cells (`ZK_PLAIN_WHIR.md` §9.4): `2^{r+3}` for one
/// out-of-domain answer, `2^{r+5}` for two, `2^r ≥ |Q| + 2` with `|Q|` WHIR's first-round queries on `T`'s `m + 4`
/// variables at rate `2^-LOG_INV_RATE`. Lemma 6's construction stays inside it (`pcs_claim::mask`'s
/// `check_kernel_cancellation_at` asserts it, at one and two answers). `2^11` for one answer at `|Q| ≤ 254`.
pub fn mask_run(m: usize) -> usize {
    let config = pcs::whir::config_for_rate(m + 4, pcs_claim::LOG_INV_RATE).expect("a supported WHIR shape");
    let r = (config.queries[0] + 2).next_power_of_two().trailing_zeros() as usize;
    match OOD_ANSWERS {
        1 => 1 << (r + 3),
        2 => 1 << (r + 5),
        _ => unimplemented!("the sparse masks for {OOD_ANSWERS} out-of-domain answers"),
    }
}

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

/// A data column of `T`: limb slot `f` at `a = 0` of the groups `g0 .. g0 + count`, a run of `2^{x''bits}` words a
/// group; its word `j` is word `j mod 2^{x''bits}` of group `g0 + j / 2^{x''bits}`'s run. `q`'s digit `d`'s limb
/// `l` is [`LIMB_SLOT`]`[l]` of the groups `8 d .. 8 d + 8`, `P`'s digit 0's of the groups `16 .. 24`.
pub struct Column {
    base: parallel::SendPtr<F64>,
    starts: Vec<usize>,
    xb: usize,
}

impl Column {
    /// # Safety
    /// `t` holds `T`'s `2^(m+4)` words and outlives the column; columns used at once are of distinct `(f, g)`.
    pub unsafe fn new(t: *mut F64, m: usize, f: usize, g0: usize, count: usize) -> Self {
        assert!(f < 4 && g0 + count <= 32);
        Self {
            base: parallel::SendPtr(t),
            starts: (g0..g0 + count).map(|g| kernel_index(m, f, 0, g, 0)).collect(),
            xb: kernel_bits(m),
        }
    }

    /// The column's words.
    pub fn len(&self) -> usize {
        self.starts.len() << self.xb
    }

    /// Whether it holds no word.
    pub fn is_empty(&self) -> bool {
        self.starts.is_empty()
    }

    /// Its words `start .. start + len`, inside one run.
    ///
    /// # Safety
    /// The words are the caller's alone while the slice lives.
    unsafe fn words<'a>(&self, start: usize, len: usize) -> &'a mut [F64] {
        let run = 1usize << self.xb;
        assert!(start % run + len <= run && start + len <= self.len());
        // SAFETY: inside the run of group `start / run` (the caller's words).
        unsafe {
            self.base
                .slice(self.starts[start >> self.xb] + (start & (run - 1)), len)
        }
    }
}

/// `fill(start, outs)` for every `chunk` words of `columns` (of one length; `chunk` a power of two, cut to a run),
/// by the workers: `outs[c]` is column `c`'s words `start .. start + chunk`, written by that task alone.
pub fn fill_columns(columns: &[&Column], chunk: usize, fill: impl Fn(usize, &mut [&mut [F64]]) + Sync) {
    let len = columns.first().map_or(0, |c| c.len());
    assert!(columns.iter().all(|c| c.len() == len && c.xb == columns[0].xb) && chunk.is_power_of_two());
    let chunk = chunk.min(columns.first().map_or(1, |c| 1 << c.xb));
    parallel::for_each(len.div_ceil(chunk), |task| {
        let start = task * chunk;
        // SAFETY: a task's words, of distinct columns' runs (the columns are of distinct slots or groups).
        let mut outs: Vec<&mut [F64]> = columns.iter().map(|c| unsafe { c.words(start, chunk) }).collect();
        fill(start, &mut outs);
    });
}

/// The columns of `T`'s data ([`Column`]): `q`'s digit 0 and digit 1, `P`'s digit 0, three limbs each.
///
/// # Safety
/// As [`Column::new`]'s.
pub unsafe fn data_columns(t: *mut F64, m: usize) -> [[Column; 3]; 3] {
    // SAFETY: the caller's.
    std::array::from_fn(|c| std::array::from_fn(|l| unsafe { Column::new(t, m, LIMB_SLOT[l], 8 * c, 8) }))
}

/// `P`'s digit 1, the constant `B_1 = b1`: word 0 of group 24's limb slots.
pub fn put_b1(m: usize, t: &mut [F64], b1: [F64; 3]) {
    for (l, &f) in LIMB_SLOT.iter().enumerate() {
        t[kernel_index(m, f, 0, 16 + 8, 0)] = b1[l];
    }
}

/// `T` in the kernel layout with partner lanes ([`self`]): `2^(m+4)` fresh words, the data copied in, the masks
/// from stream [`STREAM_T`]. The prover writes its data in place instead ([`data_columns`], then [`kernel_masks`]):
/// the same table.
pub fn kernel_table(m: usize, data: &TData, key: &[u8; 32]) -> pcs_claim::FreshWords {
    assert_eq!(data.p[0].len(), 1 << (m - 1));
    assert!(data.q.iter().all(|q| q.len() == 2 << (m - 1)));
    let np = data.p[0].len();
    let mut table = pcs_claim::FreshWords::new(1 << (m + 4));
    {
        // SAFETY: `table` outlives the columns, of distinct slots and groups.
        let [q0, q1, p] = unsafe { data_columns(table.as_mut_ptr(), m) };
        let sources: [[&[F64]; 3]; 3] = [
            std::array::from_fn(|l| &data.q[l][..np]),
            std::array::from_fn(|l| &data.q[l][np..]),
            data.p,
        ];
        for (cols, src) in [q0, q1, p].iter().zip(&sources) {
            let cols: Vec<&Column> = cols.iter().collect();
            fill_columns(&cols, 1 << 16, |start, outs| {
                for (out, s) in outs.iter_mut().zip(src) {
                    out.copy_from_slice(&s[start..start + out.len()]);
                }
            });
        }
    }
    put_b1(m, &mut table, data.b1);
    kernel_masks(m, &mut table, key);
    table
}

/// `T`'s masks ([`self`]) on `t`, its data written and every other word zero: the four `a = 1` slots uniform, `μ` at
/// slot `(1,1)` and added at `(0,0)` and `(0,1)`, at every position of the groups `0 .. MASK_GROUPS` and at the
/// positions `x'' <` [`mask_run`]`(m)` of the others; nothing else written (the rest of the partner lanes stays zero).
/// Stream [`STREAM_T`] `+ 2^24 lane + c` draws the masks of chunk `c` (`2^14` positions) of lane `lane = a + 2 g`.
pub fn kernel_masks(m: usize, t: &mut [F64], key: &[u8; 32]) {
    let xb = kernel_bits(m);
    let run = 1usize << xb;
    assert_eq!(t.len(), 1 << (m + 4));
    const CHUNK: usize = 1 << 14;
    let chunk = CHUNK.min(run);
    // The sparse run §9.4 asks for: one answer a commitment, `|Q|` from WHIR's configuration of `T`; it holds stage
    // 1's three positions `< 64`.
    let mask_run = mask_run(m);
    assert!(
        OOD_ANSWERS == 1 && mask_run.is_power_of_two() && mask_run >= 64,
        "T's sparse masks: 2^(r+3) positions for one out-of-domain answer"
    );
    let mask_run = mask_run.min(run);
    // The tasks that mask: `(lane, chunk, words masked)`.
    let tasks: Vec<(usize, usize, usize)> = (0..64)
        .flat_map(|lane| {
            let g = lane >> 1;
            (0..run / chunk).filter_map(move |c| {
                let start = c * chunk;
                let masked = if g < MASK_GROUPS {
                    chunk
                } else {
                    mask_run.saturating_sub(start).min(chunk)
                };
                (masked > 0).then_some((lane, c, masked))
            })
        })
        .collect();
    let ptr = parallel::SendPtr(t.as_mut_ptr());
    parallel::for_each(tasks.len(), |task| {
        let (lane, c, masked) = tasks[task];
        let (a, g) = (lane & 1, lane >> 1);
        let start = c * chunk;
        // SAFETY: slot `f`'s positions `start .. start + masked` of lane `lane` are this task's alone.
        let slot = |f: usize| unsafe { ptr.slice(kernel_index(m, f, a, g, start), masked) };
        let stream = STREAM_T + ((lane as u64) << 24) + c as u64;
        if a == 1 {
            let mut words = vec![F64::ZERO; 4 * masked];
            random_fill(key, stream, &mut words);
            for f in 0..4 {
                slot(f).copy_from_slice(&words[f * masked..(f + 1) * masked]);
            }
            return;
        }
        // `μ κ` on the `a = 0` slots: `+ μ` at `f = 0` and `f = 2` (weights `1`, `Y`), `μ` at `f = 3` (`Y^3`).
        let s3 = slot(3);
        random_fill(key, stream, s3);
        let (s0, s2) = (slot(0), slot(2));
        for i in 0..masked {
            s0[i] += s3[i];
            s2[i] += s3[i];
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The prover's pattern on `T` ([`super::super::prover`], the `b` section): the three data columns made from one
    /// pointer, the first filled with a constant added at its word 0 **through the column** (an `&mut` of the table
    /// meanwhile would invalidate the other columns' pointer under Stacked Borrows), then the others filled. Small
    /// enough for Miri: `cargo +nightly miri test -p quotient --lib v5z::layout`.
    #[test]
    fn data_columns_are_written_through_their_pointer_alone() {
        let m = 6;
        let xb = kernel_bits(m);
        let mut t = vec![F64::ZERO; 1 << (m + 4)];
        {
            // SAFETY: `t` outlives the columns and is not touched but through them while they live. The pointer comes
            // from a reborrow of the whole table, as `FreshWords`'s `deref_mut` once gave it: an indexed write
            // `t[..] += ..` between the fills (the old pattern) is then undefined behaviour under Miri.
            let [q0, q1, p] = unsafe { data_columns(t.as_mut_slice().as_mut_ptr(), m) };
            let constant = [F64(7), F64(8), F64(9)];
            let value = |c: usize, l: usize, j: usize| F64((1000 * c + 100 * l + j) as u64);
            let fill = |c: usize, cols: &[Column; 3], add: bool| {
                let cols: Vec<&Column> = cols.iter().collect();
                fill_columns(&cols, 1 << 12, |base, outs| {
                    for (l, out) in outs.iter_mut().enumerate() {
                        for (i, o) in out.iter_mut().enumerate() {
                            *o = value(c, l, base + i);
                        }
                    }
                    if add && base == 0 {
                        for (out, k) in outs.iter_mut().zip(constant) {
                            out[0] += k;
                        }
                    }
                });
            };
            fill(0, &q0, true);
            fill(1, &q1, false);
            fill(2, &p, false);
            drop((q0, q1, p));
            for c in 0..3 {
                for (l, &f) in LIMB_SLOT.iter().enumerate() {
                    for j in 0..8 << xb {
                        let at = kernel_index(m, f, 0, 8 * c + (j >> xb), j & ((1 << xb) - 1));
                        let extra = if c == 0 && j == 0 { constant[l] } else { F64::ZERO };
                        assert_eq!(t[at], value(c, l, j) + extra, "column {c}, limb {l}, word {j}");
                    }
                }
            }
        }
        // Nothing written but the data: slot (1,1), the partner lanes and groups 24.. stay zero.
        let data = 3 * 3 * (8 << xb);
        assert_eq!(t.iter().filter(|w| !w.is_zero()).count(), data);
    }
}
