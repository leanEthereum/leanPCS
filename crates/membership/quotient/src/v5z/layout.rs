// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! v5z's two committed layouts and their masks, **pruned** (`docs/membership.md`): only the lanes Lemmas 3' and 6'
//! use carry masks; every other partner lane is zero, and so neither encoded nor read by the openings' lane passes.
//!
//! - **`W`** in the masked layout of `docs/membership.md` ([`pcs_claim::mask::data_index`]): `(ũ, ṽ)`'s
//!   coefficients (`2^m` words) at `h = 1, a = 0` of a `2^(m+2)`-word table. The masks: every data lane's `h = 0`
//!   half at its first [`pcs_claim::mask::short_run`] positions; the partner lanes (`a = 1`) of the groups
//!   [`pcs_claim::mask::PARTNER_DENSE`] dense at `h = 1` and short at `h = 0`, those of
//!   [`pcs_claim::mask::PARTNER_SHORT`] at their first [`pcs_claim::mask::H_RUN`] positions of `h = 1` and short
//!   at `h = 0`; the other 22 partner lanes zero. 42 lanes of 64 are not zero (64 in v5z).
//! - **`T`** in the kernel layout with partner lanes (`docs/membership.md`), `2^(m+4)` words, `x'' = m − 4`
//!   in-lane coefficient bits: word `x'' + 2^{x''bits} (f_0 + 2 f_1) + 2^{x''bits + 2} (a + 2 g)`, the group
//!   `g = c_hi + 8 digit + 16 kind` (`c_hi` the coefficient's top three bits). Data at `a = 0` only: slot
//!   `f = (0,0), (1,0), (0,1)` holds limb `0, 2, 1` of the `E`-coefficient (`f_0` is read with weight `Y^2`, `f_1`
//!   with `Y`, so the slots read `c_0 + Y^2 c_2 + Y c_1`); slot `(1,1)` (weight `Y^3`) holds no data. The masks:
//!   in a group and in-lane position the eight slots `(f, a)` get a vector of `N`, the `K`-kernel of the claim's
//!   fixed weights (dimension 5): a multiple `μ κ` of `κ = (1, 0, 1, 1)` on the `a = 0` slots, the four `a = 1`
//!   slots uniform. **Dense** in the groups `0 .. MASK_GROUPS` (= `PARTNER_DENSE`, every position); **short** (positions
//!   `x'' <` [`mask_run`]: `2^{r+3}` for the one out-of-domain answer a commitment carries) at `a = 0` of the groups
//!   `4 ..= 24` (the data's and `B_1`'s) and at `a = 1` of `PARTNER_SHORT`; **none** at `a = 0` of the groups `25 ..`
//!   (no data; masked if [`MASK_EMPTY_GROUPS`]) and at `a = 1` of the other 22 groups: those 29 lanes are zero. 35
//!   lanes of 64 are not zero.
//!
//! **Randomness.** Every mask word, and the padding rows' words, come from ChaCha12 keyed by the proof's 32-byte key
//! ([`super::prover::Randomness`]), one stream a task. This is a **CSPRNG**: zero knowledge is then computational
//! (statistical zero knowledge, as `docs/membership.md` states it, needs the masks truly random).

use pcs_claim::lean_pcs::LaneShape;
use pcs_claim::mask::{H_RUN, PARTNER_DENSE, PARTNER_SHORT};
use primitives::field::F64;
use rand_chacha::ChaCha12Rng;
use rand_chacha::rand_core::{RngCore, SeedableRng};

use super::Variant;

/// `T`'s groups whose masks are dense ([`self`], `docs/membership.md`): [`PARTNER_DENSE`], groups `0 .. 3`.
pub const MASK_GROUPS: usize = 4;

/// Whether `T`'s `a = 0` lanes of the groups `25 ..` (no data) carry short `μ` masks: then a leaf's first sponge block
/// (lanes `47 .. 63`) holds 8 masked lanes and the Merkle hybrid keeps v5z's first-block form; without them (as
/// deployed, 42 ms faster on AVX2) it holds one (`B_1`'s) and the hybrid starts at the second block, 13 masked lanes
/// (`docs/membership.md`, (V5)). Both are tested (`pcs_claim::mask`'s `Support::pruned_t*`).
pub const MASK_EMPTY_GROUPS: bool = false;

/// `T`'s groups whose `a = 0` lane holds data: `0 .. 24`, and `B_1` in `24`.
const T_DATA_GROUPS: usize = 25;

/// Whether `T`'s lane `a + 2 g` carries masks (and so is not zero): `a = 0` of the groups `..` `T_DATA_GROUPS`
/// (and of the others if [`MASK_EMPTY_GROUPS`]), `a = 1` of the partner groups [`PARTNER_DENSE`] and
/// [`PARTNER_SHORT`].
pub fn t_lane_masked(a: usize, g: usize) -> bool {
    if a == 0 {
        g < T_DATA_GROUPS || MASK_EMPTY_GROUPS
    } else {
        pcs_claim::mask::partner_masked(g)
    }
}

const _: () = assert!(PARTNER_DENSE[0] == 0 && PARTNER_DENSE[3] == MASK_GROUPS - 1);

/// The in-lane positions of `T`'s sparse masks for `2^m` cells (`docs/membership.md`): `2^{r+3}` for the one
/// out-of-domain answer a commitment carries (two would need `2^{r+5}`), `2^r ≥ |Q| + 2` with `|Q|` leanPCS's
/// first-level queries on `T`'s `m + 4` variables (`pcs_claim::lean_pcs::first_level_queries`). Lemma 6's
/// construction stays inside it (`pcs_claim::mask`'s `check_kernel_cancellation_at` asserts it). `2^12` at leanPCS's
/// `|Q| = 289` (`2^28` words: `r = 9`).
pub fn mask_run(m: usize) -> usize {
    pcs_claim::mask::short_run(m + 4)
}

/// The streams of the key: `W`'s masks, `T`'s, the padding rows.
pub const STREAM_W: u64 = 1 << 56;
pub const STREAM_T: u64 = 2 << 56;
pub const STREAM_PADDING: u64 = 3 << 56;

/// Uniform words into `out`, from stream `stream` of `key` (ChaCha12: a CSPRNG).
pub fn random_fill(key: &[u8; 32], stream: u64, out: &mut [F64]) {
    let mut rng = ChaCha12Rng::from_seed(*key);
    rng.set_stream(stream);
    // SAFETY: `F64` is `repr(transparent)` over `u64`; every bit pattern is a word.
    let bytes = unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr().cast::<u8>(), std::mem::size_of_val(out)) };
    rng.fill_bytes(bytes);
}

/// Whether `W`'s lane `a + 2 g` carries masks (and so is not zero): every data lane (`a = 0`, at its `h = 0` run),
/// and the partner lanes of [`PARTNER_DENSE`] and [`PARTNER_SHORT`].
pub fn w_lane_masked(lane: usize) -> bool {
    lane & 1 == 0 || pcs_claim::mask::partner_masked(lane >> 1)
}

/// The lanes of `W` its commitment holds: all but the trailing zero ones (the partner lane of group 31).
fn w_committed_lanes() -> usize {
    (0..64).rev().find(|&l| w_lane_masked(l)).map_or(64, |l| l + 1)
}

/// `W`: `data` (`2^m` words: `ũ`'s coefficients then `ṽ`'s) in the pruned masked layout ([`self`]), `2^(m+2)`
/// words: a data lane's `h = 0` run (stream [`STREAM_W`] + lane), a partner lane's `h = 0` run (the same stream) and
/// `h = 1` masks (stream [`STREAM_W`] + 64 + lane), zero elsewhere.
fn masked_witness(data: &[F64], key: &[u8; 32]) -> Vec<F64> {
    let len = 4 * data.len();
    let n = len.trailing_zeros() as usize;
    let d = n - pcs_claim::LANE_FOLD;
    let half = 1usize << (d - 1);
    let run = pcs_claim::mask::short_run(n).min(half);
    // SAFETY: every word is written below, by a lane's task. Its allocation holds `T`'s Merkle tree too (`2^(m+2)`
    // nodes of 40 bytes: five words a cell, `W` being four): freed after `W`'s commitment, it serves `T`'s tree,
    // which no freed allocation would hold otherwise (the allocator keeps freed pages, `allocator::Jemalloc`).
    let mut table = unsafe { pcs_claim::mapped_words_reserving(len, len / 4 * 5) };
    parallel::chunks_mut(&mut table, 1 << d, |lane, block| {
        let g = lane >> 1;
        let (low, high) = block.split_at_mut(half);
        if lane & 1 == 0 {
            random_fill(key, STREAM_W + lane as u64, &mut low[..run]);
            low[run..].fill(F64::ZERO);
            high.copy_from_slice(&data[g * half..(g + 1) * half]);
            return;
        }
        let h1 = if PARTNER_DENSE.contains(&g) {
            half
        } else if PARTNER_SHORT.contains(&g) {
            H_RUN
        } else {
            block.fill(F64::ZERO);
            return;
        };
        random_fill(key, STREAM_W + lane as u64, &mut low[..run]);
        low[run..].fill(F64::ZERO);
        random_fill(key, STREAM_W + 64 + lane as u64, &mut high[..h1]);
        high[h1..].fill(F64::ZERO);
    });
    debug_assert!({
        let j = data.len() / 3;
        table[pcs_claim::mask::data_index(n, j)] == data[j]
    });
    table
}

/// `W`'s words as its commitment holds them: `masked_witness`'s without its trailing zero lanes (the partner lane
/// of group 31), which the commitment leaves out (`pcs_claim::lean_pcs::commit_leading`).
pub fn committed_witness(data: &[F64], key: &[u8; 32]) -> Vec<F64> {
    let mut words = masked_witness(data, key);
    let lane = words.len() >> pcs_claim::LANE_FOLD;
    words.truncate(w_committed_lanes() * lane);
    words
}

/// The shape of each of `W`'s committed lanes ([`committed_witness`], `2^n` words, `n = m + 2`), as its commitment is
/// told it (`pcs_claim::lean_pcs::Options::shapes`, which the encode trusts to skip transforms of zeros): a data lane
/// (`a = 0`) dense; a partner lane of [`PARTNER_DENSE`] dense, of [`PARTNER_SHORT`] a run at the start of each half
/// (its `h = 0` masks' [`pcs_claim::mask::short_run`], its `h = 1` masks' [`H_RUN`]: the longer of the two), the
/// others zero.
pub fn w_lane_shapes(n: usize) -> Vec<LaneShape> {
    let d = n - pcs_claim::LANE_FOLD;
    let half = 1usize << (d - 1);
    let run = pcs_claim::mask::short_run(n).max(H_RUN).min(half);
    (0..w_committed_lanes())
        .map(|lane| {
            let g = lane >> 1;
            if lane & 1 == 0 || PARTNER_DENSE.contains(&g) {
                LaneShape::Dense
            } else if PARTNER_SHORT.contains(&g) {
                LaneShape::Sparse {
                    log_period: (d - 1) as u32,
                    offset: 0,
                    len: run,
                }
            } else {
                LaneShape::Zero
            }
        })
        .collect()
}

/// The shape of each of `T`'s 64 lanes (`2^(m+4)` words; a lane `a + 2 g` its four slots `f` of `2^{x''bits}` words),
/// as its commitment is told it: dense in the groups `0 ..` [`MASK_GROUPS`] and at `a = 0` of the data's groups
/// `.. 24`; a run of [`mask_run`] words at the start of each slot at `a = 0` of group 24 (`B_1` at its word 0, short
/// masks) and at `a = 1` of [`PARTNER_SHORT`] (short masks); zero where [`t_lane_masked`] is not.
pub fn t_lane_shapes(m: usize) -> Vec<LaneShape> {
    let xb = kernel_bits(m);
    let run = mask_run(m).min(1 << xb);
    (0..64)
        .map(|lane| {
            let (a, g) = (lane & 1, lane >> 1);
            if !t_lane_masked(a, g) {
                LaneShape::Zero
            } else if g < MASK_GROUPS || (a == 0 && g < 24) {
                LaneShape::Dense
            } else {
                LaneShape::Sparse {
                    log_period: xb as u32,
                    offset: 0,
                    len: run,
                }
            }
        })
        .collect()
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

/// A data column of `T`: limb slot `f` at `a = 0` of the groups `g0 .. g0 + count`, a run of `2^{x''bits}` words a
/// group; its word `j` is word `j mod 2^{x''bits}` of group `g0 + j / 2^{x''bits}`'s run. `q`'s digit `d`'s limb
/// `l` is [`LIMB_SLOT`]`[l]` of the groups `8 d .. 8 d + 8`, `P`'s digit 0's of the groups `16 .. 24`.
pub(crate) struct Column {
    base: parallel::SendPtr<F64>,
    starts: Vec<usize>,
    xb: usize,
}

impl Column {
    /// # Safety
    /// `t` holds `T`'s words in `variant`'s layout (`2^(m+4)`, or `2^(m+3)` for the plain variant) and outlives the
    /// column; columns used at once are of distinct `(f, g)`.
    unsafe fn new(variant: Variant, t: *mut F64, m: usize, f: usize, g0: usize, count: usize) -> Self {
        assert!(f < 4 && g0 + count <= 32);
        Self {
            base: parallel::SendPtr(t),
            starts: (g0..g0 + count).map(|g| t_index(variant, m, f, g, 0)).collect(),
            xb: kernel_bits(m),
        }
    }

    /// The column's words.
    fn len(&self) -> usize {
        self.starts.len() << self.xb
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
pub(crate) fn fill_columns(columns: &[&Column], chunk: usize, fill: impl Fn(usize, &mut [&mut [F64]]) + Sync) {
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

/// The columns of `T`'s data ([`Column`]) in `variant`'s layout ([`t_index`]): `q`'s digit 0 and digit 1, `P`'s digit
/// 0, three limbs each.
///
/// # Safety
/// As [`Column::new`]'s, `t` holding `T`'s words.
pub(crate) unsafe fn data_columns(variant: Variant, t: *mut F64, m: usize) -> [[Column; 3]; 3] {
    // SAFETY: the caller's.
    std::array::from_fn(|c| std::array::from_fn(|l| unsafe { Column::new(variant, t, m, LIMB_SLOT[l], 8 * c, 8) }))
}

/// The index in `T` of limb slot `f`, group `g`, in-lane position `x`, at `a = 0` of the kernel layout
/// ([`kernel_index`], `2^(m+4)` words), or in the plain variant's layout (v5p, [`super::prover::prove_plain`]): the
/// kernel layout's `a = 0` half, `2^(m+3)` words, word `x'' + 2^{x''bits} f + 2^{x''bits + 2} g`. The copy claim's
/// point is then the kernel one without its `a = 0` coordinate, so it reads the same data.
pub(crate) fn t_index(variant: Variant, m: usize, f: usize, g: usize, x: usize) -> usize {
    match variant {
        Variant::Zk => kernel_index(m, f, 0, g, x),
        Variant::Plain => x + (f << kernel_bits(m)) + (g << (kernel_bits(m) + 2)),
    }
}

/// The shapes `T`'s commitment is told in `variant`'s layout: [`t_lane_shapes`], or the plain `T`'s 64 lanes (lane
/// `f_1 + 2 g`, its two slots `f_0` of `2^{x''bits}` words): in the data's groups `.. 24`, dense at `f_1 = 0` and the
/// first slot alone at `f_1 = 1` (slot 3 holds no limb, [`LIMB_SLOT`]); `B_1`'s group 24 a word at each slot's start
/// (told as a run of 64); zero past.
pub(crate) fn t_shapes(variant: Variant, m: usize) -> Vec<LaneShape> {
    if variant == Variant::Zk {
        return t_lane_shapes(m);
    }
    let xb = kernel_bits(m);
    let run = |log_period: usize, len: usize| LaneShape::Sparse {
        log_period: log_period as u32,
        offset: 0,
        len,
    };
    (0..64)
        .map(|lane| match (lane & 1, lane >> 1) {
            (0, g) if g < 24 => LaneShape::Dense,
            (_, g) if g < 24 => run(xb + 1, 1 << xb),
            (_, 24) => run(xb, 64.min(1 << xb)),
            _ => LaneShape::Zero,
        })
        .collect()
}

/// The runs of `T` (a slot `f`, partner bit `a` and group `g`, `2^{x''bits}` words) that hold no data and only short
/// masks: written at their first [`mask_run`] positions alone ([`kernel_masks`]; [`put_b1`] writes word 0 of three of
/// them), the rest zero. The runs of the masked lanes ([`t_lane_masked`]) outside the dense groups but the data's,
/// the slots `f < 3` at `a = 0` of the groups `.. 24` ([`data_columns`]). (The zero lanes' runs are never written.)
pub(crate) fn sparse_runs(m: usize) -> impl Iterator<Item = std::ops::Range<usize>> {
    let run = 1usize << kernel_bits(m);
    (MASK_GROUPS..32).flat_map(move |g| {
        (0..2).filter(move |&a| t_lane_masked(a, g)).flat_map(move |a| {
            (0..4)
                .filter(move |&f| !(a == 0 && f < 3 && g < 24))
                .map(move |f| kernel_index(m, f, a, g, 0)..kernel_index(m, f, a, g, 0) + run)
        })
    })
}

/// `P`'s digit 1, the constant `B_1 = b1`: word 0 of group 24's limb slots, in `variant`'s layout.
pub(crate) fn put_b1(variant: Variant, m: usize, t: &mut [F64], b1: [F64; 3]) {
    for (l, &f) in LIMB_SLOT.iter().enumerate() {
        t[t_index(variant, m, f, 24, 0)] = b1[l];
    }
}

/// `T`'s masks ([`self`]) on `t`, its data written and every other word zero: the four `a = 1` slots uniform, `μ` at
/// slot `(1,1)` and added at `(0,0)` and `(0,1)`, in the masked lanes ([`t_lane_masked`]) at every position of the
/// groups `0 .. MASK_GROUPS` and at the positions `x'' <` [`mask_run`]`(m)` of the others; nothing else written (the
/// rest of the masked lanes' short runs and the 29 zero lanes stay zero).
/// Stream [`STREAM_T`] `+ 2^24 lane + c` draws the masks of chunk `c` (`2^14` positions) of lane `lane = a + 2 g`.
pub(crate) fn kernel_masks(m: usize, t: &mut [F64], key: &[u8; 32]) {
    let xb = kernel_bits(m);
    let run = 1usize << xb;
    assert_eq!(t.len(), 1 << (m + 4));
    const CHUNK: usize = 1 << 14;
    let chunk = CHUNK.min(run);
    // The sparse run `docs/membership.md` asks for: one answer a commitment, `|Q|` from WHIR's configuration of `T`; it holds stage
    // 1's three positions `< 64`.
    let mask_run = mask_run(m);
    assert!(
        mask_run.is_power_of_two() && mask_run >= 64,
        "T's sparse masks: 2^(r+3) positions for one out-of-domain answer"
    );
    let mask_run = mask_run.min(run);
    // The tasks that mask: `(lane, chunk, words masked)`.
    let tasks: Vec<(usize, usize, usize)> = (0..64)
        .filter(|&lane| t_lane_masked(lane & 1, lane >> 1))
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
            let [q0, q1, p] = unsafe { data_columns(Variant::Zk, t.as_mut_slice().as_mut_ptr(), m) };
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

    /// Whether every word of `lane` (`2^log_rows` rows) is allowed by `shape`.
    fn has_shape(lane: &[F64], shape: LaneShape) -> bool {
        lane.iter().enumerate().all(|(r, w)| {
            w.is_zero()
                || match shape {
                    LaneShape::Dense => true,
                    LaneShape::Zero => false,
                    LaneShape::Sparse {
                        log_period,
                        offset,
                        len,
                    } => (r.wrapping_sub(offset) & ((1 << log_period) - 1)) < len,
                }
        })
    }

    /// The lanes of `W` and `T` have the shapes their commitments are told ([`w_lane_shapes`], [`t_lane_shapes`]),
    /// at the smallest table leanPCS commits `T` at: every word, its data and `B_1` nonzero, the masks drawn.
    #[test]
    fn lanes_have_their_shapes() {
        let key = [7u8; 32];
        // T at 2^16 words (m = 12), its data, B_1 and masks; W at 2^16 words (2^14 data words).
        let m = 12;
        let mut t = vec![F64::ZERO; 1 << (m + 4)];
        let xb = kernel_bits(m);
        for g in 0..24 {
            for f in 0..3 {
                for x in 0..1 << xb {
                    t[kernel_index(m, f, 0, g, x)] = F64((1 + g * 7 + f * 3 + x) as u64);
                }
            }
        }
        put_b1(Variant::Zk, m, &mut t, [F64(1), F64(2), F64(3)]);
        kernel_masks(m, &mut t, &key);
        let shapes = t_lane_shapes(m);
        let lane = t.len() / 64;
        for (l, &shape) in shapes.iter().enumerate() {
            assert!(
                has_shape(&t[l * lane..(l + 1) * lane], shape),
                "T's lane {l}: {shape:?}"
            );
            assert_eq!(
                shape == LaneShape::Zero,
                t[l * lane..(l + 1) * lane].iter().all(|w| w.is_zero()),
                "T's lane {l}"
            );
        }
        assert_eq!(
            shapes.iter().filter(|s| matches!(s, LaneShape::Sparse { .. })).count(),
            7
        );
        // The plain T at 2^15 words: its data and B_1.
        let mut t = vec![F64::ZERO; 1 << (m + 3)];
        for g in 0..24 {
            for &f in &LIMB_SLOT {
                for x in 0..1 << xb {
                    t[t_index(Variant::Plain, m, f, g, x)] = F64((1 + g * 7 + f * 3 + x) as u64);
                }
            }
        }
        put_b1(Variant::Plain, m, &mut t, [F64(1), F64(2), F64(3)]);
        let lane = t.len() / 64;
        for (l, shape) in t_shapes(Variant::Plain, m).into_iter().enumerate() {
            let words = &t[l * lane..(l + 1) * lane];
            assert!(has_shape(words, shape), "plain T's lane {l}: {shape:?}");
            assert_eq!(shape == LaneShape::Zero, words.iter().all(|w| w.is_zero()), "plain T's lane {l}");
        }
        let data: Vec<F64> = (0..1u64 << 14).map(|i| F64(i * 31 + 5)).collect();
        let w = committed_witness(&data, &key);
        let n = (4 * data.len()).trailing_zeros() as usize;
        let shapes = w_lane_shapes(n);
        let lane = 1usize << (n - pcs_claim::LANE_FOLD);
        assert_eq!(shapes.len() * lane, w.len(), "a shape a committed lane");
        for (l, &shape) in shapes.iter().enumerate() {
            assert!(
                has_shape(&w[l * lane..(l + 1) * lane], shape),
                "W's lane {l}: {shape:?}"
            );
        }
    }
}
