// Part of this repository: leanVM c445e3d5's batched Keccak (https://github.com/leanEthereum/leanVM, commit
// c445e3d51a5a85031df47240595698f3b24897bf, crates/primitives/src/hash.rs), MIT OR Apache-2.0 (see AGENTS.md),
// pruned to the one form leanVM's `keccak256` (7ded2a60) lacks: SHAKE256 read to 320 bits, batched, continued from a
// sponge state. Kept from that file, with this repository's changes to it: the lane trait and its permutation, the
// AVX2, AVX-512 (its words transposed in registers) and NEON (with a third scalar input) backends. Removed: Keccak-256,
// the scalar permutation and everything else `keccak256` has.
//! leanPCS's leaf and node hash, SHAKE256 read to 320 bits, batched: `LANES` equal-length inputs hashed together with
//! the state transposed across lanes (state lane `i` one vector holding that lane of every input), continued from a
//! sponge state that has absorbed whole blocks (`keccak256::zero_prefix_state`: the leading zero blocks a leaf shares
//! with every other, absorbed once).
//!
//! `keccak256`'s batched SHAKE256 (`shake256_hash_many`) starts from the zero state only, and is slower on inputs of
//! more than a block (5 to 7%, 384 to 512 bytes, AVX-512): its absorb gathers the inputs' words where this one
//! transposes them in registers.

use primitives::hash::{END_BIT, RATE, RC, STATE_LANES, keccak_f};

/// The rate in lanes.
const RATE_LANES: usize = RATE / 8;

/// SHAKE256's suffix, the byte XORed right after the message (FIPS 202's `1111` and the padding's first bit).
const SHAKE_PAD_FIRST: u8 = 0x1F;

/// The bytes of a digest: five lanes.
pub const OUT: usize = 40;

/// One state lane across all inputs of a batch: a vector of `WIDTH` 64-bit
/// lanes. The permutation is written once over this trait, so each backend
/// supplies only XOR, the χ step and the rotations.
///
/// # Safety
///
/// `load` and `store` take raw pointers to `WIDTH` contiguous `u64`, and
/// implementors may use unaligned vector accesses, so callers must keep those
/// `WIDTH` elements in bounds.
trait Lanes64: Copy {
    const WIDTH: usize;

    /// # Safety
    /// `p` must be valid for reads of `WIDTH` `u64`.
    unsafe fn load(p: *const u64) -> Self;
    /// # Safety
    /// `p` must be valid for writes of `WIDTH` `u64`.
    unsafe fn store(self, p: *mut u64);

    fn splat(x: u64) -> Self;
    fn xor(self, o: Self) -> Self;
    /// Rotate every lane left by `N`, `0 <= N < 64`.
    fn rotl<const N: i32>(self) -> Self;
    /// χ on one lane: `a ⊕ (¬b ∧ c)`.
    fn chi(a: Self, b: Self, c: Self) -> Self;

    #[inline(always)]
    fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
        a.xor(b).xor(c).xor(d).xor(e)
    }
    /// θ's column effect: `c_prev ⊕ rotl(c_next, 1)`.
    #[inline(always)]
    fn theta_d(c_prev: Self, c_next: Self) -> Self {
        c_prev.xor(c_next.rotl::<1>())
    }
    /// The 24 rounds over this lane type: [`permute`], unless the backend schedules its own.
    #[inline(always)]
    fn permute(a: &mut [Self; STATE_LANES]) {
        permute(a);
    }
    /// XOR the `n` (at most [`RATE_LANES`]) little-endian words at byte `off` of each of the `WIDTH` inputs into
    /// the lanes `st[..n]`, input `l` into vector lane `l`: by default through a buffer the words are written to
    /// one at a time, unless the backend transposes them in registers.
    ///
    /// # Safety
    ///
    /// `inputs.len() == WIDTH`, and every input is valid for `off + 8 * n` readable bytes.
    #[inline(always)]
    unsafe fn absorb_words(st: &mut [Self; STATE_LANES], inputs: &[*const u8], off: usize, n: usize) {
        // `buf[w * WIDTH + l]` is input `l`'s word `w`.
        let mut buf = [0u64; RATE_LANES * MAX_WIDTH];
        for (l, &input) in inputs.iter().enumerate() {
            for w in 0..n {
                // SAFETY: the word lies inside the input's readable bytes, as the caller vouches.
                let word = unsafe { input.add(off + 8 * w).cast::<u64>().read_unaligned() };
                buf[w * Self::WIDTH + l] = u64::from_le(word);
            }
        }
        for (w, lane) in st[..n].iter_mut().enumerate() {
            // SAFETY: `buf` holds RATE_LANES * MAX_WIDTH >= (w + 1) * WIDTH words.
            *lane = lane.xor(unsafe { Self::load(buf.as_ptr().add(w * Self::WIDTH)) });
        }
    }
}

/// The 24 rounds, over any lane type. Straight-line, so every rotation is an
/// immediate and every lane index a register.
///
/// ρ and π are written by output row, χ takes the rows in turn, and the next round's column
/// parities accumulate from the lanes χ writes. Both x86 backends schedule this order better than
/// one that forms every lane before χ and every parity after it.
#[inline(always)]
fn permute<S: Lanes64>(a: &mut [S; STATE_LANES]) {
    let mut c: [S; 5] = std::array::from_fn(|x| S::xor5(a[x], a[x + 5], a[x + 10], a[x + 15], a[x + 20]));
    for &rc in &RC {
        let d: [S; 5] = std::array::from_fn(|x| S::theta_d(c[(x + 4) % 5], c[(x + 1) % 5]));
        let th = |i: usize| a[i].xor(d[i % 5]);
        // Row `y` holds the lanes π sends there, each rotated by its `RHO`.
        #[rustfmt::skip]
        let rows: [[S; 5]; 5] = [
            [th(0), th(6).rotl::<44>(), th(12).rotl::<43>(), th(18).rotl::<21>(), th(24).rotl::<14>()],
            [th(3).rotl::<28>(), th(9).rotl::<20>(), th(10).rotl::<3>(), th(16).rotl::<45>(), th(22).rotl::<61>()],
            [th(1).rotl::<1>(), th(7).rotl::<6>(), th(13).rotl::<25>(), th(19).rotl::<8>(), th(20).rotl::<18>()],
            [th(4).rotl::<27>(), th(5).rotl::<36>(), th(11).rotl::<10>(), th(17).rotl::<15>(), th(23).rotl::<56>()],
            [th(2).rotl::<62>(), th(8).rotl::<55>(), th(14).rotl::<39>(), th(15).rotl::<41>(), th(21).rotl::<2>()],
        ];
        for (y, &[b0, b1, b2, b3, b4]) in rows.iter().enumerate() {
            let mut row = [
                S::chi(b0, b1, b2),
                S::chi(b1, b2, b3),
                S::chi(b2, b3, b4),
                S::chi(b3, b4, b0),
                S::chi(b4, b0, b1),
            ];
            if y == 0 {
                row[0] = row[0].xor(S::splat(rc));
            }
            for x in 0..5 {
                a[5 * y + x] = row[x];
                c[x] = if y == 0 { row[x] } else { c[x].xor(row[x]) };
            }
        }
    }
}

/// A single lane: the scalar permutation, and the portable batched backend.
impl Lanes64 for u64 {
    const WIDTH: usize = 1;

    #[inline(always)]
    unsafe fn load(p: *const u64) -> Self {
        unsafe { p.read_unaligned() }
    }
    #[inline(always)]
    unsafe fn store(self, p: *mut u64) {
        unsafe { p.write_unaligned(self) }
    }
    #[inline(always)]
    fn splat(x: u64) -> Self {
        x
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        self ^ o
    }
    #[inline(always)]
    fn rotl<const N: i32>(self) -> Self {
        self.rotate_left(N as u32)
    }
    #[inline(always)]
    fn chi(a: Self, b: Self, c: Self) -> Self {
        a ^ (!b & c)
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod x86 {
    use super::Lanes64;
    use core::arch::x86_64::*;

    /// AVX2: four lanes. No 64-bit rotate before AVX-512, so a rotation is a
    /// shift pair, and χ is one `vpandn`.
    ///
    /// Unused by the library on an AVX-512 target (the dispatch is compile
    /// time), but always exercised by `every_backend_matches_scalar`.
    #[cfg_attr(target_feature = "avx512f", allow(dead_code))]
    #[derive(Clone, Copy)]
    pub(super) struct Avx2(__m256i);

    impl Lanes64 for Avx2 {
        const WIDTH: usize = 4;

        #[inline(always)]
        unsafe fn load(p: *const u64) -> Self {
            Self(unsafe { _mm256_loadu_si256(p.cast()) })
        }
        #[inline(always)]
        unsafe fn store(self, p: *mut u64) {
            unsafe { _mm256_storeu_si256(p.cast(), self.0) }
        }
        #[inline(always)]
        fn splat(x: u64) -> Self {
            Self(unsafe { _mm256_set1_epi64x(x as i64) })
        }
        #[inline(always)]
        fn xor(self, o: Self) -> Self {
            Self(unsafe { _mm256_xor_si256(self.0, o.0) })
        }
        #[inline(always)]
        fn rotl<const N: i32>(self) -> Self {
            if N == 0 {
                return self;
            }
            unsafe {
                let l = _mm256_sll_epi64(self.0, _mm_cvtsi32_si128(N));
                let r = _mm256_srl_epi64(self.0, _mm_cvtsi32_si128(64 - N));
                Self(_mm256_or_si256(l, r))
            }
        }
        #[inline(always)]
        fn chi(a: Self, b: Self, c: Self) -> Self {
            Self(unsafe { _mm256_xor_si256(a.0, _mm256_andnot_si256(b.0, c.0)) })
        }
    }

    /// AVX-512: eight lanes, a native rotate, and `vpternlogq` for both χ and
    /// the five-way column parity.
    #[cfg(target_feature = "avx512f")]
    #[derive(Clone, Copy)]
    pub(super) struct Avx512(__m512i);

    #[cfg(target_feature = "avx512f")]
    impl Lanes64 for Avx512 {
        const WIDTH: usize = 8;

        #[inline(always)]
        unsafe fn load(p: *const u64) -> Self {
            Self(unsafe { _mm512_loadu_si512(p.cast()) })
        }
        #[inline(always)]
        unsafe fn store(self, p: *mut u64) {
            unsafe { _mm512_storeu_si512(p.cast(), self.0) }
        }
        #[inline(always)]
        fn splat(x: u64) -> Self {
            Self(unsafe { _mm512_set1_epi64(x as i64) })
        }
        #[inline(always)]
        fn xor(self, o: Self) -> Self {
            Self(unsafe { _mm512_xor_si512(self.0, o.0) })
        }
        #[inline(always)]
        fn rotl<const N: i32>(self) -> Self {
            Self(unsafe { _mm512_rol_epi64::<N>(self.0) })
        }
        #[inline(always)]
        fn chi(a: Self, b: Self, c: Self) -> Self {
            // Truth table of `a ^ (!b & c)` over (a, b, c) = (0xF0, 0xCC, 0xAA).
            Self(unsafe { _mm512_ternarylogic_epi64::<0xD2>(a.0, b.0, c.0) })
        }
        #[inline(always)]
        fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
            unsafe {
                let t = _mm512_ternarylogic_epi64::<0x96>(a.0, b.0, c.0);
                Self(_mm512_ternarylogic_epi64::<0x96>(t, d.0, e.0))
            }
        }
        /// Eight words of every input at a time, loaded whole (masked past the `n`th) and transposed eight by
        /// eight in registers: no word goes through memory, where the vector loads would wait for the eight
        /// stores each of them reads to retire.
        #[inline(always)]
        unsafe fn absorb_words(st: &mut [Self; super::STATE_LANES], inputs: &[*const u8], off: usize, n: usize) {
            debug_assert_eq!(inputs.len(), 8);
            for w0 in (0..n).step_by(8) {
                let k = (n - w0).min(8);
                let mask = (((1u16 << k) - 1) & 0xFF) as u8;
                // SAFETY: the caller vouches for the first `n` words of every input, and a masked load reads
                // none of the others.
                let rows: [__m512i; 8] = std::array::from_fn(|l| unsafe {
                    _mm512_maskz_loadu_epi64(mask, inputs[l].add(off + 8 * w0).cast())
                });
                let cols = transpose_8x8(rows);
                for (lane, col) in st[w0..w0 + k].iter_mut().zip(cols) {
                    *lane = lane.xor(Self(col));
                }
            }
        }
    }

    /// The 8x8 transpose of 64-bit words: word `j` of row `i` to word `i` of row `j`.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    fn transpose_8x8(v: [__m512i; 8]) -> [__m512i; 8] {
        // SAFETY: the cfg enables avx512f.
        unsafe {
            // Per 128-bit lane j: [v_2p[2j], v_2p+1[2j]] in `lo[p]`, [v_2p[2j+1], v_2p+1[2j+1]] in `hi[p]`.
            let lo: [__m512i; 4] = std::array::from_fn(|p| _mm512_unpacklo_epi64(v[2 * p], v[2 * p + 1]));
            let hi: [__m512i; 4] = std::array::from_fn(|p| _mm512_unpackhi_epi64(v[2 * p], v[2 * p + 1]));
            // Row 2j (of `lo`) or 2j + 1 (of `hi`) is 128-bit lane j of the four pair registers, in order.
            let rows = |t: &[__m512i; 4]| {
                let (a, b) = (
                    _mm512_shuffle_i64x2::<0x44>(t[0], t[1]),
                    _mm512_shuffle_i64x2::<0x44>(t[2], t[3]),
                );
                let (c, d) = (
                    _mm512_shuffle_i64x2::<0xEE>(t[0], t[1]),
                    _mm512_shuffle_i64x2::<0xEE>(t[2], t[3]),
                );
                [
                    _mm512_shuffle_i64x2::<0x88>(a, b),
                    _mm512_shuffle_i64x2::<0xDD>(a, b),
                    _mm512_shuffle_i64x2::<0x88>(c, d),
                    _mm512_shuffle_i64x2::<0xDD>(c, d),
                ]
            };
            let (even, odd) = (rows(&lo), rows(&hi));
            [even[0], odd[0], even[1], odd[1], even[2], odd[2], even[3], odd[3]]
        }
    }
}

#[cfg(target_arch = "aarch64")]
mod arm {
    use super::{Lanes64, RC, STATE_LANES};
    use core::arch::aarch64::*;

    /// The 24 rounds, as [`super::permute`] computes them, but with every round written out
    /// straight-line (χ row by row, the parities after χ): over [`Pair`], LLVM keeps
    /// [`super::permute`]'s row loop and its branch on the row, which costs a quarter of the
    /// speed. θ's XOR and ρ's rotation need no special form: LLVM fuses them into one `XAR`.
    #[inline(always)]
    pub(super) fn permute<S: Lanes64>(a: &mut [S; STATE_LANES]) {
        let mut c: [S; 5] = std::array::from_fn(|x| S::xor5(a[x], a[x + 5], a[x + 10], a[x + 15], a[x + 20]));
        for &rc in &RC {
            let d: [S; 5] = std::array::from_fn(|x| S::theta_d(c[(x + 4) % 5], c[(x + 1) % 5]));
            let th = |i: usize| a[i].xor(d[i % 5]);
            // Row `y` holds the lanes π sends there, each rotated by its `RHO`.
            #[rustfmt::skip]
            let rows: [[S; 5]; 5] = [
                [th(0), th(6).rotl::<44>(), th(12).rotl::<43>(), th(18).rotl::<21>(), th(24).rotl::<14>()],
                [th(3).rotl::<28>(), th(9).rotl::<20>(), th(10).rotl::<3>(), th(16).rotl::<45>(), th(22).rotl::<61>()],
                [th(1).rotl::<1>(), th(7).rotl::<6>(), th(13).rotl::<25>(), th(19).rotl::<8>(), th(20).rotl::<18>()],
                [th(4).rotl::<27>(), th(5).rotl::<36>(), th(11).rotl::<10>(), th(17).rotl::<15>(), th(23).rotl::<56>()],
                [th(2).rotl::<62>(), th(8).rotl::<55>(), th(14).rotl::<39>(), th(15).rotl::<41>(), th(21).rotl::<2>()],
            ];
            macro_rules! chi_row {
                ($y:literal) => {{
                    let [b0, b1, b2, b3, b4] = rows[$y];
                    a[5 * $y] = S::chi(b0, b1, b2);
                    a[5 * $y + 1] = S::chi(b1, b2, b3);
                    a[5 * $y + 2] = S::chi(b2, b3, b4);
                    a[5 * $y + 3] = S::chi(b3, b4, b0);
                    a[5 * $y + 4] = S::chi(b4, b0, b1);
                }};
            }
            chi_row!(0);
            a[0] = a[0].xor(S::splat(rc));
            chi_row!(1);
            chi_row!(2);
            chi_row!(3);
            chi_row!(4);
            c = std::array::from_fn(|x| S::xor5(a[x], a[x + 5], a[x + 10], a[x + 15], a[x + 20]));
        }
    }

    /// NEON: two lanes. With the SHA3 extension, χ is one `BCAX`, the column
    /// parity two `EOR3` and θ's rotate-and-xor one `RAX1`.
    #[derive(Clone, Copy)]
    pub(super) struct Neon(uint64x2_t);

    impl Lanes64 for Neon {
        const WIDTH: usize = 2;

        #[inline(always)]
        unsafe fn load(p: *const u64) -> Self {
            Self(unsafe { vld1q_u64(p) })
        }
        #[inline(always)]
        unsafe fn store(self, p: *mut u64) {
            unsafe { vst1q_u64(p, self.0) }
        }
        #[inline(always)]
        fn splat(x: u64) -> Self {
            Self(unsafe { vdupq_n_u64(x) })
        }
        #[inline(always)]
        fn xor(self, o: Self) -> Self {
            Self(unsafe { veorq_u64(self.0, o.0) })
        }
        #[inline(always)]
        fn rotl<const N: i32>(self) -> Self {
            if N == 0 {
                return self;
            }
            unsafe {
                let l = vshlq_u64(self.0, vdupq_n_s64(N as i64));
                let r = vshlq_u64(self.0, vdupq_n_s64(N as i64 - 64));
                Self(vorrq_u64(l, r))
            }
        }
        #[inline(always)]
        fn chi(a: Self, b: Self, c: Self) -> Self {
            #[cfg(target_feature = "sha3")]
            {
                // BCAX(a, c, b) = a ^ (c & !b).
                Self(unsafe { vbcaxq_u64(a.0, c.0, b.0) })
            }
            #[cfg(not(target_feature = "sha3"))]
            {
                Self(unsafe { veorq_u64(a.0, vbicq_u64(c.0, b.0)) })
            }
        }
        #[cfg(target_feature = "sha3")]
        #[inline(always)]
        fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
            unsafe { Self(veor3q_u64(veor3q_u64(a.0, b.0, c.0), d.0, e.0)) }
        }
        #[cfg(target_feature = "sha3")]
        #[inline(always)]
        fn theta_d(c_prev: Self, c_next: Self) -> Self {
            Self(unsafe { vrax1q_u64(c_prev.0, c_next.0) })
        }
        #[inline(always)]
        fn permute(a: &mut [Self; STATE_LANES]) {
            permute(a);
        }
    }

    /// Two backends side by side, `A`'s inputs first, each step issued to both.
    ///
    /// `Pair<Neon, u64>` is the hybrid of Becker and Kannwischer ("Hybrid scalar/vector
    /// implementations of Keccak and SPHINCS+ on AArch64"): NEON alone saturates the core's four
    /// vector pipes (`BCAX` and `EOR3` issue at about three a cycle) and leaves most of its ten-wide
    /// dispatch and its integer ALUs idle, so a third input in general-purpose registers, interleaved
    /// with the two in the vector, costs less than a third more time: on an M4 Max, one permutation
    /// per input takes about 9% less than with NEON alone. A second scalar input, or a second NEON
    /// pair, runs out of registers and is slower.
    #[derive(Clone, Copy)]
    pub(super) struct Pair<A, B>(A, B);

    impl<A: Lanes64, B: Lanes64> Lanes64 for Pair<A, B> {
        const WIDTH: usize = A::WIDTH + B::WIDTH;

        #[inline(always)]
        unsafe fn load(p: *const u64) -> Self {
            unsafe { Self(A::load(p), B::load(p.add(A::WIDTH))) }
        }
        #[inline(always)]
        unsafe fn store(self, p: *mut u64) {
            unsafe {
                self.0.store(p);
                self.1.store(p.add(A::WIDTH));
            }
        }
        #[inline(always)]
        fn splat(x: u64) -> Self {
            Self(A::splat(x), B::splat(x))
        }
        #[inline(always)]
        fn xor(self, o: Self) -> Self {
            Self(self.0.xor(o.0), self.1.xor(o.1))
        }
        #[inline(always)]
        fn rotl<const N: i32>(self) -> Self {
            Self(self.0.rotl::<N>(), self.1.rotl::<N>())
        }
        #[inline(always)]
        fn chi(a: Self, b: Self, c: Self) -> Self {
            Self(A::chi(a.0, b.0, c.0), B::chi(a.1, b.1, c.1))
        }
        #[inline(always)]
        fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
            Self(A::xor5(a.0, b.0, c.0, d.0, e.0), B::xor5(a.1, b.1, c.1, d.1, e.1))
        }
        #[inline(always)]
        fn theta_d(c_prev: Self, c_next: Self) -> Self {
            Self(A::theta_d(c_prev.0, c_next.0), B::theta_d(c_prev.1, c_next.1))
        }
        #[inline(always)]
        fn permute(a: &mut [Self; STATE_LANES]) {
            permute(a);
        }
    }
}

/// The widest backend this build has.
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
type Backend = x86::Avx512;
#[cfg(all(target_arch = "x86_64", not(target_feature = "avx512f"), target_feature = "avx2"))]
type Backend = x86::Avx2;
#[cfg(target_arch = "aarch64")]
type Backend = arm::Pair<arm::Neon, u64>;
/// What takes a group too small for [`Backend`]: two inputs on NEON, a last one alone.
#[cfg(target_arch = "aarch64")]
type Narrow = arm::Neon;
#[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
type Backend = u64;

/// Inputs hashed together by the widest backend. [`shake320_many`] takes any count, the remainder one at a time.
pub const LANES: usize = Backend::WIDTH;

/// Widest batch any backend takes.
const MAX_WIDTH: usize = 8;

/// The digests of `S::WIDTH` inputs of `len` bytes starting at `inputs[l]`, from the shared sponge state `init`,
/// written consecutively to `out`.
///
/// # Safety
/// Every `inputs[l]` must be valid for `len` readable bytes, and `out` for `S::WIDTH * OUT` writable bytes.
#[inline(always)]
unsafe fn hash_group<S: Lanes64>(inputs: &[*const u8], len: usize, init: &[u64; STATE_LANES], out: *mut u8) {
    debug_assert_eq!(inputs.len(), S::WIDTH);
    let mut st: [S; STATE_LANES] = std::array::from_fn(|i| S::splat(init[i]));
    let (blocks, tail) = (len / RATE, len % RATE);
    for blk in 0..blocks {
        // SAFETY: the block lies inside the input's `len` bytes.
        unsafe { S::absorb_words(&mut st, inputs, blk * RATE, RATE_LANES) };
        S::permute(&mut st);
    }
    // The final block, read in place: its whole words, its last few bytes, then the padding, which every input
    // has in the same lanes.
    let (words, part) = (tail / 8, tail % 8);
    // SAFETY: the final block's whole words are the input's last `8 * words + part` bytes but `part`.
    unsafe { S::absorb_words(&mut st, inputs, blocks * RATE, words) };
    if part > 0 {
        // `buf[l]` is input `l`'s last bytes, as a little-endian word.
        let mut buf = [0u64; MAX_WIDTH];
        for (l, &input) in inputs.iter().enumerate() {
            // SAFETY: the final block is the input's last `tail` bytes.
            let byte = |j: usize| u64::from(unsafe { *input.add(blocks * RATE + 8 * words + j) }) << (8 * j);
            buf[l] = (0..part).fold(0, |acc, j| acc | byte(j));
        }
        // SAFETY: `buf` holds MAX_WIDTH >= WIDTH words.
        st[words] = st[words].xor(unsafe { S::load(buf.as_ptr()) });
    }
    st[words] = st[words].xor(S::splat(u64::from(SHAKE_PAD_FIRST) << (8 * part)));
    st[RATE_LANES - 1] = st[RATE_LANES - 1].xor(S::splat(END_BIT));
    S::permute(&mut st);
    // The first five lanes of every state, through a buffer.
    let mut lanes = [0u64; 5 * MAX_WIDTH];
    for (w, lane) in st[..5].iter().enumerate() {
        // SAFETY: `lanes` holds 5 * MAX_WIDTH >= (w + 1) * WIDTH words.
        unsafe { lane.store(lanes.as_mut_ptr().add(w * S::WIDTH)) };
    }
    for l in 0..S::WIDTH {
        for w in 0..5 {
            let bytes = lanes[w * S::WIDTH + l].to_le_bytes();
            // SAFETY: `l * OUT + 8 * w + 8 <= WIDTH * OUT`, which the caller vouches for.
            unsafe { out.add(l * OUT + 8 * w).copy_from_nonoverlapping(bytes.as_ptr(), 8) };
        }
    }
}

/// The digest of `data` continued from `state`, one input alone.
fn shake320_from_state(data: &[u8], state: &[u64; STATE_LANES]) -> [u8; OUT] {
    let mut state = *state;
    let (blocks, tail) = data.as_chunks::<RATE>();
    let absorb = |state: &mut [u64; STATE_LANES], block: &[u8]| {
        for (lane, word) in state.iter_mut().zip(block.as_chunks::<8>().0) {
            *lane ^= u64::from_le_bytes(*word);
        }
        keccak_f(state);
    };
    for block in blocks {
        absorb(&mut state, block);
    }
    let mut last = [0u8; RATE];
    last[..tail.len()].copy_from_slice(tail);
    last[tail.len()] ^= SHAKE_PAD_FIRST;
    last[RATE - 1] ^= 0x80;
    absorb(&mut state, &last);
    let mut out = [0u8; OUT];
    for (bytes, lane) in out.as_chunks_mut::<8>().0.iter_mut().zip(state) {
        *bytes = lane.to_le_bytes();
    }
    out
}

/// The batched sponge over one backend.
///
/// # Safety
/// `data.len() == n * len` and `out.len() == n * OUT` for some `n`.
#[inline(always)]
unsafe fn shake320_many_with<S: Lanes64>(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [u8]) {
    let n = out.len() / OUT;
    let groups = n / S::WIDTH;
    let mut ptrs = [core::ptr::null::<u8>(); MAX_WIDTH];
    for g in 0..groups {
        let base = g * S::WIDTH;
        for (l, slot) in ptrs[..S::WIDTH].iter_mut().enumerate() {
            *slot = data[(base + l) * len..].as_ptr();
        }
        // SAFETY: each pointer has `len` readable bytes, and the output window `[base, base + WIDTH)` is inside
        // `out`.
        unsafe { hash_group::<S>(&ptrs[..S::WIDTH], len, state, out.as_mut_ptr().add(base * OUT)) };
    }
    for i in groups * S::WIDTH..n {
        out[i * OUT..(i + 1) * OUT].copy_from_slice(&shake320_from_state(&data[i * len..(i + 1) * len], state));
    }
}

/// SHAKE256 read to 320 bits of each `len`-byte input of `data` continued from `state`, which has absorbed whole
/// blocks (`keccak256::zero_prefix_state`), into `out`, [`OUT`] bytes each: byte for byte the hash of each whole
/// image.
pub fn shake320_many(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [u8]) {
    let n = out.len() / OUT;
    assert_eq!(out.len(), n * OUT);
    assert_eq!(n.checked_mul(len), Some(data.len()), "`len`-byte inputs, one a digest");
    // SAFETY: the asserts pin the buffer sizes, and the backend is gated on the features its intrinsics need.
    #[cfg(not(target_arch = "aarch64"))]
    unsafe {
        shake320_many_with::<Backend>(data, len, state, out)
    };
    #[cfg(target_arch = "aarch64")]
    {
        let bulk = n / LANES * LANES;
        let (data, rest) = data.split_at(bulk * len);
        let (out, out_rest) = out.split_at_mut(bulk * OUT);
        // SAFETY: as above, for each part.
        unsafe {
            shake320_many_with::<Backend>(data, len, state, out);
            shake320_many_with::<Narrow>(rest, len, state, out_rest);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::hash::{shake256_hash_many, zero_prefix_state};

    fn pattern(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i.wrapping_mul(0x9E37_79B9) >> 7) as u8).collect()
    }

    /// `keccak256`'s SHAKE256 of each whole image: the zero blocks, then the input.
    fn reference(data: &[u8], len: usize, zero_blocks: usize) -> Vec<u8> {
        let n = data.len() / len;
        let full = zero_blocks * RATE + len;
        let mut images = vec![0u8; n * full];
        for i in 0..n {
            images[i * full + zero_blocks * RATE..(i + 1) * full].copy_from_slice(&data[i * len..(i + 1) * len]);
        }
        let mut out = vec![0u8; n * OUT];
        shake256_hash_many(&images, full, &mut out, OUT);
        out
    }

    /// Every count (whole groups and remainders), lengths around the rate's multiples and zero prefixes: the hash
    /// of the whole image, as `keccak256` computes it.
    #[test]
    fn batched_matches_the_whole_images() {
        for zero_blocks in [0, 1, 3] {
            let state = zero_prefix_state(zero_blocks);
            for len in [1, 7, 8, 40, 80, 135, 136, 137, 271, 272, 376, 512] {
                for n in [1, 2, 3, 7, 8, 9, 17] {
                    let data = pattern(n * len);
                    let mut out = vec![0u8; n * OUT];
                    shake320_many(&data, len, &state, &mut out);
                    assert_eq!(
                        out,
                        reference(&data, len, zero_blocks),
                        "len {len}, {n} inputs, {zero_blocks} zeros"
                    );
                }
            }
        }
    }

    /// Every backend this build has agrees with the scalar one.
    #[test]
    fn every_backend_matches_scalar() {
        fn check<S: Lanes64>() {
            let state = zero_prefix_state(2);
            for len in [5, 136, 300] {
                let data = pattern(S::WIDTH * 4 * len);
                let (mut a, mut b) = (vec![0u8; S::WIDTH * 4 * OUT], vec![0u8; S::WIDTH * 4 * OUT]);
                // SAFETY: `data` and the outputs hold `4 WIDTH` inputs and digests.
                unsafe {
                    shake320_many_with::<S>(&data, len, &state, &mut a);
                    shake320_many_with::<u64>(&data, len, &state, &mut b);
                }
                assert_eq!(a, b, "len {len}");
            }
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        check::<x86::Avx2>();
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        check::<x86::Avx512>();
        #[cfg(target_arch = "aarch64")]
        {
            check::<arm::Neon>();
            check::<arm::Pair<arm::Neon, u64>>();
        }
        check::<u64>();
    }
}
