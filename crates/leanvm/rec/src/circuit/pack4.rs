// Part of this repository. The round constants, rotations and lane permutation are Keccak's (FIPS 202), as in
// leanVM's `keccak256` (`primitives::hash`). MIT OR Apache-2.0; see AGENTS.md.
//! **Two Keccak-f instances a cell, at degree 3** (`notes/x6h-arith.md`): the algebra of a packed χ and its tests.
//!
//! A cell holds the same state bit of two independent permutations `A`, `B` as an element of `GF(4) ⊂ K`,
//! `a = a_A·ω + a_B` (`ω² + ω + 1 = 0`). XOR is `K`'s addition, so θ and ι are unchanged (ι's one is `ω² = ω + 1`,
//! both bits set), and ρπ is wiring. The bitwise AND of two packed cells is no polynomial of degree 2, and with
//! the same packing on both sides it has degree 4; **with the two instances swapped on the output it has degree 3**:
//!
//! `swap_and(a, b) = a_A b_A + ω·a_B b_B = ω·ab + ω²·ab(a + b)`, and `swap(a) = a_A + ω·a_B = ω·a²`,
//!
//! so `χ'(a, b, c) = swap(a) + swap_and(b + ω², c) = ω·(a² + c² + bc) + ω²·(b²c + bc²)` is χ on both instances, its
//! output in the swapped packing. The formula is symmetric in the instances, so the next round applies the same one
//! (the packing alternates; 24 rounds: an even number of swaps). A cell is in `GF(4)` by induction: inputs are
//! packed from bits, and every formula has its coefficients in `GF(4)`.

use leanvm_statement::field::K;

/// `ω`, a primitive cube root of unity of `K = GF(2^64)`: `g^((2^64 − 1)/3)` for the first `g` that gives one.
pub fn omega() -> K {
    let e = u64::MAX / 3;
    for g in 2u64.. {
        let (mut acc, mut base) = (K(1), K(g));
        for i in 0..64 {
            if e >> i & 1 == 1 {
                acc = acc * base;
            }
            base = base.square();
        }
        if acc != K(1) {
            assert_eq!(acc * acc + acc + K(1), K(0));
            return acc;
        }
    }
    unreachable!()
}

/// The cell of the bits `(a, b)` of the two instances: `a·ω + b`.
pub fn pack(w: K, a: bool, b: bool) -> K {
    K(a as u64) * w + K(b as u64)
}

/// The bits of a cell of `GF(4)`, each a polynomial of degree 2 of the cell (`a_A = c + c²`, `a_B = ω²·c + ω·c²`).
pub fn unpack(w: K, c: K) -> (K, K) {
    let c2 = c.square();
    (c + c2, w.square() * c + w * c2)
}

/// `χ'`: χ on both instances of `(a, b, c)` (`a ⊕ (¬b ∧ c)`), the output's instances swapped. Degree 3, coefficients
/// in `GF(4)`: the terms a row's formula holds (two squares, one product, two cubic terms).
pub fn chi_swapped(w: K, a: K, b: K, c: K) -> K {
    let bc = b * c;
    w * (a.square() + c.square() + bc) + w.square() * bc * (b + c)
}

#[cfg(test)]
mod tests {
    use primitives::hash::{PI, RC, RHO, keccak_f};

    use super::*;

    fn xorshift(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    /// `swap_and` and `χ'` on every input of `GF(4)`: the componentwise AND and χ, swapped; the unpacking.
    #[test]
    fn chi_swapped_is_chi_on_both_instances() {
        let w = omega();
        let bits = [(false, false), (false, true), (true, false), (true, true)];
        for &(a0, a1) in &bits {
            let a = pack(w, a0, a1);
            assert_eq!(unpack(w, a), (K(a0 as u64), K(a1 as u64)));
            // swap(a) = ω a².
            assert_eq!(w * a.square(), pack(w, a1, a0));
            for &(b0, b1) in &bits {
                let b = pack(w, b0, b1);
                // XOR is the addition.
                assert_eq!(a + b, pack(w, a0 ^ b0, a1 ^ b1));
                // swap_and(a, b) = ω ab + ω² ab(a + b).
                assert_eq!(w * a * b + w.square() * a * b * (a + b), pack(w, a1 & b1, a0 & b0));
                for &(c0, c1) in &bits {
                    let c = pack(w, c0, c1);
                    let chi = |x: bool, y: bool, z: bool| x ^ (!y & z);
                    assert_eq!(chi_swapped(w, a, b, c), pack(w, chi(a1, b1, c1), chi(a0, b0, c0)));
                }
            }
        }
    }

    /// The same packing on both sides needs degree 4: the coefficient of `a²b²` in `ω·a_A b_A + a_B b_B` is
    /// `ω·1 + ω²` = 1 (`a_A = a + a²`, `a_B = ω²a + ωa²`), and in the swapped `a_A b_A + ω·a_B b_B` it is
    /// `1 + ω·ω² = 0`.
    #[test]
    fn the_unswapped_and_has_degree_four() {
        let w = omega();
        assert_eq!(w + w * w, K(1));
        assert_eq!(K(1) + w * (w * w), K(0));
    }

    /// Keccak-f\[1600\] on two random states at once, in packed cells with `χ'` alone, against the reference.
    #[test]
    fn packed_keccak_f_is_two_permutations() {
        let w = omega();
        let one = w.square();
        let mut seed = 0x243f_6a88_85a3_08d3u64;
        for _ in 0..4 {
            let mut sa = [0u64; 25];
            let mut sb = [0u64; 25];
            for l in 0..25 {
                sa[l] = xorshift(&mut seed);
                sb[l] = xorshift(&mut seed);
            }
            // Cell `64·lane + z`.
            let mut s: Vec<K> = (0..1600)
                .map(|i| pack(w, sa[i / 64] >> (i % 64) & 1 == 1, sb[i / 64] >> (i % 64) & 1 == 1))
                .collect();
            for rc in RC {
                // θ: additions of cells.
                let mut t = s.clone();
                for z in 0..64 {
                    let col = |x: usize, z: usize| (0..5).fold(K(0), |acc, y| acc + s[64 * (x % 5 + 5 * y) + z % 64]);
                    for x in 0..5 {
                        let d = col(x + 4, z) + col(x + 1, z + 63);
                        for y in 0..5 {
                            t[64 * (x + 5 * y) + z] = t[64 * (x + 5 * y) + z] + d;
                        }
                    }
                }
                // ρπ: wiring.
                let mut b = vec![K(0); 1600];
                for l in 0..25 {
                    for z in 0..64 {
                        b[64 * PI[l] + (z + RHO[l] as usize) % 64] = t[64 * l + z];
                    }
                }
                // χ' (the instances swap) and ι (ω²: the bit set in both).
                for y in 0..5 {
                    for x in 0..5 {
                        for z in 0..64 {
                            let at = |x: usize| b[64 * (x % 5 + 5 * y) + z];
                            let mut v = chi_swapped(w, at(x), at(x + 1), at(x + 2));
                            if x == 0 && y == 0 && rc >> z & 1 == 1 {
                                v = v + one;
                            }
                            s[64 * (x + 5 * y) + z] = v;
                        }
                    }
                }
            }
            keccak_f(&mut sa);
            keccak_f(&mut sb);
            // 24 rounds: an even number of swaps, the packing is the input's.
            for i in 0..1600 {
                let (a, b) = unpack(w, s[i]);
                assert_eq!(a, K(sa[i / 64] >> (i % 64) & 1));
                assert_eq!(b, K(sb[i / 64] >> (i % 64) & 1));
            }
        }
    }
}
