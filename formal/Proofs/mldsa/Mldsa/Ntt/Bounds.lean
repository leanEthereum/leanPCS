-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ntt.Basic

/-! # The Rust's bounds of the lazy NTT

`gadgets.rs` gives every exponent integer bounds `[lo, hi]` and checks a relation `g^u = g^v` in `GF(2^64)^×` only
when both sides are within `(−2^62, 2^62)`, so that it is the integer identity `u = v`. The proof does not bound the
NTT's integers itself: it reads the builder's evaluated `ok` flag, which those checks set (`Mldsa.Link.spec_ntt`).
This module names the bounds the builder computes:

* `bdLayer`, `bdUpTo`: the bounds of every coefficient after each layer of `circuit.rs`'s `ntt` (`add`:
  `[lo_a, hi_a + 2^23 − 1]`; `sub_lazy`: `[lo_a + 2q − (2^23 − 1), hi_a + 2q]`, `t ∈ [0, 2^23 − 1]` from its 23 bits);
* `zIn`, `cIn`, `wIn`: the bounds of the three inputs `z + q`, `c`, `w + q` from their bits; `inputs_ok`: they start
  at `0` or above and end below `2^24`.
-/

@[expose] public section

namespace Mldsa.Ntt

/-- The Rust's bounds after one layer of `ntt`: a lower index gets `a + t`, an upper one `a + 2q − t`, with
`t ∈ [0, 2^23 − 1]`. -/
def bdLayer (l : ℕ) (B : Fin 256 → ℤ × ℤ) : Fin 256 → ℤ × ℤ := fun j =>
  if IsTop l j then ((B j).1, (B j).2 + (2 ^ 23 - 1))
  else ((get B (j - len l)).1 + 2 * q - (2 ^ 23 - 1), (get B (j - len l)).2 + 2 * q)

/-- The Rust's bounds after the first `n` layers, from the inputs' `B`. -/
def bdUpTo : ℕ → (Fin 256 → ℤ × ℤ) → Fin 256 → ℤ × ℤ
  | 0, B => B
  | n + 1, B => bdLayer n (bdUpTo n B)

open LeanPCS.Spec.Mldsa.Fips204 (gamma1 gamma2 beta)

/-- The Rust's bounds of `z`'s NTT inputs `z + q`: 20 bits of `z + (γ1 − β − 1)`, offset `q − (γ1 − β − 1)`. -/
def zIn : ℤ × ℤ := (q - ((gamma1 : ℤ) - beta - 1), q - ((gamma1 : ℤ) - beta - 1) + (2 ^ 20 - 1))

/-- The Rust's bounds of `c`'s NTT inputs (`0`, `1` or `q − 1`): bits of weights `1` and `q − 1`. -/
def cIn : ℤ × ℤ := (0, q)

/-- The Rust's bounds of `w`'s NTT inputs `w + q = q − γ2 + 2γ2 r1 + (r0 + γ2)`: 4 bits of `r1` (weights `2γ2 · 2^k`)
and 19 of `r0 + γ2`, offset `q − γ2`. -/
def wIn : ℤ × ℤ := (q - (gamma2 : ℤ), q - (gamma2 : ℤ) + 15 * (2 * gamma2) + (2 ^ 19 - 1))

/-- The three inputs' bounds start at `0` or above and end below `2^24`. -/
theorem inputs_ok : ∀ B ∈ [zIn, cIn, wIn], 0 ≤ B.1 ∧ B.2 ≤ 2 ^ 24 := by
  decide

end Mldsa.Ntt

end
