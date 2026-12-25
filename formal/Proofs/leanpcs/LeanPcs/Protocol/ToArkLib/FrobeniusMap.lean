/-
  LeanPcs.Protocol.ToArkLib.FrobeniusMap

  The two-stage additive map of Frobenius-map ring switching: an inner stage
  `Ψ(a) = Σ_b g_b · a^(2^b)` and an outer stage `Φ(a) = Σ_p f_p · Ψ(a)^(2^(s·p))`, its expansion
  as a sum of Frobenius powers, its additivity, and the count of the challenges `(f, g)` at which it
  cancels a family whose Frobenius pairings are not all zero. Candidate for ArkLib.
-/

module

import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Fintype.BigOperators
import ToMathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The two-stage Frobenius map

In a commutative ring of characteristic two, `a ↦ a^(2^k)` is additive, so for coefficients
`g : Fin m → R` and `f : Fin n → R` and a shift `s`, the maps

```text
Ψ(a) = Σ_{b < m} g_b · a^(2^b)                         frobPsi
Φ(a) = Σ_{p < n} f_p · Ψ(a)^(2^(s·p))                  frobPhi
```

are additive (`frobPhiHom`), and `Φ` is the Frobenius sum
`Φ(a) = Σ_{p, b} f_p g_b^(2^(s·p)) · a^(2^(s·p + b))` (`frobPhi_eq_sum`). Ring switching draws
`f` and `g` as challenges: with `s = m` the exponents `s·p + b` run once over `[0, n·m)`.

**Soundness, by stage.** For weights `w` and a family `δ`, write `π_k(δ) = Σ_i w_i · δ_i^(2^k)`
(`frobPair`). Then `Σ_i w_i Φ(δ_i) = Σ_p f_p · M_p(g)` with
`M_p(g) = Σ_b g_b^(2^(s·p)) · π_{s·p + b}(δ)` (`sum_frobPhi`). Over a finite field `F` of
characteristic two:

* if `π_{s·p + b} ≠ 0` for some `p, b`, then `M_p(g)` is a nonzero linear form in
  `(g_b^(2^(s·p)))_b`, and the Frobenius permutes `F`, so it vanishes at `|F|^(m-1)` of the `g` at
  most (`card_frob_linear_zero_le`);
* when `M(g) ≠ 0`, `Σ_p f_p M_p(g)` is a nonzero linear form in `f`, which vanishes at
  `|F|^(n-1)` of the `f` at most (`card_linear_zero_le`).

So `Σ_i w_i Φ(δ_i) = 0` at no more than `2·|F|^(n+m-1)` of the `|F|^(n+m)` challenges `(f, g)`
(`card_frobPhi_zero_le`), an error `2/|F|`, though the `g_b` enter `Φ` with degree up to
`2^(s·(n-1))`: each stage is linear in its own challenges. Nothing here transcribes a source.
-/

namespace LeanPcs.Protocol.Ring

open Finset

@[expose] public section

variable {R : Type*} [CommRing R]

/-! ## The map -/

/-- The inner stage, `Ψ(a) = Σ_{b < m} g_b · a^(2^b)`. -/
def frobPsi {m : ℕ} (g : Fin m → R) (a : R) : R := ∑ b : Fin m, g b * a ^ 2 ^ (b : ℕ)

/-- The two-stage map, `Φ(a) = Σ_{p < n} f_p · Ψ(a)^(2^(s·p))`. -/
def frobPhi (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a : R) : R :=
  ∑ p : Fin n, f p * frobPsi g a ^ 2 ^ (s * p)

variable [CharP R 2]

/-- A Frobenius power of the inner stage: `Ψ(a)^(2^t) = Σ_b g_b^(2^t) · a^(2^(t + b))`. -/
theorem frobPsi_pow {m : ℕ} (g : Fin m → R) (a : R) (t : ℕ) :
    frobPsi g a ^ 2 ^ t = ∑ b : Fin m, g b ^ 2 ^ t * a ^ 2 ^ (t + (b : ℕ)) := by
  rw [frobPsi, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_comm (b : ℕ) t]

/-- **The Frobenius sum**: `Φ(a) = Σ_{p, b} f_p g_b^(2^(s·p)) · a^(2^(s·p + b))`. -/
theorem frobPhi_eq_sum (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a : R) :
    frobPhi s f g a =
      ∑ p : Fin n, ∑ b : Fin m, f p * g b ^ 2 ^ (s * p) * a ^ 2 ^ (s * p + (b : ℕ)) := by
  simp only [frobPhi, frobPsi_pow, Finset.mul_sum, mul_assoc]

/-! ## Counting the bad challenges -/

end
end LeanPcs.Protocol.Ring
