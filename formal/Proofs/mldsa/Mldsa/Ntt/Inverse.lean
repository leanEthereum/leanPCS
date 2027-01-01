-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ntt.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Algorithm 42 inverts Algorithm 41 over `ZMod q`

Layer by layer: Algorithm 42's layer `l` undoes Algorithm 41's layer `l` up to a factor 2 (`inttLayer_nttLayer`),
because its `z = −zetas[2^(l+1) − 1 − b]` is the inverse of Algorithm 41's `zetas[2^l + b]` (`zetas_pair`:
`zetas[2^l + b] · zetas[2^(l+1) − 1 − b] ≡ −1`, the 255 pairs checked by the kernel). Eight layers give `256`, which
`f = 256⁻¹` cancels (`nInv_mul`): `intt_ntt`.
-/

@[expose] public section

namespace Mldsa.Ntt

/-- Algorithm 42's `zetas[2^(l+1) − 1 − b]` is minus the inverse of Algorithm 41's `zetas[2^l + b]`, for every block
`b` of every layer `l` (255 products, evaluated by the kernel). -/
theorem zetas_pair_nat : ∀ l < 8, ∀ b < 2 ^ l, zetas (2 ^ l + b) * zetas (2 ^ (l + 1) - 1 - b) % q = q - 1 := by
  decide +kernel

/-- `zetas_pair_nat` in `ZMod q`, at an index `j < 256` of layer `l < 8`. -/
theorem zetas_pair {l j : ℕ} (hl : l < 8) (hj : j < 256) :
    (zetas (zIdx l j) : ZMod q) * -(zetas (zIdxInv l j) : ZMod q) = 1 := by
  have h := zetas_pair_nat l hl _ (block_lt hl hj)
  have hq : (1 : ℕ) ≤ q := by decide
  have : ((zetas (zIdx l j) * zetas (zIdxInv l j) : ℕ) : ZMod q) = -1 := by
    rw [← ZMod.natCast_mod, zIdx, zIdxInv, h, Nat.cast_sub hq, ZMod.natCast_self]
    simp
  rw [mul_neg, ← Nat.cast_mul, this, neg_neg]

open LeanPCS.Spec.Mldsa.Fips204 (nInv) in
/-- `f · 2^8 = 1` in `ZMod q`, `f = 256⁻¹ mod q`. -/
theorem nInv_mul : (nInv : ZMod q) * 2 ^ 8 = 1 := by
  have h : (nInv * 256 : ℤ) % q = 1 := by decide
  have e := ZMod.intCast_mod (nInv * 256) q
  rw [h, Int.cast_one] at e
  rw [e]
  push_cast
  norm_num

section Ring

variable {R : Type*} [CommRing R]

/-- A layer of Algorithm 42 commutes with scalars. -/
theorem inttLayer_smul (l : ℕ) (c : R) (w : Fin 256 → R) : inttLayer l (c • w) = c • inttLayer l w := by
  funext j
  simp only [inttLayer, get, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Algorithm 42's layers commute with scalars. -/
theorem inttTail_smul (n : ℕ) (c : R) (w : Fin 256 → R) : inttTail n (c • w) = c • inttTail n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [inttTail, inttLayer_smul, ih]

end Ring

/-- Algorithm 42's layer `l < 8` undoes Algorithm 41's layer `l`, up to a factor 2. -/
theorem inttLayer_nttLayer {l : ℕ} (hl : l < 8) (w : Fin 256 → ZMod q) :
    inttLayer l (nttLayer l w) = (2 : ZMod q) • w := by
  funext j
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases ht : IsTop l j
  · obtain ⟨h1, h2, h3, -⟩ := top_geom hl j.isLt ht
    simp only [inttLayer, nttLayer, ht, h2, ↓reduceIte, get_lt _ h1, h3, Nat.add_sub_cancel, get_fin]
    ring
  · obtain ⟨h1, h2, h3, h4⟩ := bot_geom hl j.isLt ht
    have hlt : j.val - len l < 256 := by omega
    have hz := zetas_pair hl j.isLt
    simp only [inttLayer, nttLayer, ht, h2, ↓reduceIte, get_lt _ hlt, h3, Nat.sub_add_cancel h1,
      get_fin]
    linear_combination (2 * w j) * hz

/-- Algorithm 42's layers `n − 1, …, 0` undo Algorithm 41's first `n` layers up to `2^n`. -/
theorem inttTail_nttUpTo {n : ℕ} (hn : n ≤ 8) (w : Fin 256 → ZMod q) :
    inttTail n (nttUpTo n w) = (2 ^ n : ZMod q) • w := by
  induction n with
  | zero => simp [inttTail, nttUpTo]
  | succ n ih =>
    rw [nttUpTo, inttTail, inttLayer_nttLayer (by omega), inttTail_smul, ih (by omega), smul_smul, pow_succ']

/-- **Algorithm 42 inverts Algorithm 41**: `NTT⁻¹(NTT(w)) = w` over `ZMod q`. -/
theorem intt_ntt (w : Fin 256 → ZMod q) : intt (ntt w) = w := by
  funext j
  simp only [intt, ntt, inttTail_nttUpTo le_rfl, Pi.smul_apply, smul_eq_mul, ← mul_assoc, nInv_mul, one_mul]

end Mldsa.Ntt

end
