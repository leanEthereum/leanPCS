module

public import Pi2.Complete.Algebra.HPoly
import Pi2.Sound.CircuitSetup
public import Pi2.Piop.Setting
import Pi2.Piop.Constants
public import LeanPCS.Spec.Pi2.Prover
import Base.Ntt.Novel

/-!
# `q` on the coset `D`

`D = β_(m+1) + V_(m+1)`, `2N` points off `V_m`: `Z_V` there is `β_1` or `β_1 + 1`, nonzero (`zv_dPoint`), so every
pair's denominator `Ẑ_s(x) + z_p` is nonzero there (`pairDen_ne`, `Pi2.Piop.pairIndicator`). The prover's `Ẑ_s`
(`zhats`, in `K`) is the verifier's `block_vanishing` (`zhats_getD`).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial Spec.Field Spec Spec.Pi2 Pi2.Piop Pi2.Sound Base.Ntt LeanPcs.Common

/-- `D`'s point `i`: `β_(m+1) + ω_i`. -/
def dPoint (m i : Nat) : K := extensionOffset m + point i

/-- The extension's offset is `β_(m+1)`. -/
theorem extensionOffset_eq (m : Nat) : extensionOffset m = Spec.Membership.betaAt (m + 1) := by
  unfold extensionOffset beta Spec.Membership.betaAt
  rw [beta_eq]

theorem betaAt_one_ne : Spec.Membership.betaAt 1 ≠ 0 ∧ Spec.Membership.betaAt 1 + 1 ≠ 0 := by
  decide +kernel

/-- **`Z_V` on `D`**: `w_m(β_(m+1) + ω_i) = β_1 + ω_(i >> m)`. -/
theorem zv_dPoint {m : Nat} (hm : m + 2 ≤ extBasis) {i : Nat} (hi : i < 2 ^ (m + 1)) :
    QuotientSecurity.sq^[m] (dPoint m i) = Spec.Membership.betaAt 1 + point (i >>> m) := by
  have hb : m + 2 ≤ Spec.Membership.basisSize := hm
  have hB2 : CantorUpTo (m + 2) := cantorUpTo hb
  have hB : CantorUpTo (m + 1) := cantorUpTo (by omega)
  unfold dPoint
  rw [QuotientSecurity.sq_iterate_add, extensionOffset_eq, ← S_eq_sq, iterate_betaAt hB2 (by omega),
    ite_eq_left (by omega), show m + 1 - m = 1 by omega, ← membership_point_eq,
    iterate_point hB (by omega) hi (by omega), membership_point_eq, Nat.shiftRight_eq_div_pow]

theorem zv_dPoint_ne {m : Nat} (hm : m + 2 ≤ extBasis) {i : Nat} (hi : i < 2 ^ (m + 1)) :
    QuotientSecurity.sq^[m] (dPoint m i) ≠ 0 := by
  rw [zv_dPoint hm hi]
  have hlt : i >>> m < 2 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hi)
  interval_cases h : i >>> m
  · rw [show point 0 = 0 by decide +kernel, add_zero]; exact betaAt_one_ne.1
  · rw [show point 1 = 1 by decide +kernel]; exact betaAt_one_ne.2

/-- `kE` commutes with iterating `S`. -/
theorem kE_sq_iterate (k : Nat) (x : K) : kE (QuotientSecurity.sq^[k] x) = QuotientSecurity.sq^[k] (kE x) :=
  Base.Novel.ofK_sq_iterate k x

/-- **`Z_V` is nonzero on `D`.** -/
theorem digitPoly_dPoint_ne {m : Nat} (hm : m + 2 ≤ extBasis) {i : Nat} (hi : i < 2 ^ (m + 1)) :
    (QuotientSecurity.digitPoly m : E[X]).eval (kE (dPoint m i)) ≠ 0 := by
  rw [QuotientSecurity.digitPoly_eval, ← kE_sq_iterate]
  intro h
  have h' : ofKHom (QuotientSecurity.sq^[m] (dPoint m i)) = ofKHom 0 := by rw [map_zero]; exact h
  exact zv_dPoint_ne hm hi (ofKHom.injective h')

/-- **Every pair's denominator is nonzero where `Z_V` is.** -/
theorem pairDen_ne {c : Circuit} (S : Shape c) {t : E} (ht : QuotientSecurity.sq^[c.logN] t ≠ 0) {p : Nat}
    (hp : p < c.pairs.size) : pairDen c t p ≠ 0 := by
  have hsh := S.shaped p hp
  rw [pairAt_eq c hp] at hsh
  obtain ⟨-, -, hI⟩ := pairIndicator cantorOK c S.logN_le_ext hp hsh (logRows_le_maxLogRows c hp)
  intro h0
  have := hI t
  have h0' : (blockVanishing (VerifierSpec.of c) t).getD ((VerifierSpec.of c).pairs.getD p default).logRows 0 +
      kE ((VerifierSpec.of c).pairs.getD p default).z = 0 := h0
  rw [h0', mul_zero] at this
  exact ht this.symm

/-! ## The prover's `Ẑ_s` -/

theorem foldPushK_eq (F : Nat → K → K) (x0 : K) (n : Nat) :
    (List.range n).foldl (fun zt j ↦ zt.push (F j zt.back!)) #[x0] =
      ((List.range (n + 1)).map (fun j ↦ Nat.rec x0 (fun j z ↦ F j z) j)).toArray := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      show List.range (n + 1 + 1) = List.range (n + 1) ++ [n + 1] from List.range_succ,
      List.map_append, List.map_singleton, ← List.push_toArray]
    congr 1
    show F n _ = F n _
    congr 1
    rw [Array.back!, getElem!_pos _ _ (by simp)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, List.size_toArray, List.length_map,
      List.length_range, Nat.add_sub_cancel]

/-- **The prover's `Ẑ_s(x)` is the verifier's at `x`**, entry `s ≤ max_log_rows`. -/
theorem zhats_getD (spec : VerifierSpec) (x : K) {s : Nat} (hs : s ≤ spec.maxLogRows) :
    kE ((zhats spec x).getD s 0) = (blockVanishing spec (kE x)).getD s 0 := by
  have e : zhats spec x = ((List.range (spec.maxLogRows + 1)).map
      (fun j ↦ Nat.rec x (fun j z ↦ z + spec.c.getD j 0 * (z * z)) j)).toArray :=
    foldPushK_eq (fun j z ↦ z + spec.c.getD j 0 * (z * z)) x spec.maxLogRows
  rw [e, blockVanishing_getD _ _ hs, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range (by omega), Option.map_some, Option.getD_some]
  clear e hs
  induction s with
  | zero => rfl
  | succ s ih =>
    show kE (_ + _ * (_ * _)) = seqOf _ _ s + _ * (seqOf _ _ s * seqOf _ _ s)
    rw [← ih]
    simp only [kE_eq_algebraMap, map_add, map_mul]

end Pi2.Complete.Alg

end
