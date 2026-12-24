module

public import Pi2.Complete.Algebra.QPoly

/-!
# `Q`'s slots

`Spec.Pi2.quotientWords`: slot `s + 4e` holds limb `e` of `H = mul_x(h)` (`s = 0`), of `q`'s low and high halves
(`s = 1, 2`), and zeros (`s = 3`, limb code `3`). So the verifier's slot polynomials (`Pi2.Sound.slotPoly`, the limbs on
`1, Y, Y², Y³`) are `novE m (mul_x(h))`, `q`'s halves (`A = A₀ + Z_V A₁ = q`) and zero.
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound Membership.Completeness.Novel

theorem bitsToNat_eq_cubeIdx {m : Nat} (b : Fin m → Bool) :
    LeanVM.Protocol.Whir.bitsToNat b = Membership.Claims.cubeIdx b := by
  unfold LeanVM.Protocol.Whir.bitsToNat Membership.Claims.cubeIdx
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases b k <;> simp

/-- A table read through `bitsToNat` is its novel-basis polynomial. -/
theorem tablePoly_bits {m : Nat} (f : Nat → E) :
    QuotientSecurity.tablePoly (fun b : Fin m → Bool ↦ f (LeanVM.Protocol.Whir.bitsToNat b)) = nov 0 m f := by
  simp only [bitsToNat_eq_cubeIdx]
  exact tablePoly_cube f

/-- An element of `E` from its limbs: `c₀ + Y c₁ + Y² c₂`. -/
theorem E_limbs (x : E) : x = ofK (Membership.limbOf x 0) + yE * ofK (Membership.limbOf x 1) +
    yE ^ 2 * ofK (Membership.limbOf x 2) := by
  refine E.ext_c ?_ ?_ ?_ <;> simp [Membership.limbOf, yE, E.mul_def, pow_two, E.add_def, ofK_def]

/-- **Three limbs' polynomials on `1, Y, Y²` are the polynomial of the elements.** -/
theorem nov_limbs (m : Nat) (a : Nat → E) :
    ∑ e ∈ range 3, C (yE ^ e) * nov 0 m (fun k ↦ ofK (Membership.limbOf (a k) e)) = nov 0 m a := by
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, pow_one, ← nov_smul, ← nov_add]
  exact nov_congr 0 m fun k _ ↦ (E_limbs (a k)).symm

/-- The elements slot `s` of `Q` holds (limb by limb). -/
def slotElem (m : Nat) (hC qC : Array E) (s k : Nat) : E :=
  if s = 0 then (Membership.mulX hC).getD k 0
  else if s = 1 ∨ s = 2 then qC.getD ((s - 1) * 2 ^ m + k) 0 else 0

theorem quotientWords_getD (m : Nat) (hC qC : Array E) {k s e : Nat} (hk : k < 2 ^ m) (hs : s < 4) (he : e < 4) :
    (quotientWords m hC qC).getD (k + 2 ^ m * (s + 4 * e)) 0 =
      if e < 3 then Membership.limbOf (slotElem m hC qC s k) e else 0 := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hj : k + 2 ^ m * (s + 4 * e) < 16 * 2 ^ m := by
    have : s + 4 * e ≤ 15 := by omega
    calc k + 2 ^ m * (s + 4 * e) < 2 ^ m + 2 ^ m * (s + 4 * e) := by omega
      _ = 2 ^ m * (s + 4 * e + 1) := by ring
      _ ≤ 2 ^ m * 16 := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * 2 ^ m := by ring
  have hdiv : (k + 2 ^ m * (s + 4 * e)) / 2 ^ m = s + 4 * e := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hk, zero_add]
  have hmod : (k + 2 ^ m * (s + 4 * e)) % 2 ^ m = k := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  unfold quotientWords
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hj, ↓reduceDIte, Option.getD_some, hdiv, hmod]
  have h4 : (s + 4 * e) / 4 = e := by omega
  have h4' : (s + 4 * e) % 4 = s := by omega
  rw [h4, h4']
  unfold slotElem
  by_cases he3 : e < 3
  · rw [ite_eq_left he3]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;> simp [he3, Membership.limbOf]
  · rw [ite_eq_right he3]
    simp [he3]

/-- **Slot `s`'s polynomial** of a table holding `Q`'s words. -/
theorem slotPoly_quotient (m : Nat) (hC qC : Array E) (L : List K)
    (hL : ∀ j < 16 * 2 ^ m, L.getD j 0 = (quotientWords m hC qC).getD j 0) {s : Nat} (hs : s < 4) :
    slotPoly m (tableOf L) s = nov 0 m (slotElem m hC qC s) := by
  unfold slotPoly
  rw [show (4 : Nat) = 3 + 1 from rfl, sum_range_succ, ← nov_limbs m (slotElem m hC qC s)]
  have hterm : ∀ e < 4, QuotientSecurity.tablePoly (fun b : Fin m → Bool ↦
      tableOf L (LeanVM.Protocol.Whir.bitsToNat b + 2 ^ m * (s + 4 * e))) =
      nov 0 m (fun k ↦ ofK (if e < 3 then Membership.limbOf (slotElem m hC qC s k) e else 0)) := by
    intro e he
    rw [tablePoly_bits (fun k ↦ tableOf L (k + 2 ^ m * (s + 4 * e)))]
    refine nov_congr 0 m fun k hk ↦ ?_
    have hj : k + 2 ^ m * (s + 4 * e) < 16 * 2 ^ m := by
      have : s + 4 * e ≤ 15 := by omega
      calc k + 2 ^ m * (s + 4 * e) < 2 ^ m + 2 ^ m * (s + 4 * e) := by omega
        _ = 2 ^ m * (s + 4 * e + 1) := by ring
        _ ≤ 2 ^ m * 16 := Nat.mul_le_mul_left _ (by omega)
        _ = 16 * 2 ^ m := by ring
    rw [tableOf, hL _ hj, quotientWords_getD m hC qC hk hs he]
  rw [hterm 3 (by norm_num), sum_congr rfl fun e he ↦ by rw [hterm e (by have := mem_range.mp he; omega)]]
  have h3 : nov 0 m (fun k ↦ ofK (if 3 < 3 then Membership.limbOf (slotElem m hC qC s k) 3 else 0)) = 0 := by
    simp only [lt_self_iff_false, ↓reduceIte]
    simp [nov]
  rw [h3, mul_zero, add_zero]
  refine sum_congr rfl fun e he ↦ ?_
  have he3 : e < 3 := mem_range.mp he
  simp only [he3, ↓reduceIte]

end Pi2.Complete.Alg

end
