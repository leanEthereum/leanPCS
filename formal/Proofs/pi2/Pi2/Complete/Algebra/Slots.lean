module

public import Pi2.Complete.Algebra.QPoly

/-!
# `Q`'s slots

`Spec.Pi2.quotientWords`: the slot `slotOf s e` (role `s`'s slot among the four of the code `3 − e`, `roleSlot`)
holds limb `e` of `H = mul_x(h)` (`s = 0`, at `(1, 1)`), of `q`'s low and high halves (`s = 1, 2`, at `(1, 0)` and
`(0, 1)`), and zeros (`s = 3`, `G` at `(0, 0)`; the code `0`, `e = 3`). So the verifier's slot polynomials
(`Pi2.Sound.slotPoly`, the limbs on `1, Y, Y², Y³`) are `novE m (mul_x(h))`, `q`'s halves (`A = A₀ + Z_V A₁ = q`) and
zero.
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial Spec.Field Spec Spec.Pi2 Pi2.Piop Pi2.Sound Base.Novel LeanPcs.Common

theorem bitsToNat_eq_cubeIdx {m : Nat} (b : Fin m → Bool) :
    LeanPcs.Protocol.Whir.bitsToNat b = Base.Ntt.cubeIdx b := by
  unfold LeanPcs.Protocol.Whir.bitsToNat Base.Ntt.cubeIdx
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases b k <;> simp

/-- A table read through `bitsToNat` is its novel-basis polynomial. -/
theorem tablePoly_bits {m : Nat} (f : Nat → E) :
    QuotientSecurity.tablePoly (fun b : Fin m → Bool ↦ f (LeanPcs.Protocol.Whir.bitsToNat b)) = nov 0 m f := by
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

/-- A slot of `Q`'s sixteen. -/
theorem slotOf_lt {s e : Nat} (hs : s < 4) : slotOf s e < 16 := by
  have := roleSlot_lt hs; unfold slotOf; omega

/-- A word of a slot of `Q`'s sixteen is a word of `Q`. -/
theorem slot_word_lt {m k s e : Nat} (hk : k < 2 ^ m) (hs : s < 4) : k + 2 ^ m * slotOf s e < 16 * 2 ^ m := by
  have := slotOf_lt (e := e) hs
  calc k + 2 ^ m * slotOf s e < 2 ^ m + 2 ^ m * slotOf s e := by omega
    _ = 2 ^ m * (slotOf s e + 1) := by ring
    _ ≤ 2 ^ m * 16 := Nat.mul_le_mul_left _ (by omega)
    _ = 16 * 2 ^ m := by ring

theorem quotientWords_getD (m : Nat) (hC qC : Array E) {k s e : Nat} (hk : k < 2 ^ m) (hs : s < 4) (he : e < 4) :
    (quotientWords m hC qC).getD (k + 2 ^ m * slotOf s e) 0 =
      if e < 3 then Membership.limbOf (slotElem m hC qC s k) e else 0 := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hj := slot_word_lt (e := e) hk hs
  have hdiv : (k + 2 ^ m * slotOf s e) / 2 ^ m = slotOf s e := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hk, zero_add]
  have hmod : (k + 2 ^ m * slotOf s e) % 2 ^ m = k := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  unfold quotientWords
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hj, ↓reduceDIte, Option.getD_some, hdiv, hmod]
  unfold slotElem slotOf roleSlot
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
    simp [Membership.limbOf]

/-- **Slot `s`'s polynomial** of a table holding `Q`'s words. -/
theorem slotPoly_quotient (m : Nat) (hC qC : Array E) (L : List K)
    (hL : ∀ j < 16 * 2 ^ m, L.getD j 0 = (quotientWords m hC qC).getD j 0) {s : Nat} (hs : s < 4) :
    slotPoly m (tableOf L) s = nov 0 m (slotElem m hC qC s) := by
  unfold slotPoly
  rw [show (4 : Nat) = 3 + 1 from rfl, sum_range_succ, ← nov_limbs m (slotElem m hC qC s)]
  have hterm : ∀ e < 4, QuotientSecurity.tablePoly (fun b : Fin m → Bool ↦
      tableOf L (LeanPcs.Protocol.Whir.bitsToNat b + 2 ^ m * slotOf s e)) =
      nov 0 m (fun k ↦ ofK (if e < 3 then Membership.limbOf (slotElem m hC qC s k) e else 0)) := by
    intro e he
    rw [tablePoly_bits (fun k ↦ tableOf L (k + 2 ^ m * slotOf s e))]
    refine nov_congr 0 m fun k hk ↦ ?_
    rw [tableOf, hL _ (slot_word_lt hk hs), quotientWords_getD m hC qC hk hs he]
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
