module

public import Spec.Pi1.Domain
public import Pi1.Ids.Polys
public import Pi2.Piop.Basic
public import Pi2.Piop.Vanishing
public import LeanPcs.Field
public import CompPoly.Data.Nat.Bitwise

/-!
# The tags of `V_r`

The tag `ω_i` (`Spec.Pi1.tag`) is the point `Base.Heap.omega` of π2's Cantor basis in `E` (`ofK_tag`). Thus `ω`
adds on indices with disjoint bits, and `Π_(i < 2^r) (X + ω_i)` is the subspace polynomial `w_r`, which has
derivative `1`.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Finset Polynomial
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The tag `ω_i` is the point of position `i` of π2's Cantor basis in `E`. -/
theorem ofK_tag (i : ℕ) :
    ofK (Spec.Pi1.tag i) = Base.Heap.omega (Pi2.Piop.cantorBasis Pi2.Piop.cantorOK) i := by
  rw [← Pi2.Piop.omega_eq]
  show ofK _ = ofK _
  congr 1
  unfold Spec.Pi1.tag Spec.Pi2.point
  congr 1
  funext acc k
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  rfl

/-- The digit polynomial `w_r` is `S^r`. -/
theorem digitP_eq_digitPoly : ∀ r : ℕ, Pi1.Ids.digitP r = QuotientSecurity.digitPoly r
  | 0 => rfl
  | r + 1 => by
    rw [Pi1.Ids.digitP, QuotientSecurity.digitPoly, digitP_eq_digitPoly r, add_comp, X_pow_comp, X_comp, pow_two]

/-- `ω_(a + b) = ω_a + ω_b` for indices with disjoint bits. -/
theorem tag_add {a b : ℕ} (h : a &&& b = 0) : Spec.Pi1.tag (a + b) = Spec.Pi1.tag a + Spec.Pi1.tag b :=
  LeanVM.Parameters.ofK_injective (by
    rw [LeanVM.Parameters.ofK_add, ofK_tag, ofK_tag, ofK_tag, Nat.sum_of_and_eq_zero_is_xor h, Base.Heap.omega_xor])

/-- **The tags of `V_r` are the roots of `w_r`**: `Π_(i < 2^r) (X + ω_i) = w_r`, `w_0 = X`, `w_(l+1) = w_l² + w_l`. -/
theorem prod_tag_eq_digitP (r : ℕ) (hr : r ≤ 36) :
    ∏ i ∈ range (2 ^ r), (X + C (ofK (Spec.Pi1.tag i))) = Pi1.Ids.digitP r := by
  simp only [ofK_tag, digitP_eq_digitPoly]
  set B := Pi2.Piop.cantorBasis Pi2.Piop.cantorOK
  have hlt : ∀ i ∈ range (2 ^ r), i < 2 ^ Spec.Pi2.extBasis := fun i hi ↦
    (mem_range.mp hi).trans_le (Nat.pow_le_pow_right two_pos (by unfold Spec.Pi2.extBasis; omega))
  have hmonic : (∏ i ∈ range (2 ^ r), (X + C (Base.Heap.omega B i))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_X_add_C _
  have hdeg : (∏ i ∈ range (2 ^ r), (X + C (Base.Heap.omega B i))).natDegree = 2 ^ r := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_add_C _]
    simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]
  obtain ⟨hmonicW, hdegW⟩ := Pi2.Piop.digitPoly_monic (F := E) r
  refine eq_of_degree_sub_lt_of_eval_index_eq (s := range (2 ^ r)) (v := Base.Heap.omega B)
    (fun a ha b hb hab ↦ Base.Heap.omega_injOn B (hlt a ha) (hlt b hb) hab) ?_ fun i hi ↦ ?_
  · have h := degree_sub_lt_left
      (by rw [degree_eq_natDegree hmonic.ne_zero, degree_eq_natDegree hmonicW.ne_zero, hdeg, hdegW])
      hmonic.ne_zero (hmonic.leadingCoeff.trans hmonicW.leadingCoeff.symm)
    rw [degree_eq_natDegree hmonic.ne_zero, hdeg] at h
    rwa [card_range]
  · rw [eval_prod, prod_eq_zero hi (by simp only [eval_add, eval_X, eval_C, CharTwo.add_self_eq_zero]),
      QuotientSecurity.digitPoly_eval, Base.Heap.sq_iterate_omega B r (hlt i hi), Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (mem_range.mp hi), Base.Heap.omega_zero]

/-- The vanishing polynomial of `V_r` has derivative `1`. -/
theorem derivative_prod_tag (r : ℕ) (hr : r ≤ 36) :
    derivative (∏ i ∈ range (2 ^ r), (X + C (ofK (Spec.Pi1.tag i)))) = 1 := by
  rw [prod_tag_eq_digitP r hr, Pi1.Ids.derivative_digitP]

end Pi1.Proof

end
