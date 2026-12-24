-- New here; `mle_insertNth` from b928045d:formal/legacy/PcsBridge5/PcsBridge5/Basic.lean (after Base's `mle_snoc`).
module

public import Membership.Claims.Cube
public import LeanVM.Pcs.Zk.Alg.Layout
public import Spec.Membership.Verifier

/-!
# A claim on words, as F1's multilinear extension

A leanPCS claim on `2^n` words holds (`Holds`) when the multilinear extension of the words (`multilinearEval`, word `i`
at the bits of `i`, bit `0` first) at the claim's point is its value. On a point of `n` coordinates that is Base's
`QuotientSecurity.mle` of the table `b ↦ ofK words[cubeIdx b]` (`multilinearEval_eq_mle`); a coordinate inserted
anywhere chooses between two halves of the table (`mle_insertNth`); at the point `w_k(s) / (1 + w_k(s))` the extension
of a table of novel-basis coefficients is its polynomial at `s`, scaled (`QuotientSecurity.mle_eq_tablePoly_eval`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Membership.Claims

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Complete
open QuotientSecurity

/-- **A claim holds of words**: the multilinear extension of the words at the claim's point is its value
(leanPCS's `PcsClaim.Holds` on a `Spec.Membership.Claim`). -/
def Holds {n : ℕ} (words : Vector K (2 ^ n)) (c : Spec.Membership.Claim) : Prop :=
  multilinearEval (words.toList.map ofK) c.point = c.value

/-- The table of words on the cube, in `E`. -/
def cubeTable {n : ℕ} (words : Vector K (2 ^ n)) (b : Fin n → Bool) : E :=
  ofK (words.get ⟨cubeIdx b, cubeIdx_lt b⟩)

/-- A sum over the first `2^m` numbers is a sum over the cube. -/
theorem sum_range_eq_sum_cube' {M : Type*} [AddCommMonoid M] {m : ℕ} (f : ℕ → M) :
    ∑ j ∈ range (2 ^ m), f j = ∑ b : Fin m → Bool, f (cubeIdx b) := by
  refine Finset.sum_bij' (fun j _ ↦ Membership.F0.bitsOf m j) (fun b _ ↦ cubeIdx b)
    (fun _ _ ↦ Finset.mem_univ _) (fun b _ ↦ Finset.mem_range.mpr (cubeIdx_lt b))
    (fun j hj ↦ cubeIdx_bitsOf m j (Finset.mem_range.mp hj))
    (fun b _ ↦ bitsOf_cubeIdx b) (fun j hj ↦ ?_)
  rw [cubeIdx_bitsOf m j (Finset.mem_range.mp hj)]

/-- **The extension of words is F1's `mle` of their cube table.** -/
theorem multilinearEval_eq_mle {n : ℕ} (words : Vector K (2 ^ n)) (w : Fin n → E) :
    multilinearEval (words.toList.map ofK) (List.ofFn w) = mle (cubeTable words) w := by
  rw [multilinearEval_eq_sum n _ _ (by simp) (by simp), sum_range_eq_sum_cube']
  unfold mle
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hb := cubeIdx_lt b
  rw [List.getD_eq_getElem _ _ (by simp; exact hb), List.getElem_map, eqEval_comm,
    LeanPcs.Zk.eqEval_ofFn_boolPoint]
  unfold cubeTable
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [testBit_cubeIdx]
  cases b k
  · simp
  · simp only [ite_true]
    rw [add_assoc, add_comm (w k) 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **A claim on a point of `n` coordinates is F1's `mle`.** -/
theorem holds_iff_mle {n : ℕ} (words : Vector K (2 ^ n)) (c : Spec.Membership.Claim) (w : Fin n → E)
    (hw : c.point = List.ofFn w) : Holds words c ↔ mle (cubeTable words) w = c.value := by
  rw [Holds, hw, multilinearEval_eq_mle]

/-! ## A coordinate inserted anywhere -/

section Insert

variable {F : Type*} [Field F] [CharP F 2]

/-- **A coordinate inserted at position `i` chooses between two halves.** -/
theorem mle_insertNth {m : ℕ} (c : (Fin (m + 1) → Bool) → F) (i : Fin (m + 1)) (e : F) (u : Fin m → F) :
    mle c (Fin.insertNth i e u) =
      (1 + e) * mle (fun b => c (Fin.insertNth i false b)) u + e * mle (fun b => c (Fin.insertNth i true b)) u := by
  unfold mle
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Bool) i), Fintype.sum_prod_type]
  have e : ∀ (x : Bool) (b : Fin m → Bool), Fin.insertNthEquiv (fun _ : Fin (m + 1) => Bool) i (x, b) =
      Fin.insertNth i x b := fun _ _ => rfl
  simp only [e, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  rw [Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun b _ => by ring

/-- At a coordinate `0`, the first half. -/
theorem mle_insertNth_zero {m : ℕ} (c : (Fin (m + 1) → Bool) → F) (i : Fin (m + 1)) (u : Fin m → F) :
    mle c (Fin.insertNth i 0 u) = mle (fun b => c (Fin.insertNth i false b)) u := by
  rw [mle_insertNth]; simp

/-- At a coordinate `1`, the second half. -/
theorem mle_insertNth_one {m : ℕ} (c : (Fin (m + 1) → Bool) → F) (i : Fin (m + 1)) (u : Fin m → F) :
    mle c (Fin.insertNth i 1 u) = mle (fun b => c (Fin.insertNth i true b)) u := by
  rw [mle_insertNth, add_comm (1 : F) 1, CharTwo.add_self_eq_zero]; simp

end Insert

end Membership.Claims

/-- info: 'Membership.Claims.multilinearEval_eq_mle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Claims.multilinearEval_eq_mle

end
