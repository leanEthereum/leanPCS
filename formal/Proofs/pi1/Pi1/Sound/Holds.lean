-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Nums
public import Pi1.Ids.Shapes
public import Pi1.Sound.Inst.End

@[expose] public section

/-!
# π1-rec4's knowledge soundness, closed

**The chain's sum over rounds at the reference shapes** (`hcs_reference`, `hcs_bench8`): with leanPCS's level-0 lists
(`86` at `C1`'s `27` variables and at `C2`'s `26`; `171` at the benchmark's `23`), the identity model's numbers
(`numsOf`: the bus bound, the constraint vectors' length, the identities' degrees `2^31`, the relations' number, `Z_bad`'s
degree `2 · 2^κ`, the batch's pair rounds), the sum is at most `3 · 2^950`.
-/

namespace Pi1.Sound

open Spec Spec.Pi1 Spec.KeccakVm LeanVM.Parameters Pi1.Sound.Code Pi1.Sound.Link Pi1.Sound.Inst Pi1.Ids Security.Pi1

/-- **The identity model's numbers** at a shape, `ncv` the constraint vectors' length. -/
def numsOf (ncv : ℕ) (S : Shape) : Inst.Nums :=
  ⟨busBound S, ncv, 2 ^ 31, relCountOf S, 2 * 2 ^ S.heights.getD opSha3 0, npOf S⟩

theorem chainSum_mono (L B B' : ℕ → ℕ) (n : ℕ) (h : ∀ j, B j ≤ B' j) :
    Chain.chainSum L B n ≤ Chain.chainSum L B' n := by
  unfold Chain.chainSum
  exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (h j)

theorem errNum_mono {κ N ncv ncv' d n degBad np : ℕ} (h : ncv ≤ ncv') (j : ℕ) :
    errNum κ N ncv d n degBad np j ≤ errNum κ N ncv' d n degBad np j := by
  unfold errNum
  split_ifs <;> omega

theorem countsOf_mono (S : Shape) {ncv : ℕ} (h : ncv ≤ 1000) (j : ℕ) :
    countsOf' S (numsOf ncv S) j ≤ countsOf' S (numsOf 1000 S) j :=
  Nat.mul_le_mul_right _ (errNum_mono h j)

/-! ## leanPCS's level-0 lists -/

theorem listMax0_27 : LeanPcs.listMax0 ⟨27, Spec.Frame.logInvRate⟩ = 86 := by decide +kernel

theorem listMax0_26 : LeanPcs.listMax0 ⟨26, Spec.Frame.logInvRate⟩ = 86 := by decide +kernel

theorem listMax0_23 : LeanPcs.listMax0 ⟨23, Spec.Frame.logInvRate⟩ = 171 := by decide +kernel

theorem listsOf_reference :
    listsOf Data.reference = fun k ↦ if k = 0 then 172 else if k = 43 then 172 else 1 := by
  funext k
  unfold listsOf c1Shape c2Shape
  rw [c1Vars_reference, c2Vars_reference, listMax0_27, listMax0_26, Pi1.Sound.Code.c2Round_eq, kappa_reference]
  norm_num

theorem listsOf_bench8 :
    listsOf Data.bench8 = fun k ↦ if k = 0 then 342 else if k = 39 then 342 else 1 := by
  funext k
  unfold listsOf c1Shape c2Shape
  rw [c1Vars_bench8, c2Vars_bench8, listMax0_23, Pi1.Sound.Code.c2Round_eq, kappa_bench8]
  norm_num

/-! ## The chain's sum over rounds -/

set_option maxRecDepth 100000 in
/-- **The sum over rounds at the reference shape**, for constraint vectors of at most `1000` entries. -/
theorem hcs_reference {ncv : ℕ} (h : ncv ≤ 1000) :
    Chain.chainSum (listsOf Data.reference) (countsOf' Data.reference (numsOf ncv Data.reference))
      (rounds Data.reference).length ≤ 3 * 2 ^ 950 := by
  refine (chainSum_mono _ _ _ _ (countsOf_mono _ h)).trans ?_
  rw [listsOf_reference, rounds_rec4_of (by simp [shapes]), Pi1.Piop.length_rec4Rounds]
  unfold countsOf' numsOf
  simp only [busBound_reference, relCountOf_reference, npOf_reference, kappa_reference]
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The sum over rounds at the benchmark's shape.** -/
theorem hcs_bench8 {ncv : ℕ} (h : ncv ≤ 1000) :
    Chain.chainSum (listsOf Data.bench8) (countsOf' Data.bench8 (numsOf ncv Data.bench8))
      (rounds Data.bench8).length ≤ 3 * 2 ^ 950 := by
  refine (chainSum_mono _ _ _ _ (countsOf_mono _ h)).trans ?_
  rw [listsOf_bench8, rounds_rec4_of (by simp [shapes]), Pi1.Piop.length_rec4Rounds]
  unfold countsOf' numsOf
  simp only [busBound_bench8, relCountOf_bench8, npOf_bench8, kappa_bench8]
  decide +kernel

theorem hcs_of {ncv : Shape → ℕ} (h : ∀ S ∈ shapes, ncv S ≤ 1000) :
    ∀ S ∈ shapes, Chain.chainSum (listsOf S) (countsOf' S (numsOf (ncv S) S)) (rounds S).length ≤ 3 * 2 ^ 950 := by
  intro S hS
  rcases shapes_cases hS with rfl | rfl
  · exact hcs_reference (h _ hS)
  · exact hcs_bench8 (h _ hS)

end Pi1.Sound

end

/-- info: 'Pi1.Sound.hcs_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.hcs_of
