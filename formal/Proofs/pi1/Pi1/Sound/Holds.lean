-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Nums
public import Pi1.Ids.Shapes
public import Pi1.Sound.Inst.End
public import Pi1.Ids.BFlock
public import Pi1.Ids.Proved
public import Pi1.Ids.Limbs
public import Pi1.Flock.Keccak.Terminal
public import Pi1.Ids.BusModel
public import Pi1.Ids.EvalShapes
public import Pi1.Ids.ZbNe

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
  rcases shape_cases hS with rfl | rfl
  · exact hcs_reference (h _ hS)
  · exact hcs_bench8 (h _ hS)

/-! ## The assembly -/

section Glue

open Pi1.Piop UniSound

/-- **π1-rec4's knowledge soundness from the identity model's last bridges**: a bus model at every deployment in
scope (its bound the bus bound, its copies `CopiesK`, its constraint vectors of `ncv ≤ 1000` entries) whose round-`0`
state follows from the identities as polynomials (`mainOfPolys`); the relations at `t` vanishing give the identities
at `t` (`diffsEval`); the slots' points short (`SlotsShort`); `Z_bad ≠ 0`. Every other piece is proved. -/
theorem knowledgeSoundness_of_ids
    (B : ∀ (D : Dep) (hp : D.program.Valid), D.program.logSize = D.shape.logBytecode → D.shape ∈ shapes →
      BusModelG (instK D hp) (stackK D hp) (inputK D hp))
    (ncv : Shape → ℕ) (hncv1000 : ∀ S ∈ shapes, ncv S ≤ 1000)
    (hN : ∀ D hp hlb hs, (B D hp hlb hs).N = busBound D.shape)
    (hncv : ∀ D hp hlb hs, (B D hp hlb hs).ncv = ncv D.shape)
    (hcp : ∀ D hp hlb hs, (B D hp hlb hs).Copies = CopiesK D)
    (hmain : ∀ D hp hlb hs, ∀ s c1 ch fd c2, (∀ Q ∈ polys D s c1 ch fd c2, Q = 0) →
      (B D hp hlb hs).MainOK s c1 (expandCh ch))
    (hev : ∀ D : Dep, D.shape ∈ shapes → ∀ s c1 ch fd c2 t vals,
      (∀ x ∈ diffs D s c1 ch fd c2 t vals, ∀ y ∈ x, y = 0) → ∀ Q ∈ polys D s c1 ch fd c2, Q.eval t = 0)
    (hss : ∀ D : Dep, D.shape ∈ shapes → SlotsShort D)
    (hzb : ∀ D : Dep, D.shape ∈ shapes → ∀ fd, zb D fd ≠ 0) :
    KnowledgeSoundness (extractor LeanPcs.pcsExtractor decode) := by
  refine knowledgeSoundness_of_pieces (fun S ↦ numsOf (ncv S) S) (fun deployment hd hval ↦ ?_) (hcs_of hncv1000)
  have hV := batchSmall_of hd
  exact
    { F := KeccakVmProofs.flock
      hT := UniKeccakSound.KF.terminalSpecK
      inst := instK (depOf deployment) hval.1
      stack := stackK (depOf deployment) hval.1
      input := inputK (depOf deployment) hval.1
      B := B (depOf deployment) hval.1 hval.2.2 hd
      hN := hN _ _ _ _
      hncv := hncv _ _ _ _
      P := polys (depOf deployment)
      br :=
        { batchSmall := hV
          relOf := fun s c hm hf ↦ relOf deployment hval.1 (heights_length hd) _ (hcp _ _ _ _) s c hm hf
          mainOfPolys := hmain _ _ _ _
          degBound := fun s c1 ch fd c2 ↦ (degBound _ s c1 ch fd c2).trans (degTotal_le hd)
          diffsEval := hev _ hd
          diffsFlock := diffsFlock_of UniKeccakSound.KF.terminalSpecK _ (ringInner_holds _ hV)
          relCount := relCount _
          zbNe := hzb _ hd
          zbDeg := zb_natDegree_le _
          vars := batchV_odd hd }
      hr := rounds_rec4_of hd
      hP := fun s c1 ch fd x y c2 h ↦ polys_front _ s c1 ch fd x y c2 h
      fb :=
        { allCommitted := allCommitted _
          batchSmall := hV
          slotsShort := hss _ hd
          stackFold := fun w V r hn hr ↦ stackFold w V r hn hr
          layoutVars := fun c ↦ layoutVars _ c } }

end Glue

/-- **π1-rec4's knowledge soundness**, with no hypothesis: `Security.Pi1.KnowledgeSoundness` of π1's extractor
(`C1`'s words extracted under the commitment the stream names, decoded by `decode`), at `ksBound Q`. -/
theorem knowledgeSoundness_holds : KnowledgeSoundness (extractor LeanPcs.pcsExtractor decode) :=
  knowledgeSoundness_of_ids (fun D hp hlb hs ↦ busModel D hp hlb hs) (fun _ ↦ ncvOf)
    (fun _ _ ↦ by rw [ncvOf_eq]; norm_num) (fun D hp hlb hs ↦ busModel_N D hp hlb hs)
    (fun D hp hlb hs ↦ busModel_ncv D hp hlb hs) (fun D hp hlb hs ↦ busModel_copies D hp hlb hs)
    (fun D hp hlb hs ↦ mainOfPolys D hp hlb hs) (fun D hs ↦ diffsEval D hs) (fun D hs ↦ slotsShort D hs)
    (fun D hs ↦ zb_ne_zero D hs)

end Pi1.Sound

end

/-- info: 'Pi1.Sound.hcs_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.hcs_of

/-- info: 'Pi1.Sound.knowledgeSoundness_of_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.knowledgeSoundness_of_ids

/-- info: 'Pi1.Sound.knowledgeSoundness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.knowledgeSoundness_holds
