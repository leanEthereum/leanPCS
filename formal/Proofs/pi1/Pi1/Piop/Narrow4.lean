-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Piop.Sound4b
public import Pi1.Piop.Counts
public import Pi1.Rounds.Batch3

@[expose] public section

/-!
# The batch's rounds read their challenges narrowed

π1-rec4's batch draws narrow challenges (`narrowE` of the hash's), and its state (`BatchState3 cantorBeta1 narrowE`)
reads each challenge through `narrowE`, which a narrowed challenge leaves as it is (`narrowE_narrowE`). So after a batch
round the state is the same whether the transcript holds the narrowed challenge or the hash's (`uniPostK4_narrow`):
the chain's count of a narrow round is the PIOP's error over uniform challenges (`Pi1.Piop.ncard_narrow_turn_le`).
-/

namespace Pi1.Piop

open LeanVM.Parameters UniStatement UniSound UniKeccakSound

/-! ## The batch's state reads its challenges through `nw` -/

section Nrm

variable (nw : E → E)

/-- The records with each challenge replaced by its cut. -/
def nrm (rs : List (List E × List E)) : List (List E × List E) := rs.map fun r ↦ (r.1, [nw (r.2.headD 0)])

variable {nw} (hnw : ∀ x, nw (nw x) = nw x)
include hnw

theorem claimAfterPairs_nrm : ∀ (t : E) (rs : List (List E × List E)),
    claimAfterPairs nw t (nrm nw rs) = claimAfterPairs nw t rs
  | _, [] => rfl
  | t, r :: rs => by
    simp only [nrm, List.map_cons, claimAfterPairs, List.headD_cons, hnw]
    exact claimAfterPairs_nrm _ rs

theorem pointAfterPairs_nrm (b : E) : ∀ rs : List (List E × List E),
    pointAfterPairs b nw (nrm nw rs) = pointAfterPairs b nw rs
  | [] => rfl
  | r :: rs => by
    simp only [nrm, List.map_cons, pointAfterPairs, List.headD_cons, hnw]
    exact congrArg _ (pointAfterPairs_nrm b rs)

theorem claimAfterN_nrm : ∀ (t : E) (rs : List (List E × List E)), claimAfterN nw t (nrm nw rs) = claimAfterN nw t rs
  | _, [] => rfl
  | t, (m, c) :: rs => by
    simp only [nrm, List.map_cons, claimAfterN, List.headD_cons, hnw]
    exact claimAfterN_nrm _ rs

theorem pointAfterN_nrm (rs : List (List E × List E)) : pointAfterN nw (nrm nw rs) = pointAfterN nw rs := by
  simp [pointAfterN, nrm, hnw]

theorem batchState3_nrm (b : E) (P : ProdSum) (t : E) (rs : List (List E × List E)) :
    BatchState3 b nw P t (nrm nw rs) ↔ BatchState3 b nw P t rs := by
  have ht : ∀ k, (nrm nw rs).take k = nrm nw (rs.take k) := fun k ↦ (List.map_take ..).symm
  have hd : ∀ k, (nrm nw rs).drop k = nrm nw (rs.drop k) := fun k ↦ (List.map_drop ..).symm
  simp only [BatchState3, claimAfter3, pointAfter3, ht, hd, claimAfterPairs_nrm hnw, pointAfterPairs_nrm hnw,
    claimAfterN_nrm hnw, pointAfterN_nrm hnw]

/-- **A last record's challenge read through its cut.** -/
theorem batchState3_cut (b : E) (P : ProdSum) (t : E) (rs : List (List E × List E)) (m : List E) (x : E) :
    BatchState3 b nw P t (rs ++ [(m, [nw x])]) ↔ BatchState3 b nw P t (rs ++ [(m, [x])]) := by
  rw [← batchState3_nrm hnw, ← batchState3_nrm hnw b P t (rs ++ [(m, [x])])]
  simp [nrm, hnw]

end Nrm

/-- **π1-rec4's batch reads a narrowed challenge as the hash's.** -/
theorem pairBatchRec3_narrow (np : ℕ) (P : ProdSum) (t : E) (rs : List (List E × List E)) (m : List E) (x : E) :
    (pairBatchRec3 np).St P t (rs ++ [(m, [narrowE x])]) ↔ (pairBatchRec3 np).St P t (rs ++ [(m, [x])]) :=
  batchState3_cut narrowE_narrowE cantorBeta1 P t rs m x

/-! ## The states after a batch round -/

section States

variable {F : KeccakVm.KeccakFlockSpec} {St : Type} {rel : St → Stk → Prop} {κ : ℕ} (hT : KF.TerminalSpecK F)
  {np : ℕ} (I : UniIdsK3 F rel (kFlockRbr3 F hT κ) np) (BR : PairBatch np)
  (hBR : ∀ P t rs m x, BR.St P t (rs ++ [(m, [narrowE x])]) ↔ BR.St P t (rs ++ [(m, [x])]))
include hBR

theorem uniSK3_narrow (s : St) (q : Op Stk) (hq : 32 + κ ≤ q.length) (m : Option Stk × List E) (x : E) :
    uniSK3 (kFlockRbr3 F hT κ) I BR s (q ++ [(m, [narrowE x])]) ↔
      uniSK3 (kFlockRbr3 F hT κ) I BR s (q ++ [(m, [x])]) := by
  have hl : ∀ c : List E, 32 + κ ≤ (q ++ [(m, c)]).length := fun c ↦ by simp; omega
  rw [uniSK3_ge hT I BR s _ (hl _), uniSK3_ge hT I BR s _ (hl _)]
  have e : ∀ c : List E, ∀ j, j < q.length → rd (q ++ [(m, c)]) j = rd q j := fun c j hj ↦ rd_append_lt _ _ j hj
  simp only [e _ 0 (by omega), e _ (30 + κ) (by omega), e _ (31 + κ) (by omega),
    fdOf_append_gt (29 + κ) q _ (by omega), brOf_append (29 + κ) q _ (by omega), hBR]

/-- **After a batch round, the state reads its challenge narrowed.** -/
theorem uniPostK4_narrow (j : ℕ) (h1 : 30 + κ ≤ j) (s : St) (p : Op Stk) (hp : p.length = j)
    (m : Option Stk × List E) (x : E) :
    uniPostK4 hT I BR s p m [narrowE x] ↔ uniPostK4 hT I BR s p m [x] := by
  have hpost : ∀ c, uniPostK4 hT I BR s p m c = uniSK3 (kFlockRbr3 F hT κ) I BR s (opT κ p ++ [(m, c)]) :=
    fun c ↦ by
      unfold uniPostK4
      rw [uniSK4_ne hT I BR s _ (by simp; omega), opT_append_ge _ _ (by omega)]
  rw [hpost, hpost]
  exact uniSK3_narrow hT I BR hBR s _ (by rw [length_opT_ge p (by omega)]; omega) m x

end States

end Pi1.Piop

end

/-- info: 'Pi1.Piop.uniPostK4_narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Piop.uniPostK4_narrow

/-- info: 'Pi1.Piop.ncard_turn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Piop.ncard_turn_le

/-- info: 'Pi1.Piop.ncard_narrow_turn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Piop.ncard_narrow_turn_le
