module

public import Middle
public import Chain
public import LeanPCS.Spec.Inner.Data
public import EipFormal.Statement

/-!
# M's deployed layout

The facts of the layout of each deployment (`Spec.Inner.Data.classes`) at any fixed root that M's knowledge
soundness takes: the sizes that `setupFitsOf` takes (`setupFits_data`), the sizes of the error bound (`sizesFit_data`),
and leanPCS's calls on the fixed table (`commitCost_data`, `openCost_data`). The positions are at most the blocks'
sizes and the ports (`card_positions_le`), so the numerator of the error needs no count of the positions.
-/

open LeanPCS

@[expose] public section

namespace EipFormal

open Spec Spec.Middle Middle.Statement

variable {k : Spec.Inner.Data.Class}

theorem card_positions_le (L : Layout) :
    (positions L).card ≤ (L.blocks.map fun block ↦ 2 ^ block.vars).sum + L.ports.length := by
  unfold positions
  generalize L.blocks = blocks
  induction blocks with
  | nil => simp
  | cons block blocks ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.sum_cons]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    omega

/-- The numerator of the error with the positions counted by their blocks and ports. -/
def errorBound (L : Layout) : ℕ :=
  let N := (L.blocks.map fun block ↦ 2 ^ block.vars).sum + L.ports.length + 2 ^ (L.records.vars + 1)
  (3 + 2 * N - 1) + 58 + (L.packs.count - 1 + 39999) +
    (2 ^ (max L.gateVars (L.records.vars + 1) + 2) + (L.blocks.length + 3) - 1) +
    (3 * Spec.Middle.Keccak.folds.length + 4 + 3 * L.packs.rowVars + 3 * L.packs.tables.length +
      2 * L.slots)

theorem middleError_le (s : Setup) : middleError s ≤ errorBound s.layout := by
  have := card_positions_le s.layout
  simp only [middleError, errorBound]
  omega

/-- **The layout of each deployment fits `setupFitsOf`.** -/
theorem setupFits_data (hk : k ∈ Spec.Inner.Data.classes) (x : Bytes) :
    (∀ block ∈ (layoutAt k x).blocks, block.vars ≤ max (layoutAt k x).gateVars ((layoutAt k x).records.vars + 1)) ∧
      (layoutAt k x).records.vars < 35 ∧ (layoutAt k x).gateVars < 60 ∧ ∀ a ∈ ranges (layoutAt k x), a.2 ≤ 2 ^ 36 :=
  (by decide : ∀ k ∈ Spec.Inner.Data.classes,
    (∀ block ∈ k.layout.blocks, block.vars ≤ max k.layout.gateVars (k.layout.records.vars + 1)) ∧
      k.layout.records.vars < 35 ∧ k.layout.gateVars < 60 ∧ ∀ a ∈ ranges k.layout, a.2 ≤ 2 ^ 36) k hk

/-- **The layout of each deployment has the sizes of the error bound.** -/
theorem sizesFit_data (hk : k ∈ Spec.Inner.Data.classes) {s : Setup} {x : Bytes} (h : s.layout = layoutAt k x) :
    SizesFit s k.shape where
  rounds := h ▸ (by decide : ∀ k ∈ Spec.Inner.Data.classes, 10 + k.layout.rows + k.layout.slots ≤ 64) k hk
  bytecode := h ▸ (by decide : ∀ k ∈ Spec.Inner.Data.classes, k.layout.bytecode.vars ≤ 36) k hk
  numerator := (middleError_le s).trans
    (h ▸ (by decide : ∀ k ∈ Spec.Inner.Data.classes, errorBound k.layout ≤ 2 ^ 27) k hk)
  valid := h ▸ (by decide : ∀ k ∈ Spec.Inner.Data.classes, ∀ g < 3, (stackShape k.layout g).Valid) k hk
  shape := (by decide : ∀ k ∈ Spec.Inner.Data.classes, k.shape.length ≤ 2 ^ 16) k hk

/-- The stacks of each deployment have at most 28 variables. -/
theorem stacks_data (hk : k ∈ Spec.Inner.Data.classes) (x : Bytes) : ∀ g < 3, (layoutAt k x).stacks.getD g 0 ≤ 28 :=
  (by decide : ∀ k ∈ Spec.Inner.Data.classes, ∀ g < 3, k.layout.stacks.getD g 0 ≤ 28) k hk

/-- The fixed table of each deployment has 16 to 28 variables. -/
theorem fixedVars_data (hk : k ∈ Spec.Inner.Data.classes) (x : Bytes) :
    16 ≤ (layoutAt k x).stacks.getD f 0 ∧ (layoutAt k x).stacks.getD f 0 ≤ 28 :=
  (by decide : ∀ k ∈ Spec.Inner.Data.classes, 16 ≤ k.layout.stacks.getD f 0 ∧ k.layout.stacks.getD f 0 ≤ 28) k hk

/-- leanPCS's commitment of the fixed table of each deployment makes at most `2^30` calls. -/
theorem commitCost_data (hk : k ∈ Spec.Inner.Data.classes) (x : Bytes) :
    LeanPcs.Zk.Masked.Calls.commitCost (stackShape (layoutAt k x) f) ≤ 2 ^ 30 :=
  Chain.Complete.commitCost_le (fixedVars_data hk x).1 ((fixedVars_data hk x).2.trans (by norm_num))

/-- leanPCS's opening of the fixed table of each deployment makes at most `2^31` calls. -/
theorem openCost_data (hk : k ∈ Spec.Inner.Data.classes) (x : Bytes) :
    LeanPcs.Zk.Masked.Calls.openCost Spec.Prover.grindTries (stackShape (layoutAt k x) f) ≤ 2 ^ 31 :=
  Chain.Complete.openCost_le (fixedVars_data hk x).1 (fixedVars_data hk x).2

end EipFormal

end
