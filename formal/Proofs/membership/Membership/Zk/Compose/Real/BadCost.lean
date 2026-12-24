-- New here: the calls of the deployed prover reporting its degenerate runs, and of its game.
module

public import Membership.Zk.Compose.Real.Deployed
public import Membership.Completeness.Costs
public import PcsUse.Cost

/-!
# The reporting prover's calls

The deployed prover reporting its degenerate runs (`deployedF`) makes the honest prover's calls (the index's, `W`'s
and `T`'s commitments, the chain, the verifier's reduction, the three openings) and four more computations: the
out-of-domain points of `W`'s and `T`'s roots (`oodBad`) and the verifier's runs on `W`'s and `T`'s openings
(`openBad`). Its draws cost nothing.

* **`deployedF_cost`**: for a well-formed statement (its label two blocks), at most `2^33` calls of `π`, `π⁻¹`
  (about `2^32.37`), from leanPCS's counts at `2^24`, `2^26` and `2^28` words (`PcsUse.Cost`);
* **`deployedGameF_cost`**: the game after a first phase and a decision of at most `N` calls together, at most
  `N + 2^33`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk.Masked.Calls (commitCost openCost foldsCost)
open LeanVM.Prover (grindTries)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono cost_bind_always)

-- The deployed index is a large computation, and the mask draws programs the prover only names: elaboration
-- never unfolds them (the draws' costs are `deployedWTbl_cost`, `deployedTTbl_cost`, by `unfold`).
attribute [local irreducible] deployedIndex deployedWTbl deployedTTbl

/-! ## Budgets with a remainder -/

/-- A bind within `B`: the first part within `a ≤ B`, the rest within `B - a`. -/
theorem cost_bind_le {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {a B : ℕ}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a) (hf : ∀ x, (f x).QueryCostAtMost Rpm.permutationCallCost (B - a))
    (h : a ≤ B) : (c >>= f).QueryCostAtMost Rpm.permutationCallCost B :=
  cost_mono (cost_bind hc hf) (by omega)

/-- A bind within `B`, the rest counted on the values the first part can return. -/
theorem cost_bind_always_le {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {P : α → Prop} {a B : ℕ}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a) (hP : PcsUse.Always c P)
    (hf : ∀ x, P x → (f x).QueryCostAtMost Rpm.permutationCallCost (B - a)) (h : a ≤ B) :
    (c >>= f).QueryCostAtMost Rpm.permutationCallCost B :=
  cost_mono (cost_bind_always hc hP hf) (by omega)

/-! ## The pieces in the model -/

section Pieces

attribute [local instance] leanPcsLayout

/-- The model's SHAKE256-320. -/
abbrev shakeR : List UInt8 → Rpm.Comp Digest320 := LeanPcs.shake256_320With Rpm.queryPermutation

theorem commitHR_cost (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    (LeanPcs.Prover.commitH shakeR Rpm.queryPermutation shape words).QueryCostAtMost Rpm.permutationCallCost
      (commitCost shape) := by
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    LeanPcs.Prover.commitH_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
      (fun x f ↦ Rpm.toOracleComp_bind x f)]
  exact Calls.commitH_cost' PcsUse.hashCost_toOracleComp shape words

theorem proveHR_cost {shape : LeanPcs.Shape} (hv : shape.Valid) (c : Prover.Committed shape) (z : Vector E shape.n) :
    (LeanPcs.Prover.proveH shakeR Rpm.queryPermutation c z grindTries).QueryCostAtMost Rpm.permutationCallCost
      (openCost grindTries shape) := by
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    LeanPcs.Prover.proveH_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
      (fun x f ↦ Rpm.toOracleComp_bind x f)]
  exact Calls.proveH_cost' PcsUse.hashCost_toOracleComp hv c z _

theorem oodBadR_cost {shape : LeanPcs.Shape} (c : Prover.Committed shape) :
    (oodBad Rpm.queryPermutation c).QueryCostAtMost Rpm.permutationCallCost shape.n := by
  unfold oodBad
  rw [← Nat.add_zero shape.n]
  refine cost_bind ?_ fun _ ↦ cost_pure _ 0
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    LeanPcs.Natural.oodPointWith_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
      (fun x f ↦ Rpm.toOracleComp_bind x f)]
  exact Calls.oodPointWith_cost PcsUse.hashCost_toOracleComp _ _

theorem openBadR_cost {shape : LeanPcs.Shape} (hv : shape.Valid) {k : Nat} (c : Prover.Committed shape)
    (point : Vector E shape.n) (dataPoint : Vector E k) (proof : Spec.Bytes) :
    (openBad shakeR Rpm.queryPermutation c point dataPoint proof).QueryCostAtMost Rpm.permutationCallCost
      (foldsCost shape) := by
  unfold openBad
  rw [← Nat.add_zero (foldsCost shape)]
  refine cost_bind ?_ fun _ ↦ cost_pure _ 0
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    LeanPcs.verifyFoldsH_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
      (fun x f ↦ Rpm.toOracleComp_bind x f)]
  exact Calls.verifyFoldsH_cost' PcsUse.hashCost_toOracleComp hv _ _ _

end Pieces

/-- **The draws of `W`'s masks** make no call. -/
theorem deployedWTbl_cost (mv : Nat) (data : Array K) :
    (deployedWTbl Security.Membership.uniformDraw mv data).QueryCostAtMost Rpm.permutationCallCost 0 := by
  unfold deployedWTbl wMasksWith
  refine cost_map _ ?_
  simp only []
  generalize (wDraws (mv + 2)).1 = lo
  generalize (wDraws (mv + 2)).2 = hi
  refine Completeness.cost_bind0 (Completeness.forIn_cost_zero _ ?_ _ _) fun _ ↦
    Completeness.cost_bind0 (Completeness.forIn_cost_zero _ ?_ _ _) fun _ ↦ cost_pure _ 0
  · exact fun _ _ ↦ Completeness.cost_bind0 (Completeness.uniformDraw_cost _ _ _) fun _ ↦ cost_pure _ 0
  · exact fun _ _ ↦ Completeness.cost_bind0 (Completeness.uniformDraw_cost _ _ _) fun _ ↦ cost_pure _ 0

/-- **The draws of `T`'s masks** make no call. -/
theorem deployedTTbl_cost (mv : Nat) (data : TData) :
    (deployedTTbl Security.Membership.uniformDraw mv data).QueryCostAtMost Rpm.permutationCallCost 0 := by
  unfold deployedTTbl tMasksWith
  refine cost_map _ ?_
  simp only []
  generalize tDraws mv = l
  generalize 2 ^ kernelBits mv / maskChunk mv = c
  refine Completeness.cost_bind0 (Completeness.forIn_cost_zero _ ?_ _ _) fun _ ↦ cost_pure _ 0
  exact fun _ _ ↦ Completeness.cost_bind0 (Completeness.uniformDraw_cost _ _ _) fun _ ↦ cost_pure _ 0

/-! ## The reporting prover -/

/-- **The reporting prover's budget** at `2^n` index words: the three commitments, `W`'s and `T`'s out-of-domain
points, the chain (`2 + 1 + 1`), the reduction (`7`), the three openings and the verifier's runs on two of them. -/
def reportBudget (n : Nat) : Nat :=
  commitCost ⟨n, Spec.Frame.logInvRate⟩ + commitCost ⟨n + 2, Spec.Frame.logInvRate⟩ + (n + 2) + 2 + 1 +
    commitCost ⟨n + 4, Spec.Frame.logInvRate⟩ + (n + 4) + 1 + 7 +
    openCost grindTries ⟨n + 2, Spec.Frame.logInvRate⟩ + foldsCost ⟨n + 2, Spec.Frame.logInvRate⟩ +
    openCost grindTries ⟨n, Spec.Frame.logInvRate⟩ + openCost grindTries ⟨n + 4, Spec.Frame.logInvRate⟩ +
    foldsCost ⟨n + 4, Spec.Frame.logInvRate⟩

/-- **The reporting prover's calls** at an index of `2^24` words and the deployed rows, for a well-formed
statement. -/
theorem proveCellsHFAt_cost (index : Index) (hv : index.vars = 24)
    (hl : index.circuit.logRows = Spec.Membership.logRows) {st : Statement} (hwf : st.wellFormed = true)
    (cells : Array K) :
    (proveCellsHFAt shakeR Rpm.queryPermutation Security.Membership.uniformDraw index.vars index st
      cells).QueryCostAtMost Rpm.permutationCallCost (reportBudget index.vars) := by
  have hv0 : (⟨index.vars, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid := by rw [hv]; decide
  have hv2 : (⟨index.vars + 2, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid := by rw [hv]; decide
  have hv4 : (⟨index.vars + 4, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid := by rw [hv]; decide
  have hb2 : LeanPcs.VCalls.blocks 176 = 2 := by decide
  have hb1 : LeanPcs.VCalls.blocks 128 = 1 := by decide
  unfold proveCellsHFAt proveCellsHFG reportBudget
  refine cost_bind_le (commitHR_cost _ _) (fun ic ↦ ?_) (by omega)
  rcases ic with _ | ic
  · exact cost_pure _ _
  dsimp only
  refine cost_bind_le (Completeness.uniformDraw_cost _ _ 0) (fun padding ↦ ?_) (by omega)
  refine cost_bind_le (deployedWTbl_cost _ _) (fun wWords ↦ ?_) (by omega)
  refine cost_bind_le (commitHR_cost _ _) (fun wc ↦ ?_) (by omega)
  rcases wc with _ | wc
  · exact cost_pure _ _
  dsimp only
  refine cost_bind_le (a := index.vars + 2) (cost_mono (oodBadR_cost _) le_rfl) (fun wBad ↦ ?_) (by omega)
  refine cost_map _ ?_
  refine cost_bind_always_le (Completeness.initWith_cost _ (n := 176)
    (Membership.Soundness.length_label _ hwf).le) (Completeness.always_initWith _) (fun chain hch ↦ ?_) (by omega)
  refine cost_bind_always_le (Completeness.sampleWith_cost hch _ (n := 128) (by simp))
    (Completeness.always_sampleWith _) (fun p hp ↦ ?_) (by omega)
  obtain ⟨alpha, chain⟩ := p
  dsimp only at hp ⊢
  split
  rotate_left
  · exact cost_pure _ _
  refine cost_bind_le (deployedTTbl_cost _ _) (fun tWords ↦ ?_) (by omega)
  refine cost_bind_le (commitHR_cost _ _) (fun tc ↦ ?_) (by omega)
  rcases tc with _ | tc
  · exact cost_pure _ _
  dsimp only
  refine cost_bind_le (a := index.vars + 4) (cost_mono (oodBadR_cost _) le_rfl) (fun tBad ↦ ?_) (by omega)
  refine cost_map _ ?_
  refine cost_bind_le (Completeness.sampleWith_cost hp _ (n := 128) (by simp)) (fun q ↦ ?_) (by omega)
  obtain ⟨s, _⟩ := q
  dsimp only
  have hver := fun stream ↦ Completeness.verifyWith_cost
    ic.commitment st stream
  rw [← hl] at hver
  refine cost_bind_le (hver _) (fun r ↦ ?_) (by omega)
  rcases r with _ | ⟨commitments, claims⟩
  · exact cost_pure _ _
  dsimp only
  refine cost_bind_le (proveHR_cost hv2 _ _) (fun wo ↦ ?_) (by omega)
  rcases wo with _ | wo
  · exact cost_pure _ _
  dsimp only
  refine cost_bind_le (openBadR_cost hv2 _ _ _ _) (fun wob ↦ ?_) (by omega)
  refine cost_map _ ?_
  refine cost_bind_le (proveHR_cost hv0 _ _) (fun io ↦ ?_) (by omega)
  rcases io with _ | io
  · exact cost_pure _ _
  dsimp only
  refine cost_bind_le (proveHR_cost hv4 _ _) (fun tOp ↦ ?_) (by omega)
  rcases tOp with _ | tOp
  · exact cost_pure _ _
  dsimp only
  refine cost_bind_le (openBadR_cost hv4 _ _ _ _) (fun tob ↦ cost_pure _ _) (by omega)

/-- The budget at the deployed index's `2^24` words: about `2^32.37`. -/
theorem reportBudget_le : reportBudget 24 ≤ 2 ^ 33 := by
  have e0 : (⟨24, Spec.Frame.logInvRate⟩ : LeanPcs.Shape) = ⟨24, 1⟩ := rfl
  have e2 : (⟨24 + 2, Spec.Frame.logInvRate⟩ : LeanPcs.Shape) = ⟨26, 1⟩ := rfl
  have e4 : (⟨24 + 4, Spec.Frame.logInvRate⟩ : LeanPcs.Shape) = ⟨28, 1⟩ := rfl
  have := Calls.commitCost_24
  have := Calls.commitCost_26
  have := Calls.commitCost_28
  have := Calls.openCost_24
  have := Calls.openCost_26
  have := Calls.openCost_28
  have := Calls.foldsCost_26
  have := Calls.foldsCost_28
  unfold reportBudget
  rw [e0, e2, e4]
  omega

/-- **The deployed prover reporting its degenerate runs makes at most `2^33` calls of `π`, `π⁻¹`** for a
well-formed statement. -/
theorem deployedF_cost {st : Statement} (hwf : st.wellFormed = true) (w : Witness) :
    (deployedF st w).QueryCostAtMost Rpm.permutationCallCost (2 ^ 33) := by
  have h := proveCellsHFAt_cost deployedIndex Completeness.deployedIndex_vars Completeness.logRows_circuit hwf
    (cells deployedIndex.circuit w)
  unfold deployedF proveCellsHF
  exact cost_mono h (by rw [Completeness.deployedIndex_vars]; exact reportBudget_le)

/-! ## The game -/

/-- A computation within `N` before its continuation, then a continuation within what is left and `C`: within
`N + C`. -/
theorem queryCostWithin_bind {α β : Type} {next : α → ℕ → Prop} {f : α → Rpm.Comp β} {C : ℕ}
    (hf : ∀ a rest, next a rest → (f a).QueryCostAtMost Rpm.permutationCallCost (rest + C)) :
    ∀ {c : Rpm.Comp α} {N : ℕ}, c.QueryCostWithin Rpm.permutationCallCost N next →
      (c >>= f).QueryCostAtMost Rpm.permutationCallCost (N + C)
  | .pure a, _, h => hf a _ h
  | .query q k, N, h => ⟨by have := h.1; omega, fun r ↦ by
      have := queryCostWithin_bind hf (c := k r) (h.2 r)
      rwa [show N - Rpm.permutationCallCost q + C = N + C - Rpm.permutationCallCost q by have := h.1; omega]
        at this⟩

/-- **The reporting game's calls**: a first phase and a decision of at most `N` calls together, and the reporting
prover's at most `2^33` for a well-formed statement. -/
theorem deployedGameF_cost {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness))
    (dec : γ → Option Proof → Rpm.Comp Bool) (N : Nat)
    (hN : pre.QueryCostWithin Rpm.permutationCallCost N
      (fun c rest ↦ ∀ proof, (dec c proof).QueryCostAtMost Rpm.permutationCallCost rest))
    (hwf : ∀ c st w, sel c = some (st, w) → st.wellFormed = true) :
    (deployedGameF pre sel dec).QueryCostAtMost Rpm.permutationCallCost (N + 2 ^ 33) := by
  unfold deployedGameF
  refine queryCostWithin_bind (fun c rest hrest ↦ ?_) hN
  rcases hs : sel c with _ | ⟨st, w⟩
  · exact cost_pure _ _
  · dsimp only
    rw [Nat.add_comm]
    exact cost_bind (deployedF_cost (hwf c st w hs) w) fun pb ↦ cost_map _ (hrest pb.1)

end Membership.Zk.Compose

/-- info: 'Membership.Zk.Compose.deployedF_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.deployedF_cost

/-- info: 'Membership.Zk.Compose.deployedGameF_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.deployedGameF_cost

end
