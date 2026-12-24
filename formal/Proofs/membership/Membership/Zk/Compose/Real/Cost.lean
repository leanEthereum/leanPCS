-- New here: the masked prover's calls in the transfer's oracles (after `End/Cost.lean`'s for an environment's).
module

public import Membership.Zk.Compose.Real.Close

/-!
# The masked prover's calls

`End/Cost.lean`'s counts of the prover's pieces, for the transfer's oracles (`ZSpec`, `zCost`: a call of SHAKE256-320
by the blocks of its padded input, `hashCost_zCost`): **`maskedCost_holds`**, `MaskedCost`: `maskedZ` makes at most
`2^90` calls, for statements of at most `2^80` bytes.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked LeanPcs.Zk.Masked.Calls Spec.Membership
open LeanVM.Prover (grindTries)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

section Generic

attribute [local instance] wZkLayout

theorem initWithZ_cost (label : Spec.Bytes) :
    Common.QueryCostAtMost (Chain.initWith callPi label) zCost (blocks label.length) := by
  unfold Chain.initWith
  exact cost_bind (Calls.keccak256With_cost hashCost_zCost label) (fun _ ↦ cost_pure _ 0) (by omega)

theorem mem_support_initWithZ {label : Spec.Bytes} {chain : Chain}
    (h : chain ∈ support (Chain.initWith callPi label)) : chain.state.length = 32 ∧ chain.pending = [] := by
  unfold Chain.initWith at h
  simp only [bind_pure_comp, support_map, Set.mem_image] at h
  obtain ⟨d, -, rfl⟩ := h
  exact ⟨LeanVM.Protocol.KeccakHash.digestBytes_length _, rfl⟩

theorem sampleWithZ_cost {chain : Chain} (h : ChainOk chain) :
    Common.QueryCostAtMost (chain.sampleWith callPi) zCost 2 := by
  unfold Chain.sampleWith
  refine cost_bind (b := 0) (Calls.keccak256With_cost hashCost_zCost _) (fun _ ↦ cost_pure _ 0) ?_
  have hl : ∀ l : List E, (l.flatMap fun x ↦ List.replicate 8 0 ++ Spec.elementBytes x).length = 32 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_append, List.length_replicate,
        show Spec.elementBytes x = LeanPcs.elementBytes x from rfl, Calls.elementBytes_length, List.length_cons]
      ring
  rw [List.length_append, hl, h.1]
  have := h.2
  show (32 + 32 * chain.pending.length) / 136 + 1 + 0 ≤ 2
  omega

theorem mem_support_sampleWithZ {chain : Chain} {r : E × Chain} (h : r ∈ support (chain.sampleWith callPi)) :
    r.2.state.length = 32 ∧ r.2.pending = [] := by
  unfold Chain.sampleWith at h
  simp only [bind_pure_comp, support_map, Set.mem_image] at h
  obtain ⟨d, -, rfl⟩ := h
  exact ⟨LeanVM.Protocol.KeccakHash.digestBytes_length _, rfl⟩

theorem alphaWithZ_cost (statement : Statement) (indexCom wCom : Commitment) :
    Common.QueryCostAtMost (alphaWith callPi statement indexCom wCom) zCost
      (blocks (label indexCom statement).length + 2) := by
  unfold alphaWith
  refine Calls.cost_bind_of_support (initWithZ_cost _) fun chain hc ↦ ?_
  obtain ⟨h1, h2⟩ := mem_support_initWithZ hc
  exact sampleWithZ_cost (chainOk_absorbAll h1 h2 (by simp))

theorem mem_support_alphaWithZ {statement : Statement} {indexCom wCom : Commitment} {r : E × Chain}
    (h : r ∈ support (alphaWith callPi statement indexCom wCom)) : r.2.state.length = 32 ∧ r.2.pending = [] := by
  unfold alphaWith at h
  simp only [mem_support_bind_iff] at h
  obtain ⟨_, -, h⟩ := h
  exact mem_support_sampleWithZ h

theorem verifyWithZ_cost (index : Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    Common.QueryCostAtMost (Spec.Membership.verifyWith callPi index statement stream logRows) zCost
      (blocks (label index statement).length + 8) := by
  unfold Spec.Membership.verifyWith
  split
  · exact cost_pure _ _
  refine cost_bind (a := blocks (label index statement).length + 8) (b := 0) ?_ (fun r ↦ ?_) (by omega)
  · unfold reduceWith
    split
    · split
      · exact cost_pure _ _
      refine Calls.cost_bind_of_support (initWithZ_cost _) fun c0 hc0 ↦ ?_
      obtain ⟨h1, h2⟩ := mem_support_initWithZ hc0
      refine (Calls.cost_bind_of_support (b := 6) (sampleWithZ_cost (chainOk_absorbAll h1 h2 (by simp)))
        fun r1 hr1 ↦ ?_).mono (by omega)
      obtain ⟨h1, h2⟩ := mem_support_sampleWithZ hr1
      refine (Calls.cost_bind_of_support (b := 4) (sampleWithZ_cost (chainOk_absorbAll h1 h2 (by simp)))
        fun r2 hr2 ↦ ?_).mono (by omega)
      obtain ⟨h1, h2⟩ := mem_support_sampleWithZ hr2
      refine (Calls.cost_bind_of_support (b := 2) (sampleWithZ_cost (chainOk_absorbAll h1 h2 (by simp)))
        fun r3 hr3 ↦ ?_).mono (by omega)
      obtain ⟨h1, h2⟩ := mem_support_sampleWithZ hr3
      refine (Calls.cost_bind_of_support (b := 0) (sampleWithZ_cost ⟨h1, by simp [h2]⟩)
        fun r4 _ ↦ cost_pure _ _).mono (by omega)
    · exact cost_pure _ _
  · rcases r with _ | reduced
    · exact cost_pure _ _
    · dsimp only
      split
      · split <;> exact cost_pure _ _
      · exact cost_pure _ _

theorem claimsWithZ_cost (statement : Statement) (indexCom wCom tCom : Commitment) {chain : Chain}
    (h1 : chain.state.length = 32) (h2 : chain.pending = []) (cols : Columns) :
    Common.QueryCostAtMost (claimsWith callPi statement indexCom wCom tCom chain cols) zCost
      (blocks (label indexCom statement).length + 10) := by
  unfold claimsWith
  refine cost_bind (a := 2) (b := blocks (label indexCom statement).length + 8)
    (sampleWithZ_cost (chainOk_absorbAll h1 h2 (by simp))) (fun _ ↦ ?_) (by omega)
  exact cost_bind (verifyWithZ_cost _ _ _ _) (fun _ ↦ cost_pure _ 0) (by omega)

theorem proveHZ_cost {shape : LeanPcs.Shape} (hv : shape.Valid) (committed : Prover.Committed shape)
    (point : Vector E shape.n) :
    Common.QueryCostAtMost (Prover.proveH callH callPi committed point grindTries) zCost openCalls := by
  obtain ⟨first, rest, hl, hcr⟩ := Calls.ladder_crude hv
  simp only [Prover.proveH, hl]
  have hn := hv.2.1
  unfold LeanPcs.maxVariables at hn
  have hcb := hcr.2
  refine cost_bind (a := 32) (b := 8 + (1 + 7 * Calls.levelCost (Calls.proverCosts grindTries 192 54 192)))
    ((Calls.oodPointWith_cost hashCost_zCost _ _).mono hn) (fun _ ↦ ?_) (by unfold openCalls; omega)
  refine cost_bind (a := 8) (b := 1 + 7 * Calls.levelCost (Calls.proverCosts grindTries 192 54 192))
    ((Calls.claimSeedWith_cost hashCost_zCost _ _ _).mono ?_) (fun _ ↦ ?_) le_rfl
  · have : blocks (90 + 24 * shape.n) ≤ blocks (90 + 24 * 32) := Calls.blocks_mono (by omega)
    have h7 : blocks (90 + 24 * 32) = 7 := by decide
    omega
  refine Calls.runFromH_cost hashCost_zCost grindTries 192 54 192 (post := fun _ ↦ True) _ _ _ _ _ ?_
    (Calls.wordsLe_proveWhir _ _ _ _ _ fun l hm ↦ ?_)
  · refine (Calls.verifyWhir_cost (c := Calls.proverCosts grindTries 192 54 192) ?_ (fun _ _ _ ↦ le_rfl)
      (le_refl _) (first :: rest) _ _ _ _ _ hn (fun l hm ↦ ⟨(hcb l hm).1, (hcb l hm).2.1⟩)
      (fun l hm ↦ ?_)).mono (fun _ h ↦ h) ?_
    · intro a b hab
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hab)) 2
    · have := (hcb l (List.mem_of_mem_tail hm)).2.2
      show _ ≤ 54
      omega
    · have := hcr.1
      have := Nat.mul_le_mul_right (Calls.levelCost (Calls.proverCosts grindTries 192 54 192)) this
      show 1 + _ ≤ _
      omega
  · have := (hcb l (List.mem_of_mem_tail hm)).1
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
    omega

theorem indexOpenWithZ_cost (index : Option (Prover.Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    Common.QueryCostAtMost (indexOpenWith callH callPi index r) zCost openCalls := by
  unfold indexOpenWith
  split
  · exact proveHZ_cost indexShapeD_valid _ _
  · exact cost_pure _ _

end Generic

section W

attribute [local instance] wZkLayout

/-- `W`'s shape is valid for the zero-knowledge layout. -/
theorem wValid : ZkValid wDataVars Spec.Frame.logInvRate :=
  ZkLayout.Valid.zk (show ZkLayout.Valid wDataVars Spec.Frame.logInvRate from ⟨rfl, rfl⟩)

theorem wCommitZ_cost (data : Vector K (ZkLayout.dataLen wDataVars)) (masks : List (Vector K (2 ^ (wDataVars + 2))))
    (hm : masks.length = zkAttempts) :
    Common.QueryCostAtMost (maskedCommitH callH callPi Spec.Frame.logInvRate data masks) zCost tCommitCalls :=
  (Calls.zkCommitH_cost hashCost_zCost _ wValid data masks).mono (by rw [hm]; exact Nat.le_refl _)

theorem wOpenZ_cost (c : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (p : Vector E wDataVars) :
    Common.QueryCostAtMost (zkProveStopH callH callPi c p grindTries) zCost (openCalls + foldsCalls) :=
  Calls.zkProveStopH_cost' hashCost_zCost wValid c p grindTries

end W

section T

attribute [local instance] tZkLayout

theorem tCommitZ_cost (data : Vector K (ZkLayout.dataLen tDataVars)) (masks : List (Vector K (2 ^ (tDataVars + 2))))
    (hm : masks.length = zkAttempts) :
    Common.QueryCostAtMost (maskedCommitH callH callPi Spec.Frame.logInvRate data masks) zCost tCommitCalls :=
  (Calls.zkCommitH_cost hashCost_zCost _ tValid data masks).mono (by rw [hm]; exact Nat.le_refl _)

theorem tOpenZ_cost (c : Prover.Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) (p : Vector E tDataVars) :
    Common.QueryCostAtMost (zkProveStopH callH callPi c p grindTries) zCost (openCalls + foldsCalls) :=
  Calls.zkProveStopH_cost' hashCost_zCost tValid c p grindTries

end T

theorem maskedOwn_le : commitCalls + (tCommitCalls + ((labelCalls + 2) + (tCommitCalls + ((labelCalls + 10) +
    ((openCalls + foldsCalls) + (openCalls + (openCalls + foldsCalls))))))) ≤ 2 ^ 90 := by
  simp only [commitCalls, tCommitCalls, labelCalls, openCalls, foldsCalls, Calls.levelCost, Calls.proverCosts,
    Calls.verifierCosts, blocks, grindTries]
  norm_num

theorem prefixWithZ_bind_cost {β : Type} (witness : Witness)
    (f : Option (Prover.Committed indexShapeD) × Columns → OracleComp ZSpec β) (E : Nat)
    (hf : ∀ x, Common.QueryCostAtMost (f x) zCost E) :
    Common.QueryCostAtMost (prefixWith callH callPi liftZ witness >>= f) zCost (commitCalls + E) := by
  have _ : ZkLayout := wZkLayout
  unfold prefixWith
  simp only [bind_assoc, pure_bind]
  refine cost_bind (a := 2 ^ 54 * 5 + 32) (b := E) (Calls.commitH_cost hashCost_zCost indexShapeD_valid _)
    (fun index ↦ ?_) (Nat.le_refl _)
  rw [show Security.Membership.uniformDraw Spec.Chacha.streamPadding paddingCount =
    Rpm.liftCoins (LeanPcs.draws paddingCount LeanPcs.uniformWord) from rfl]
  generalize paddingCount = k
  exact liftZ_liftCoins_bind_cost (α := List K) _ _ E fun _ _ ↦ hf _

/-- What the masked prover does after `α`, from `T`'s masks on. -/
theorem maskedAfterAlpha_cost (st : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (a : E × Chain)
    (h1 : a.2.state.length = 32) (h2 : a.2.pending = [])
    (hl : blocks (label (indexComOf index) st).length ≤ labelCalls) :
    Common.QueryCostAtMost (liftZ (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2)))) >>= fun tm ↦
      @maskedCommitH tZkLayout _ _ callH callPi tDataVars Spec.Frame.logInvRate (tWordsOf (tDataAt st cols a.1)) tm
        >>= fun c ↦ match c with
        | none => do
          let _ ← @zkProveStopH wZkLayout _ _ callH callPi _ _ wC default grindTries
          pure none
        | some tC => do
          let (revealed, r) ← claimsWith callPi st (indexComOf index) wC.commitment tC.commitment a.2 cols
          let wO ← @zkProveStopH wZkLayout _ _ callH callPi _ _ wC
            (match r with
              | some (_, claims) => wPointOf claims.witness.point
              | none => default) grindTries
          let iO ← indexOpenWith callH callPi index r
          let tO ← @zkProveStopH tZkLayout _ _ callH callPi _ _ tC
            (match r with
              | some (_, claims) => tPointOf claims.copy.point
              | none => default) grindTries
          pure (some (proofOfAll index (tDataAt st cols a.1) wC.commitment tC.commitment revealed r wO iO tO)))
      zCost (tCommitCalls + ((labelCalls + 10) + ((openCalls + foldsCalls) + (openCalls + (openCalls + foldsCalls)))))
      := by
  have _ : ZkLayout := wZkLayout
  refine liftZ_liftCoins_bind_cost _ _ _ fun tm htm ↦ ?_
  refine cost_bind (a := tCommitCalls) (tCommitZ_cost _ tm (length_of_mem_support_draws _ _ tm htm))
    (fun c ↦ ?_) le_rfl
  rcases c with _ | tC
  · exact (cost_bind (wOpenZ_cost _ _) (fun _ ↦ cost_pure _ 0) le_rfl).mono (by omega)
  refine cost_bind (a := labelCalls + 10) ((claimsWithZ_cost _ _ _ _ h1 h2 _).mono
    (Nat.add_le_add_right hl 10)) (fun y ↦ ?_) le_rfl
  refine cost_bind (wOpenZ_cost _ _) (fun _ ↦ ?_) le_rfl
  refine cost_bind (indexOpenWithZ_cost _ _) (fun _ ↦ ?_) le_rfl
  exact (cost_bind (tOpenZ_cost _ _) (fun _ ↦ cost_pure _ 0) le_rfl).mono (by omega)

/-- **The masked prover makes at most `2^90` calls** in the transfer's oracles. -/
theorem maskedCost_holds : MaskedCost := by
  intro st w hst
  have _ : ZkLayout := wZkLayout
  have hl : ∀ index, blocks (label index st).length ≤ labelCalls := blocks_label_le hst
  have hown := maskedOwn_le
  unfold maskedZ maskedProverWith
  refine (prefixWithZ_bind_cost w _ (tCommitCalls + ((labelCalls + 2) + (tCommitCalls + ((labelCalls + 10) +
    ((openCalls + foldsCalls) + (openCalls + (openCalls + foldsCalls))))))) fun x ↦ ?_).mono hown
  refine liftZ_liftCoins_bind_cost _ _ _ fun wm hwm ↦ ?_
  refine cost_bind (a := tCommitCalls) (wCommitZ_cost _ wm (length_of_mem_support_draws _ _ wm hwm))
    (fun c ↦ ?_) le_rfl
  rcases c with _ | wC
  · exact cost_pure _ _
  refine Calls.cost_bind_of_support (a := labelCalls + 2) ((alphaWithZ_cost _ _ _).mono
    (Nat.add_le_add_right (hl _) 2)) fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := mem_support_alphaWithZ ha
  exact maskedAfterAlpha_cost st x.1 x.2 wC a h1 h2 (hl _)

/-- info: 'Membership.Zk.Compose.maskedCost_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maskedCost_holds

end Membership.Zk.Compose

end
