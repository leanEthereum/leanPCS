-- New here: a membership proof's calls, sharp: the honest, masked and simulated provers each make at most `2^33`.
module

public import Membership.Zk.Compose.Multi.Abort
public import Membership.Zk.Compose.Real.Cost
public import PcsUse.Cost

/-!
# A proof's calls

The provers' calls at the deployed shapes, from leanPCS's counts level by level (`PcsUse.Cost`): the index's `2^24`
words, `W`'s `2^26` and `T`'s `2^28` at rate `1/2`, each opening's grinds (`2^25` nonces a grind, its whole search
counted) the bulk of them. For a statement in scope the label is two blocks (`blocks_label_inScope`).

* **`maskedProverWith_cost`**: `hybW1`'s prover over any oracles whose tree hash costs the blocks of its message and
  whose permutation one (`HashCost`), and whose coins are free, makes at most `maskedBudget` calls; so `maskedA`
  (an environment's, `maskedA_cost`), `maskedZ` (the transfer's oracles, `maskedZ_cost`) and `maskedRpm` (the model's,
  `maskedRpm_cost`).
* `maskedBudget ≤ 2^33` (`maskedBudget_le`): about `2^32.38`, of which the openings' `81` grinds `2^32.34`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose.Multi

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk.Masked.Calls (HashCost blocks cost_bind cost_pure commitCost openCost foldsCost)
open LeanVM.Prover (grindTries)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

-- The deployed index is a large computation: never unfold it.
attribute [local irreducible] deployedIndex

/-! ## The label of a statement in scope -/

/-- **A statement in scope has a label of two blocks**: `78` bytes and its resolved claim's `98`. -/
theorem blocks_label_inScope {statement : Statement} {witness : Witness} (h : InScope statement witness)
    (index : Commitment) : blocks (label index statement).length = 2 := by
  rw [label_length, resolvedClaim_length h.1 h.2]
  rfl

/-- The index's shape: `2^24` words at rate `1/2`. -/
theorem indexShapeD_eq : indexShapeD = ⟨24, 1⟩ := by
  simp only [indexShapeD, Completeness.deployedIndex_vars]
  rfl

/-- `W`'s shape in its layout: `2^26` words at rate `1/2`. -/
abbrev wShapeD : Shape := ⟨wDataVars + 2, Spec.Frame.logInvRate⟩

/-- `T`'s shape in its layout: `2^28` words at rate `1/2`. -/
abbrev tShapeD : Shape := ⟨tDataVars + 2, Spec.Frame.logInvRate⟩

/-! ## The chain and the provers over any oracles -/

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {cost : ι → Nat}
  {H : List UInt8 → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}

theorem mem_support_initWithG {label : Spec.Bytes} {chain : Chain}
    (h : chain ∈ support (Chain.initWith F label)) : chain.state.length = 32 ∧ chain.pending = [] := by
  unfold Chain.initWith at h
  simp only [bind_pure_comp, support_map, Set.mem_image] at h
  obtain ⟨d, -, rfl⟩ := h
  exact ⟨LeanVM.Protocol.KeccakHash.digestBytes_length _, rfl⟩

theorem mem_support_sampleWithG {chain : Chain} {r : E × Chain} (h : r ∈ support (chain.sampleWith F)) :
    r.2.state.length = 32 ∧ r.2.pending = [] := by
  unfold Chain.sampleWith at h
  simp only [bind_pure_comp, support_map, Set.mem_image] at h
  obtain ⟨d, -, rfl⟩ := h
  exact ⟨LeanVM.Protocol.KeccakHash.digestBytes_length _, rfl⟩

theorem mem_support_alphaWithG {statement : Statement} {indexCom wCom : Commitment} {r : E × Chain}
    (h : r ∈ support (alphaWith F statement indexCom wCom)) : r.2.state.length = 32 ∧ r.2.pending = [] := by
  unfold alphaWith at h
  simp only [mem_support_bind_iff] at h
  obtain ⟨_, -, h⟩ := h
  exact mem_support_sampleWithG h

variable (hc : HashCost cost H F)
include hc

section Chain

attribute [local instance] wZkLayout

theorem initWithG_cost (label : Spec.Bytes) :
    Common.QueryCostAtMost (Chain.initWith F label) cost (blocks label.length) := by
  unfold Chain.initWith
  exact cost_bind (Calls.keccak256With_cost hc label) (fun _ ↦ cost_pure _ 0) (by omega)

theorem sampleWithG_cost {chain : Chain} (h : ChainOk chain) :
    Common.QueryCostAtMost (chain.sampleWith F) cost 2 := by
  unfold Chain.sampleWith
  refine cost_bind (b := 0) (Calls.keccak256With_cost hc _) (fun _ ↦ cost_pure _ 0) ?_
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

theorem alphaWithG_cost (statement : Statement) (indexCom wCom : Commitment) :
    Common.QueryCostAtMost (alphaWith F statement indexCom wCom) cost
      (blocks (label indexCom statement).length + 2) := by
  unfold alphaWith
  refine Calls.cost_bind_of_support (initWithG_cost hc _) fun chain hc' ↦ ?_
  obtain ⟨h1, h2⟩ := mem_support_initWithG hc'
  exact sampleWithG_cost hc (chainOk_absorbAll h1 h2 (by simp))

theorem verifyWithG_cost (index : Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    Common.QueryCostAtMost (Spec.Membership.verifyWith F index statement stream logRows) cost
      (blocks (label index statement).length + 8) := by
  unfold Spec.Membership.verifyWith
  split
  · exact cost_pure _ _
  refine cost_bind (a := blocks (label index statement).length + 8) (b := 0) ?_ (fun r ↦ ?_) (by omega)
  · unfold reduceWith
    split
    · split
      · exact cost_pure _ _
      refine Calls.cost_bind_of_support (initWithG_cost hc _) fun c0 hc0 ↦ ?_
      obtain ⟨h1, h2⟩ := mem_support_initWithG hc0
      refine (Calls.cost_bind_of_support (b := 6) (sampleWithG_cost hc (chainOk_absorbAll h1 h2 (by simp)))
        fun r1 hr1 ↦ ?_).mono (by omega)
      obtain ⟨h1, h2⟩ := mem_support_sampleWithG hr1
      refine (Calls.cost_bind_of_support (b := 4) (sampleWithG_cost hc (chainOk_absorbAll h1 h2 (by simp)))
        fun r2 hr2 ↦ ?_).mono (by omega)
      obtain ⟨h1, h2⟩ := mem_support_sampleWithG hr2
      refine (Calls.cost_bind_of_support (b := 2) (sampleWithG_cost hc (chainOk_absorbAll h1 h2 (by simp)))
        fun r3 hr3 ↦ ?_).mono (by omega)
      obtain ⟨h1, h2⟩ := mem_support_sampleWithG hr3
      refine (Calls.cost_bind_of_support (b := 0) (sampleWithG_cost hc ⟨h1, by simp [h2]⟩)
        fun r4 _ ↦ cost_pure _ _).mono (by omega)
    · exact cost_pure _ _
  · rcases r with _ | reduced
    · exact cost_pure _ _
    · dsimp only
      split
      · split <;> exact cost_pure _ _
      · exact cost_pure _ _

theorem claimsWithG_cost (statement : Statement) (indexCom wCom tCom : Commitment) {chain : Chain}
    (h1 : chain.state.length = 32) (h2 : chain.pending = []) (cols : Columns) :
    Common.QueryCostAtMost (claimsWith F statement indexCom wCom tCom chain cols) cost
      (blocks (label indexCom statement).length + 10) := by
  unfold claimsWith
  refine cost_bind (a := 2) (b := blocks (label indexCom statement).length + 8)
    (sampleWithG_cost hc (chainOk_absorbAll h1 h2 (by simp))) (fun _ ↦ ?_) (by omega)
  exact cost_bind (verifyWithG_cost hc _ _ _ _) (fun _ ↦ cost_pure _ 0) (by omega)

theorem indexOpenWithG_cost (index : Option (Prover.Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    Common.QueryCostAtMost (indexOpenWith H F index r) cost (openCost grindTries indexShapeD) := by
  unfold indexOpenWith
  split
  · exact Calls.proveH_cost' hc indexShapeD_valid _ _ _
  · exact cost_pure _ _

end Chain

section W

attribute [local instance] wZkLayout

theorem wCommitG_cost (data : Vector K (ZkLayout.dataLen wDataVars)) (masks : List (Vector K (2 ^ (wDataVars + 2))))
    (hm : masks.length = zkAttempts) :
    Common.QueryCostAtMost (maskedCommitH H F Spec.Frame.logInvRate data masks) cost
      (zkAttempts * (commitCost wShapeD + (wDataVars + 2))) := by
  rw [← hm]
  exact Calls.zkCommitH_cost' hc _ data masks

theorem wOpenG_cost (c : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (p : Vector E wDataVars) :
    Common.QueryCostAtMost (zkProveStopH H F c p grindTries) cost
      (openCost grindTries wShapeD + foldsCost wShapeD) :=
  Calls.zkProveStopH_cost'' hc wValid c p grindTries

end W

section T

attribute [local instance] tZkLayout

theorem tCommitG_cost (data : Vector K (ZkLayout.dataLen tDataVars)) (masks : List (Vector K (2 ^ (tDataVars + 2))))
    (hm : masks.length = zkAttempts) :
    Common.QueryCostAtMost (maskedCommitH H F Spec.Frame.logInvRate data masks) cost
      (zkAttempts * (commitCost tShapeD + (tDataVars + 2))) := by
  rw [← hm]
  exact Calls.zkCommitH_cost' hc _ data masks

theorem tOpenG_cost (c : Prover.Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) (p : Vector E tDataVars) :
    Common.QueryCostAtMost (zkProveStopH H F c p grindTries) cost
      (openCost grindTries tShapeD + foldsCost tShapeD) :=
  Calls.zkProveStopH_cost'' hc tValid c p grindTries

end T

/-- **`hybW1`'s prover's calls after `α`**: `T`'s commitment, the claims, the three openings. -/
def afterAlphaBudget : Nat :=
  zkAttempts * (commitCost tShapeD + (tDataVars + 2)) + ((2 + 10) +
    ((openCost grindTries wShapeD + foldsCost wShapeD) +
      (openCost grindTries indexShapeD + (openCost grindTries tShapeD +
        foldsCost tShapeD))))

/-- **`hybW1`'s prover's calls**: the index's commitment, `W`'s, `α`, and what follows. -/
def maskedBudget : Nat :=
  commitCost indexShapeD + (zkAttempts * (commitCost wShapeD + (wDataVars + 2)) +
    ((2 + 2) + afterAlphaBudget))

variable (lift : ∀ {α : Type}, Rpm.Comp α → OracleComp spec α)
  (hlift : ∀ {α β : Type} (c : Rpm.Coins α) (f : α → OracleComp spec β) (E : Nat),
    (∀ a ∈ support c.toProbComp, Common.QueryCostAtMost (f a) cost E) →
    Common.QueryCostAtMost (lift (Rpm.liftCoins c) >>= f) cost E)
include hlift

theorem prefixWithG_bind_cost {β : Type} (witness : Witness)
    (f : Option (Prover.Committed indexShapeD) × Columns → OracleComp spec β) (E : Nat)
    (hf : ∀ x, Common.QueryCostAtMost (f x) cost E) :
    Common.QueryCostAtMost (prefixWith H F lift witness >>= f) cost (commitCost indexShapeD + E) := by
  have _ : ZkLayout := wZkLayout
  unfold prefixWith
  simp only [bind_assoc, pure_bind]
  refine cost_bind (a := commitCost indexShapeD) (b := E) (Calls.commitH_cost' hc indexShapeD _)
    (fun index ↦ ?_) le_rfl
  rw [show Security.Membership.uniformDraw Spec.Chacha.streamPadding paddingCount =
    Rpm.liftCoins (LeanPcs.draws paddingCount LeanPcs.uniformWord) from rfl]
  generalize paddingCount = k
  exact hlift _ _ E fun _ _ ↦ hf _

/-- What the masked prover does after `α`, from `T`'s masks on. -/
theorem maskedAfterAlphaG_cost (st : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (a : E × Chain)
    (h1 : a.2.state.length = 32) (h2 : a.2.pending = [])
    (hl : blocks (label (indexComOf index) st).length ≤ 2) :
    Common.QueryCostAtMost (lift (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2)))) >>= fun tm ↦
      @maskedCommitH tZkLayout _ _ H F tDataVars Spec.Frame.logInvRate (tWordsOf (tDataAt st cols a.1)) tm
        >>= fun c ↦ match c with
        | none => do
          let _ ← @zkProveStopH wZkLayout _ _ H F _ _ wC default grindTries
          pure none
        | some tC => do
          let (revealed, r) ← claimsWith F st (indexComOf index) wC.commitment tC.commitment a.2 cols
          let wO ← @zkProveStopH wZkLayout _ _ H F _ _ wC
            (match r with
              | some (_, claims) => wPointOf claims.witness.point
              | none => default) grindTries
          let iO ← indexOpenWith H F index r
          let tO ← @zkProveStopH tZkLayout _ _ H F _ _ tC
            (match r with
              | some (_, claims) => tPointOf claims.copy.point
              | none => default) grindTries
          pure (some (proofOfAll index (tDataAt st cols a.1) wC.commitment tC.commitment revealed r wO iO tO)))
      cost afterAlphaBudget := by
  have _ : ZkLayout := wZkLayout
  unfold afterAlphaBudget
  refine hlift _ _ _ fun tm htm ↦ ?_
  refine cost_bind (tCommitG_cost hc _ tm (length_of_mem_support_draws _ _ tm htm)) (fun c ↦ ?_) le_rfl
  rcases c with _ | tC
  · exact (cost_bind (wOpenG_cost hc _ _) (fun _ ↦ cost_pure _ 0) le_rfl).mono (by omega)
  refine cost_bind (a := 2 + 10) ((claimsWithG_cost hc _ _ _ _ h1 h2 _).mono
    (Nat.add_le_add_right hl 10)) (fun y ↦ ?_) le_rfl
  refine cost_bind (wOpenG_cost hc _ _) (fun _ ↦ ?_) le_rfl
  refine cost_bind (indexOpenWithG_cost hc _ _) (fun _ ↦ ?_) le_rfl
  exact (cost_bind (tOpenG_cost hc _ _) (fun _ ↦ cost_pure _ 0) le_rfl).mono (by omega)

/-- **`hybW1`'s prover makes at most `maskedBudget` calls** for a statement whose label is at most two blocks. -/
theorem maskedProverWith_cost (st : Statement) (w : Witness)
    (hl : ∀ index, blocks (label index st).length ≤ 2) :
    Common.QueryCostAtMost (maskedProverWith H F lift st w) cost maskedBudget := by
  have _ : ZkLayout := wZkLayout
  unfold maskedProverWith maskedBudget
  refine prefixWithG_bind_cost hc lift hlift w _ _ fun x ↦ ?_
  refine hlift _ _ _ fun wm hwm ↦ ?_
  refine cost_bind (wCommitG_cost hc _ wm (length_of_mem_support_draws _ _ wm hwm)) (fun c ↦ ?_) le_rfl
  rcases c with _ | wC
  · exact cost_pure _ _
  refine Calls.cost_bind_of_support (a := 2 + 2) ((alphaWithG_cost hc _ _ _).mono
    (Nat.add_le_add_right (hl _) 2)) fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := mem_support_alphaWithG ha
  exact maskedAfterAlphaG_cost hc lift hlift st x.1 x.2 wC a h1 h2 (hl _)

end Generic

/-! ## The numbers -/

/-- **`hybW1`'s prover makes at most `2^33` calls**: about `2^32.38`. -/
theorem maskedBudget_le : maskedBudget ≤ 2 ^ 33 := by
  unfold maskedBudget afterAlphaBudget
  rw [indexShapeD_eq]
  decide +kernel

/-! ## In each model -/

/-- **`hybW1`'s prover in an environment** makes at most `2^33` calls, for a statement in scope. -/
theorem maskedA_cost {st : Statement} {w : Witness} (h : InScope st w) :
    Common.QueryCostAtMost (maskedA st w) envCost (2 ^ 33) := by
  have _ : ZkLayout := wZkLayout
  exact (maskedProverWith_cost hashCost_envOps (fun c ↦ liftE c)
    (fun c f E hf ↦ liftE_liftCoins_bind_cost c f E hf) st w fun index ↦
      (blocks_label_inScope h index).le).mono maskedBudget_le

/-- **`hybW1`'s prover, a refusal read as no proof**, in an environment. -/
theorem maskedE_cost {st : Statement} {w : Witness} (h : InScope st w) :
    Common.QueryCostAtMost (maskedE st w) envCost (2 ^ 33) := by
  have _ : ZkLayout := wZkLayout
  unfold maskedE
  rw [map_eq_bind_pure_comp]
  exact cost_bind (maskedA_cost h) (fun _ ↦ cost_pure _ 0) (by omega)

/-- **`hybW1`'s prover in the transfer's oracles** makes at most `2^33` calls, for a statement in scope. -/
theorem maskedZ_cost {st : Statement} {w : Witness} (h : InScope st w) :
    Common.QueryCostAtMost (maskedZ st w) zCost (2 ^ 33) := by
  have _ : ZkLayout := wZkLayout
  exact (maskedProverWith_cost hashCost_zCost (fun c ↦ liftZ c) (fun c f E hf ↦ liftZ_liftCoins_bind_cost c f E hf)
    st w fun index ↦ (blocks_label_inScope h index).le).mono maskedBudget_le

end Membership.Zk.Compose.Multi

/-- info: 'Membership.Zk.Compose.Multi.maskedE_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.maskedE_cost

/-- info: 'Membership.Zk.Compose.Multi.maskedZ_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.maskedZ_cost

end
