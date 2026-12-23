-- New here: a membership proof's calls, sharp: the honest, masked and simulated provers each make at most `2^33`.
module

public import Membership.Zk.Compose.Multi.Abort
public import Membership.Zk.Compose.Real.Cost
public import PcsUse.Cost
public import Membership.Completeness.Games

/-!
# A proof's calls

The provers' calls at the deployed shapes, from leanPCS's counts level by level (`PcsUse.Cost`): the index's `2^24`
words, `W`'s `2^26` and `T`'s `2^28` at rate `1/2`, each opening's grinds (`2^25` nonces a grind, its whole search
counted) the bulk of them. For a statement in scope the label is two blocks (`blocks_label_inScope`). Each bound is
about `2^32.4`, below `2^33`:

* **`maskedProverWith_cost`**: `hybW1`'s prover over any oracles whose tree hash costs the blocks of its message and
  whose permutation one (`HashCost`), its coins free, makes at most `maskedBudget` calls (`maskedBudget_le`); so in an
  environment (`maskedA_cost`, `maskedE_cost`), in the transfer's oracles (`maskedZ_cost`) and in the model
  (`maskedNone_cost`, through `toModel`).
* **`honestProof_cost`**: the deployed prover in the model, through completeness's staged prover (`proveAll_cost'`,
  with `PcsUse.commit_cost'`, `PcsUse.prove_cost'`).
* **`fakeProof_cost`**: the simulator's proof as an environment's (`toE`): its parts in an environment read in the game
  and back (`toE_embedE_cost`, a reprogramming three calls), the Merkle-lazy commitments and openings
  (`lazyCommitE_cost'`, `lazyProveE_cost'`); `fakeBudget_le`.
* **`proofCost_holds`**, **`proofCostR_holds`**: `ProofCost maskedE (2^33)` and `ProofCostR (2^33)`.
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
open LeanVM.Protocol.Verifier (levelHeight)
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

/-- **`toModel`'s steps cost what `zCost` charges**: a coin nothing, SHAKE256-320 over `π` the blocks of its
message, a call of `π` one. -/
theorem toModel_cost (t : ZSpec.Domain) :
    Common.QueryCostAtMost (toModel t) Common.permutationCallCost (zCost t) := by
  have _ : ZkLayout := wZkLayout
  rcases t with n | data | q
  · exact Common.isWeightBound_query Common.permutationCallCost (.inl n)
  · rw [show zCost (.inr (.inl data)) = blocks data.length from Calls.shakePad_length data]
    exact PcsUse.hashCost.1 data
  · exact Common.isWeightBound_query Common.permutationCallCost (.inr q)

/-- **`hybW1`'s prover in the model**, a refusal read as no proof, makes at most `2^33` calls of `π`, `π⁻¹`, for a
statement in scope. -/
theorem maskedNone_cost {st : Statement} {w : Witness} (h : InScope st w) :
    (maskedNone st w).QueryCostAtMost Rpm.permutationCallCost (2 ^ 33) := by
  have _ : ZkLayout := wZkLayout
  unfold maskedNone
  rw [Rpm.queryCostAtMost_permutationCallCost_iff, Rpm.toOracleComp_map, toOracleComp_maskedRpm,
    map_eq_bind_pure_comp]
  exact cost_bind (Common.isWeightBound_simulateQ toModel zCost Common.permutationCallCost toModel_cost
    (maskedZ_cost h)) (fun _ ↦ cost_pure _ 0) (by omega)

/-! ## The deployed prover -/

section Deployed

open Membership.Completeness (CostE costE_bind costE_lift costE_pure costE_someOr costE_bind_always costE_mono
  drawsW_cost stageA_cost alwaysOk_stageA stageS_cost commitS proveS proveAll Fail)

theorem commitS_cost' {ε : Type} (err : Fail → ε) (shape : Shape) (words : Vector K (2 ^ shape.n)) (f : Fail) :
    CostE (commitS Rpm.queryPermutation err shape words f) (commitCost shape) :=
  costE_someOr (PcsUse.commit_cost' shape words) _

theorem proveS_cost' {ε : Type} (err : Fail → ε) {shape : Shape} (hv : shape.Valid)
    (c : Prover.Committed shape) (z : Vector E shape.n) (f : Fail) :
    CostE (proveS Rpm.queryPermutation err c z f) (openCost grindTries shape) :=
  costE_someOr (PcsUse.prove_cost' hv c z) _

/-- **The deployed prover, staged, makes at most `2^33` calls** for a well-formed statement: the three commitments
(`2^24`, `2^26`, `2^28` words), the chain and the three openings; about `2^32.36`. -/
theorem proveAll_cost' {ε : Type} (err : Fail → ε) {st : Statement} (hwf : st.wellFormed = true) (cells : Array K) :
    CostE (proveAll Rpm.queryPermutation Security.Membership.uniformDraw err deployedIndex st cells) (2 ^ 33) := by
  have hv0 : (⟨deployedIndex.vars, Spec.Frame.logInvRate⟩ : Shape).Valid := by
    rw [Completeness.deployedIndex_vars]; decide
  have hv2 : (⟨deployedIndex.vars + 2, Spec.Frame.logInvRate⟩ : Shape).Valid := by
    rw [Completeness.deployedIndex_vars]; decide
  have hv4 : (⟨deployedIndex.vars + 4, Spec.Frame.logInvRate⟩ : Shape).Valid := by
    rw [Completeness.deployedIndex_vars]; decide
  have h : CostE (proveAll Rpm.queryPermutation Security.Membership.uniformDraw err deployedIndex st cells)
      (commitCost ⟨deployedIndex.vars, Spec.Frame.logInvRate⟩ + (0 +
        (commitCost ⟨deployedIndex.vars + 2, Spec.Frame.logInvRate⟩ + (3 +
          (commitCost ⟨deployedIndex.vars + 4, Spec.Frame.logInvRate⟩ + (8 +
            (openCost grindTries ⟨deployedIndex.vars + 2, Spec.Frame.logInvRate⟩ +
              (openCost grindTries ⟨deployedIndex.vars, Spec.Frame.logInvRate⟩ +
                (openCost grindTries ⟨deployedIndex.vars + 4, Spec.Frame.logInvRate⟩ + 0))))))))) := by
    unfold proveAll
    refine costE_bind (commitS_cost' _ _ _ _) fun ic ↦ ?_
    refine costE_bind (costE_lift (drawsW_cost _)) fun d ↦ ?_
    refine costE_bind (commitS_cost' _ _ _ _) fun wc ↦ ?_
    refine costE_bind_always (stageA_cost _ _ hwf _ _ _ _) (alwaysOk_stageA _ _ _ _ _ _ _) fun a ha ↦ ?_
    refine costE_bind (commitS_cost' _ _ _ _) fun tc ↦ ?_
    refine costE_bind (stageS_cost _ _ Completeness.logRows_circuit _ _ _ _ _ ha _) fun v ↦ ?_
    refine costE_bind (proveS_cost' _ hv2 _ _ _) fun _ ↦ costE_bind (proveS_cost' _ hv0 _ _ _) fun _ ↦ ?_
    exact costE_bind (proveS_cost' _ hv4 _ _ _) fun _ ↦ costE_pure _ _
  refine costE_mono h ?_
  rw [Completeness.deployedIndex_vars]
  decide +kernel

/-- **The deployed prover makes at most `2^33` calls of `π`, `π⁻¹`** for a statement in scope. -/
theorem honestProof_cost {st : Statement} {w : Witness} (h : InScope st w) :
    (Security.Membership.honestProof st w).QueryCostAtMost Rpm.permutationCallCost (2 ^ 33) := by
  have hwf : st.wellFormed = true := Completeness.wellFormed_of_valid (choice := ⟨st, w⟩) ⟨h.1, h.2⟩
  rw [Security.Membership.honestProof, Spec.Membership.proveWith, Spec.Membership.proveIndexWith,
    Completeness.proveCellsWith_eq Rpm.queryPermutation Security.Membership.uniformDraw
      (Completeness.failOut ⟨st, w⟩)]
  exact Membership.Soundness.cost_map _ (proveAll_cost' _ hwf _)

end Deployed

/-- **A proof's calls in the model**: the deployed prover's and `hybW1`'s make at most `2^33` calls of `π`, `π⁻¹`
for a request in scope. -/
theorem proofCostR_holds : ProofCostR (2 ^ 33) where
  deployed _ _ h := honestProof_cost h
  masked _ _ h := maskedNone_cost h

/-! ## The simulator's proof -/

/-- **An environment's query read in the game and back** (`toE ∘ embedE`): as itself, a reprogramming three calls
(`H` asked at the point, then reprogrammed). -/
def embedCost : ESpec.Domain → Nat
  | .inl t => envCost (.inl t)
  | .inr _ => 3

/-- **The game's query in an environment** (`lspecToE`): a query of `ZSpec` as itself, a programming two, a record
of leaves nothing. -/
def lCost : LSpec.Domain → Nat
  | .inl t => envCost (.inl t)
  | .inr (.inl _) => 2
  | .inr (.inr _) => 0

theorem askE_cost (t : ESpec.Domain) : Common.QueryCostAtMost (askE t) lCost (embedCost t) := by
  rcases t with t | ⟨data, digest⟩
  · exact Common.isWeightBound_query lCost (.inl t)
  · exact (Common.isWeightBound_query lCost (.inl (.inr (.inl data)))).bind fun _ ↦
      Common.isWeightBound_query lCost (.inr (.inl (data, digest)))

theorem lspecToE_cost (t : LSpec.Domain) : Common.QueryCostAtMost (lspecToE t) envCost (lCost t) := by
  rcases t with t | ⟨data, digest⟩ | leaves
  · exact Common.isWeightBound_query envCost (.inl t)
  · exact Common.isWeightBound_query envCost (.inr (data, digest))
  · exact Common.isWeightBound_pure _ _ _

/-- **An environment's computation read in the game and back** costs at most its calls, a reprogramming three. -/
theorem toE_embedE_cost {α : Type} {x : OracleComp ESpec α} {Q : Nat} (h : Common.QueryCostAtMost x embedCost Q) :
    Common.QueryCostAtMost (toE (embedE x)) envCost Q :=
  Common.isWeightBound_simulateQ lspecToE lCost envCost lspecToE_cost
    (Common.isWeightBound_simulateQ askE embedCost lCost askE_cost h)

theorem mem_support_toE_embedE {α : Type} {x : OracleComp ESpec α} {a : α} (h : a ∈ support (toE (embedE x))) :
    a ∈ support x :=
  support_simulateQ_subset askE x (support_simulateQ_subset lspecToE _ h)

/-- An environment's tree hash and permutation cost one call each, read in the game and back. -/
theorem hashCost_embed : HashCost embedCost envOps.hash envOps.perm where
  hash data := (Common.isWeightBound_query (spec := ESpec) embedCost (.inl (.inr (.inl data)))).mono (by
    simp only [embedCost, envCost, blocks]; omega)
  perm x := Common.isWeightBound_query (spec := ESpec) embedCost (.inl (.inr (.inr (.forward x))))

/-- **The Merkle-lazy commitment's budget** an attempt: the planted tree's leaves and the two out-of-domain points. -/
def lazyCommitCost (shape : Shape) : Nat :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => 2 ^ levelHeight shape.n first.whir + 2 * shape.n
  | _ => 0

/-- **The Merkle-lazy opening's budget**: the out-of-domain point, the claim's seed, the prover's moves run by the
driver at its costs (`lazyCostsE`), the verifier's run. -/
def lazyOpenCost (shape : Shape) : Nat :=
  shape.n + 8 + Calls.programCost lazyCostsE shape + foldsCost shape

section Lazy

variable [ZkLayout]

/-- **The Merkle-lazy commitment** on `k` masks within `k · lazyCommitCost`. -/
theorem lazyCommitE_cost' {n : Nat} (pick : Pick n) (logInvRate : Nat) (hv : ZkLayout.Valid n logInvRate) :
    ∀ masks : List (Vector K (2 ^ (n + 2))),
      Common.QueryCostAtMost (lazyCommit envOps pick logInvRate masks) envCost
        (masks.length * lazyCommitCost ⟨n + 2, logInvRate⟩)
  | [] => by
    unfold lazyCommit
    exact cost_pure _ _
  | masks :: rest => by
    unfold lazyCommit
    rw [List.length_cons, Nat.succ_mul]
    split
    · exact cost_pure _ _
    · obtain ⟨first, rest', hl, -⟩ := Calls.ladder_fits hv.zk.1
      have hl' : ladder (n + 2) logInvRate = some (first :: rest') := hl
      have hc : lazyCommitCost ⟨n + 2, logInvRate⟩ = 2 ^ levelHeight (n + 2) first.whir + 2 * (n + 2) := by
        simp only [lazyCommitCost, hl']
      simp only [hl']
      rw [hc]
      set L := 2 ^ levelHeight (n + 2) first.whir
      set R := rest.length * (L + 2 * (n + 2))
      refine cost_bind (a := 0) (b := L + 2 * (n + 2) + R) (cost_pure _ _) (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := L) (b := 2 * (n + 2) + R) (plantLevelsE_cost _) (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := n + 2) (b := (n + 2) + R) (Calls.oodPointWith_cost hashCost_envOps _ _)
        (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := n + 2) (b := R) (Calls.oodPointWith_cost hashCost_envOps _ _) (fun _ ↦ ?_) (by omega)
      split
      · exact cost_pure _ _
      · exact (lazyCommitE_cost' pick logInvRate hv rest).mono (by rw [hc])

/-- **The Merkle-lazy opening** within `lazyOpenCost`. -/
theorem lazyProveE_cost' {n : Nat} (pick : Pick n) (logInvRate : Nat) (hv : ZkLayout.Valid n logInvRate)
    (committed : LazyCommitted n) (p : Vector E n) (value : E) :
    Common.QueryCostAtMost (lazyProve envOps pick logInvRate committed p value) envCost
      (lazyOpenCost ⟨n + 2, logInvRate⟩) := by
  unfold lazyProve
  split
  · exact cost_pure _ _
  · obtain ⟨first, rest, hl, hf⟩ := Calls.ladder_fits hv.zk.1
    have hl' : ladder (n + 2) logInvRate = some (first :: rest) := hl
    have hn : n + 2 ≤ 32 := by
      have := hv.zk.1.2.1
      unfold LeanPcs.maxVariables at this
      exact this
    have hc : lazyOpenCost ⟨n + 2, logInvRate⟩ = (n + 2) + (8 + ((lazyCostsE.sample +
        Calls.levelsCost lazyCostsE (n + 2) 0 (first :: rest)) + foldsCost ⟨n + 2, logInvRate⟩)) := by
      simp only [lazyOpenCost, Calls.programCost, hl']
      omega
    simp only [hl']
    rw [hc]
    refine cost_bind (a := n + 2) (Calls.oodPointWith_cost hashCost_envOps _ _) (fun _ ↦ ?_) le_rfl
    refine cost_bind (a := 8) ((Calls.claimSeedWith_cost hashCost_envOps _ _ _).mono
      (Calls.claimSeed_le hv.zk.1)) (fun _ ↦ ?_) le_rfl
    refine cost_bind (interpE_cost _ _ _ _ (Or.inr ?_)) (fun r ↦ ?_) le_rfl
    · exact Calls.pCost_stopInK _ 1 Whir.initialFold _ (Calls.verifyWhir_cost' (c := lazyCostsE)
        (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) (first :: rest) _ _ _ _ _ (Calls.fits_costs hf hn le_rfl le_rfl))
    · rcases hp : r.2.proof with _ | proof
      · exact cost_pure _ _
      · refine cost_bind (Calls.verifyFoldsH_cost' hashCost_envOps hv.zk.1 _ _ _) (fun w ↦ ?_) (b := 0)
          (by omega)
        rcases w with _ | folds
        · exact cost_pure _ _
        · exact cost_pure _ _

end Lazy

/-- `alphaE` is `alphaWith` at an environment's permutation. -/
theorem alphaE_eq (statement : Statement) (indexCom wCom : Commitment) :
    alphaE statement indexCom wCom = alphaWith envOps.perm statement indexCom wCom := rfl

/-- **The simulator's proof's budget**: the index's commitment, `W`'s Merkle-lazy commitment, `α`, `T`'s, `s`, the
verifier's run, `W`'s Merkle-lazy opening, the index's, `T`'s. -/
def fakeBudget : Nat :=
  commitCost indexShapeD + (zkAttempts * lazyCommitCost wShapeD + ((2 + 2) + (zkAttempts * lazyCommitCost tShapeD +
    (2 + ((2 + 8) + (lazyOpenCost wShapeD + (openCost grindTries indexShapeD + lazyOpenCost tShapeD)))))))

theorem lazyCommitCost_w : lazyCommitCost wShapeD = 2 ^ 21 + 52 := by decide +kernel

theorem lazyCommitCost_t : lazyCommitCost tShapeD = 2 ^ 23 + 56 := by decide +kernel

theorem lazyOpenCost_w : lazyOpenCost wShapeD ≤ 25 * 2 ^ 26 + 2 ^ 20 := by decide +kernel

theorem lazyOpenCost_t : lazyOpenCost tShapeD ≤ 31 * 2 ^ 26 + 2 ^ 22 := by decide +kernel

theorem fakeBudget_le : fakeBudget ≤ 2 ^ 33 := by
  have h1 : commitCost indexShapeD = 5 * 2 ^ 19 + 24 := by rw [indexShapeD_eq]; decide +kernel
  have h2 : openCost grindTries indexShapeD ≤ 25 * 2 ^ 26 + 2 ^ 23 := by
    rw [indexShapeD_eq]; exact Calls.openCost_24
  have h3 := lazyCommitCost_w
  have h4 := lazyCommitCost_t
  have h5 := lazyOpenCost_w
  have h6 := lazyOpenCost_t
  unfold fakeBudget zkAttempts
  omega

/-- **The simulator's proof, as an environment's, makes at most `2^33` calls** for a statement in scope. -/
theorem fakeProof_cost {st : Statement} {w : Witness} (h : InScope st w) :
    Common.QueryCostAtMost (toE (fakeProof st)) envCost (2 ^ 33) := by
  have _ : ZkLayout := wZkLayout
  have hl : ∀ index, blocks (label index st).length ≤ 2 := fun index ↦ (blocks_label_inScope h index).le
  refine Common.QueryCostAtMost.mono ?_ fakeBudget_le
  unfold fakeProof fakeBudget
  simp only [@toE_bind wZkLayout Membership.Zk.W.w_facts, @toE_lazyCommit wZkLayout Membership.Zk.W.w_facts,
    @toE_lazyProve wZkLayout Membership.Zk.W.w_facts,
    @toE_lazyProve tZkLayout Membership.Zk.T.t_facts, @toE_lazyOps_lift wZkLayout Membership.Zk.W.w_facts]
  refine cost_bind (toE_embedE_cost (Calls.commitH_cost' hashCost_embed indexShapeD _)) (fun index ↦ ?_) le_rfl
  refine liftE_liftCoins_bind_cost _ _ _ fun wm hwm ↦ ?_
  refine cost_bind (@lazyCommitE_cost' wZkLayout _ _ _ ⟨rfl, rfl⟩ wm |>.mono (by
    rw [length_of_mem_support_draws _ _ wm hwm])) (fun wc ↦ ?_) le_rfl
  rw [alphaE_eq]
  refine Calls.cost_bind_of_support (a := 2 + 2) (toE_embedE_cost ((alphaWithG_cost hashCost_embed _ _ _).mono
    (Nat.add_le_add_right (hl _) 2))) fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := mem_support_alphaWithG (mem_support_toE_embedE ha)
  obtain ⟨_, ch⟩ := a
  dsimp only at h1 h2 ⊢
  refine liftE_liftCoins_bind_cost _ _ _ fun tm htm ↦ ?_
  refine cost_bind (@lazyCommitE_cost' tZkLayout _ _ _ ⟨rfl, rfl⟩ tm |>.mono (by
    rw [length_of_mem_support_draws _ _ tm htm])) (fun tc ↦ ?_) le_rfl
  refine cost_bind (a := 2) (toE_embedE_cost (sampleWithG_cost hashCost_embed (chainOk_absorbAll h1 h2 (by simp))))
    (fun sp ↦ ?_) le_rfl
  obtain ⟨_, _⟩ := sp
  dsimp only
  rw [show Security.Membership.uniformDraw Spec.Chacha.streamPadding paddingCount =
    Rpm.liftCoins (LeanPcs.draws paddingCount LeanPcs.uniformWord) from rfl]
  refine liftE_liftCoins_bind_cost _ _ _ fun _ _ ↦ ?_
  refine cost_bind (a := 2 + 8) (toE_embedE_cost ((verifyWithG_cost hashCost_embed _ _ _ _).mono
    (Nat.add_le_add_right (hl _) 8))) (fun r ↦ ?_) le_rfl
  refine cost_bind (a := lazyOpenCost wShapeD) (b := openCost grindTries indexShapeD + lazyOpenCost tShapeD)
    (@lazyProveE_cost' wZkLayout _ _ _ ⟨rfl, rfl⟩ _ _ _) (fun wO ↦ ?_) le_rfl
  obtain ⟨_, _⟩ := wO
  refine cost_bind (a := openCost grindTries indexShapeD) (b := lazyOpenCost tShapeD)
    (toE_embedE_cost (indexOpenWithG_cost hashCost_embed _ _)) (fun _ ↦ ?_) le_rfl
  refine cost_bind (a := lazyOpenCost tShapeD) (b := 0) (@lazyProveE_cost' tZkLayout _ _ _ ⟨rfl, rfl⟩ _ _ _)
    (fun tO ↦ ?_) (by omega)
  obtain ⟨_, _⟩ := tO
  exact cost_pure _ _

/-- **A proof's calls**: the simulator's proof and `hybW1`'s prover make at most `2^33` calls as an environment's,
for a request in scope. -/
theorem proofCost_holds : ProofCost maskedE (2 ^ 33) where
  fake _ _ h := fakeProof_cost h
  honest _ _ h := maskedE_cost h

end Membership.Zk.Compose.Multi

/-- info: 'Membership.Zk.Compose.Multi.maskedProverWith_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.maskedProverWith_cost

/-- info: 'Membership.Zk.Compose.Multi.maskedNone_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.maskedNone_cost

/-- info: 'Membership.Zk.Compose.Multi.honestProof_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.honestProof_cost

/-- info: 'Membership.Zk.Compose.Multi.fakeProof_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.fakeProof_cost

/-- info: 'Membership.Zk.Compose.Multi.maskedBudget_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.maskedBudget_le

/-- info: 'Membership.Zk.Compose.Multi.fakeBudget_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.fakeBudget_le

/-- info: 'Membership.Zk.Compose.Multi.maskedE_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.maskedE_cost

/-- info: 'Membership.Zk.Compose.Multi.proofCostR_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.proofCostR_holds

/-- info: 'Membership.Zk.Compose.Multi.proofCost_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.proofCost_holds

/-- info: 'Membership.Zk.Compose.Multi.maskedZ_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.Multi.maskedZ_cost

end
