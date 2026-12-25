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

open Security

-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked LeanPcs.Zk.Masked.Calls Spec.Membership
open LeanPcs.Zk.Calls (HashCost blocks cost_bind cost_pure)
open LeanPcs.Zk (ZSpec callH callPi chain hashCost_zCost length_of_mem_support_draws liftZ
    liftZ_liftCoins_bind_cost zCost)
open Spec.Prover (grindTries)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

section Generic

attribute [local instance] wZkLayout

section AnyOracles

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {cost : ι → Nat}
  {H : List UInt8 → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}

/-- The chain after `α` holds a digest and no scalars. -/
theorem mem_support_alphaWithG {statement : Statement} {indexCom wCom : Commitment} {r : E × Chain}
    (h : r ∈ support (alphaWith F statement indexCom wCom)) : r.2.state.length = 32 ∧ r.2.pending = [] := by
  unfold alphaWith at h
  simp only [mem_support_bind_iff] at h
  obtain ⟨_, -, h⟩ := h
  exact mem_support_sampleWithG h

variable (hc : HashCost cost H F)
include hc

/-- **`α`** costs the label's blocks and two calls. -/
theorem alphaWithG_cost (statement : Statement) (indexCom wCom : Commitment) :
    Common.QueryCostAtMost (alphaWith F statement indexCom wCom) cost
      (blocks (label indexCom statement).length + 2) := by
  unfold alphaWith
  refine LeanPcs.Zk.Calls.cost_bind_of_support (initWithG_cost hc _) fun chain hc' ↦ ?_
  obtain ⟨h1, h2⟩ := mem_support_initWithG hc'
  exact sampleWithG_cost hc (chainOk_absorbAll h1 h2 (by simp))

/-- **`s`, the revealed values and the claims** cost the label's blocks and ten calls. -/
theorem claimsWithG_cost (statement : Statement) (indexCom wCom tCom : Commitment) {chain : Chain}
    (h1 : chain.state.length = 32) (h2 : chain.pending = []) (cols : Columns) :
    Common.QueryCostAtMost (claimsWith F statement indexCom wCom tCom chain cols) cost
      (blocks (label indexCom statement).length + 10) := by
  unfold claimsWith
  refine cost_bind (a := 2) (b := blocks (label indexCom statement).length + 8)
    (sampleWithG_cost hc (chainOk_absorbAll h1 h2 (by simp))) (fun _ ↦ ?_) (by omega)
  exact cost_bind (verifyWithG_cost hc _ _ _ _) (fun _ ↦ cost_pure _ 0) (by omega)

end AnyOracles

theorem indexOpenWithZ_cost (index : Option (Prover.Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    Common.QueryCostAtMost (indexOpenWith callH callPi index r) zCost openCalls := by
  unfold indexOpenWith
  split
  · exact proveHG_cost hashCost_zCost indexShapeD_valid _ _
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
  simp only [commitCalls, tCommitCalls, labelCalls, openCalls, foldsCalls, LeanPcs.Zk.Calls.levelCost,
      LeanPcs.Zk.Calls.proverCosts,
    LeanPcs.Zk.Calls.verifierCosts, blocks, grindTries]
  norm_num

theorem prefixWithZ_bind_cost {β : Type} (witness : Witness)
    (f : Option (Prover.Committed indexShapeD) × Columns → OracleComp ZSpec β) (E : Nat)
    (hf : ∀ x, Common.QueryCostAtMost (f x) zCost E) :
    Common.QueryCostAtMost (prefixWith callH callPi liftZ witness >>= f) zCost (commitCalls + E) := by
  have _ : ZkLayout := wZkLayout
  unfold prefixWith
  simp only [bind_assoc, pure_bind]
  refine cost_bind (a := 2 ^ 54 * 5 + 32) (b := E) (LeanPcs.Zk.Calls.commitH_cost hashCost_zCost indexShapeD_valid _)
    (fun index ↦ ?_) (Nat.le_refl _)
  rw [show Security.Membership.uniformDraw Spec.Chacha.streamPadding paddingCount =
    Rpm.liftCoins (Security.LeanPcs.draws paddingCount Security.LeanPcs.uniformWord) from rfl]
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
  refine cost_bind (a := labelCalls + 10) ((claimsWithG_cost hashCost_zCost _ _ _ _ h1 h2 _).mono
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
  refine LeanPcs.Zk.Calls.cost_bind_of_support (a := labelCalls + 2) ((alphaWithG_cost hashCost_zCost _ _ _).mono
    (Nat.add_le_add_right (hl _) 2)) fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := mem_support_alphaWithG ha
  exact maskedAfterAlpha_cost st x.1 x.2 wC a h1 h2 (hl _)

end Membership.Zk.Compose

end
