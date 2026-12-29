module

public import Membership.Soundness.End
public import Membership.Claims.Accepts
public import PcsUse.Chain
public import PcsUse.Games
public import PcsUse.Complete
public import PcsUse.Sponge
public import PcsUse.Basic
public import PcsUse.Cost
public import LeanPcs.Sound.Calls
public import LeanPcs.Natural

/-!
# The traced experiment as a recorded game

The traced experiment (`experimentT`) is the setup's record, the adversary's record, then the frame check
(`experimentT_eq`, the shape of `PcsUse.recordedSeq`). Its events that need an accepted frame are no likelier than
in the **capped experiment** (`experimentC`, `Pr_capped`), which verifies the openings only when the frame could be
accepted: at most 64 claims, each well-formed, so its calls are bounded (`Chals.lean`, `experimentC_cost`).
-/

@[expose] public section

open Security

open OracleComp OracleSpec

namespace Membership.Soundness

open PcsUse.Chain

open Spec Spec.Membership Spec.Field LeanPcs.Protocol LeanPcs.Field
open Security.Frame (recorded)
open PcsUse (Always)

/-! ## Calls -/

/-- A list's `mapM`: every value is a list of the list's length whose elements have `P`. -/
theorem always_mapM {α β : Type} (f : α → Rpm.Comp β) {P : β → Prop} (hf : ∀ x, Always (f x) P) :
    ∀ l : List α, Always (l.mapM f) fun ys ↦ ys.length = l.length ∧ ∀ y ∈ ys, P y
  | [] => ⟨rfl, fun _ h ↦ by cases h⟩
  | x :: l => by
    rw [List.mapM_cons]
    refine PcsUse.always_bind (hf x) fun y hy ↦ PcsUse.always_bind (always_mapM f hf l) fun ys hys ↦ ?_
    refine ⟨by simp [hys.1], fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hys.2 z hz

/-! ### SHAKE256-320, Keccak-256 and `pcs_statement` -/

/-- **Keccak-256 over the model's `π` makes one call a block.** -/
theorem keccak_cost (d : Bytes) :
    (Keccak.keccak256With Rpm.queryPermutation d).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks d.length) := by
  rw [Rpm.queryCostAtMost_permutationCallCost_iff, Rpm.toOracleComp_keccak256With]
  exact PcsUse.keccak256With_cost d

theorem blocks_mono {m n : ℕ} (h : m ≤ n) : LeanPcs.Sound.Calls.blocks m ≤ LeanPcs.Sound.Calls.blocks n := by
  unfold LeanPcs.Sound.Calls.blocks
  have := Nat.div_le_div_right (c := 136) h
  omega

/-- Keccak-256 of at most `n` bytes costs at most `blocks n` permutation calls. -/
theorem keccak_cost_le (d : Bytes) {n : ℕ} (h : d.length ≤ n) :
    (Keccak.keccak256With Rpm.queryPermutation d).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks n) :=
  cost_mono (keccak_cost d) (blocks_mono h)

/-- **SHAKE256-320 over the model's `π` makes one call a block.** -/
theorem shake_cost (d : Bytes) :
    (Spec.LeanPcs.shake256_320With Rpm.queryPermutation d).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks d.length) := by
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    LeanPcs.Natural.shake256_320With_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
      (fun x f ↦ Rpm.toOracleComp_bind x f)]
  simp only [Rpm.toOracleComp_queryPermutation]
  exact PcsUse.hashCost.1 d

/-- SHAKE256-320 of at most `n` bytes costs at most `blocks n` permutation calls. -/
theorem shake_cost_le (d : Bytes) {n : ℕ} (h : d.length ≤ n) :
    (Spec.LeanPcs.shake256_320With Rpm.queryPermutation d).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks n) :=
  cost_mono (shake_cost d) (blocks_mono h)

/-- `h40(tag, x)`: the blocks count of `tag32 ‖ x`. -/
theorem h40_cost (tag x : Bytes) {n : ℕ} (h : (Spec.Frame.tag32 tag ++ x).length ≤ n) :
    (Spec.Frame.h40With Rpm.queryPermutation tag x).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks n) :=
  cost_map _ (cost_mono (shake_cost _) (blocks_mono h))

/-- `h40`'s value has 40 bytes. -/
theorem always_h40 (tag x : Bytes) :
    Always (Spec.Frame.h40With Rpm.queryPermutation tag x) fun h ↦ h.length = 40 :=
  PcsUse.always_map ((always_true _).mono fun d _ ↦ LeanPcs.digestBytes_length d)

/-- **`pcs_statement` of at most sixteen claims of at most `858` bytes makes at most `2^8` calls.** -/
theorem pcsStatement_cost (claims : List Bytes) (hk : claims.length ≤ 16) (hl : ∀ c ∈ claims, c.length ≤ 858) :
    (Spec.Frame.pcsStatementWith Rpm.queryPermutation claims).QueryCostAtMost Rpm.permutationCallCost (2 ^ 8) := by
  unfold Spec.Frame.pcsStatementWith
  have hc : ∀ c ∈ claims, (Spec.Frame.claimHashWith Rpm.queryPermutation c).QueryCostAtMost
      Rpm.permutationCallCost 7 := fun c hc ↦ by
    refine h40_cost _ _ (n := 890) ?_
    rw [List.length_append, Spec.Frame.tag32_length]
    have := hl c hc
    omega
  have ha : Always (claims.mapM (Spec.Frame.claimHashWith Rpm.queryPermutation)) fun hs ↦
      hs.length = claims.length ∧ ∀ h ∈ hs, h.length = 40 :=
    always_mapM _ (fun c ↦ always_h40 _ _) claims
  refine cost_mono (cost_bind_always (b := 5) (cost_mapM _ claims hc) ha fun hs hhs ↦ ?_) ?_
  · unfold Spec.Frame.statementOfHashesWith Spec.Frame.statementInput
    refine h40_cost _ _ (n := 673) ?_
    rw [List.length_append, List.length_append, Spec.Frame.tag32_length, List.length_flatten, List.length_singleton]
    have : (hs.map List.length).sum = hs.length * 40 := by
      rw [List.map_congr_left (g := fun _ ↦ 40) hhs.2, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [this, hhs.1]
    omega
  · have : claims.length * 7 ≤ 16 * 7 := Nat.mul_le_mul_right _ hk
    omega

/-- **`pcs_statement` of at most `MAX_PCS_CLAIMS_PER_STATEMENT = 64` claims of at most `858` bytes makes at most
`2^9` calls**: each claim's hash `7`, the statement's `20` (`33 + 40 · 64` bytes after the tag). -/
theorem pcsStatement_cost_max (claims : List Bytes) (hk : claims.length ≤ Spec.Frame.maxPcsClaimsPerStatement)
    (hl : ∀ c ∈ claims, c.length ≤ 858) :
    (Spec.Frame.pcsStatementWith Rpm.queryPermutation claims).QueryCostAtMost Rpm.permutationCallCost (2 ^ 9) := by
  unfold Spec.Frame.maxPcsClaimsPerStatement at hk
  unfold Spec.Frame.pcsStatementWith
  have hc : ∀ c ∈ claims, (Spec.Frame.claimHashWith Rpm.queryPermutation c).QueryCostAtMost
      Rpm.permutationCallCost 7 := fun c hc ↦ by
    refine h40_cost _ _ (n := 890) ?_
    rw [List.length_append, Spec.Frame.tag32_length]
    have := hl c hc
    omega
  have ha : Always (claims.mapM (Spec.Frame.claimHashWith Rpm.queryPermutation)) fun hs ↦
      hs.length = claims.length ∧ ∀ h ∈ hs, h.length = 40 :=
    always_mapM _ (fun c ↦ always_h40 _ _) claims
  refine cost_mono (cost_bind_always (b := 20) (cost_mapM _ claims hc) ha fun hs hhs ↦ ?_) ?_
  · unfold Spec.Frame.statementOfHashesWith Spec.Frame.statementInput
    refine h40_cost _ _ (n := 2593) ?_
    rw [List.length_append, List.length_append, Spec.Frame.tag32_length, List.length_flatten, List.length_singleton]
    have : (hs.map List.length).sum = hs.length * 40 := by
      rw [List.map_congr_left (g := fun _ ↦ 40) hhs.2, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [this, hhs.1]
    omega
  · have : claims.length * 7 ≤ 64 * 7 := Nat.mul_le_mul_right _ hk
    omega

/-! ## The traced experiment's parts -/

/-- The setup, its calls not recorded. -/
def setupC : Rpm.Comp (Option Spec.LeanPcs.Commitment) :=
  (·.map (·.commitment)) <$> Spec.LeanPcs.Prover.commit Rpm.queryPermutation indexShape (indexWords ())

/-- The adversary, given the setup's commitment (none: the default frame). -/
def adv (adversary : Security.Membership.Adversary) : Option Spec.LeanPcs.Commitment → Rpm.Comp Security.Frame.Attempt
  | some index => adversary index
  | none => pure default

/-- The frame check after the setup's and the adversary's records, with the check `check`. -/
def checkWith (check : Spec.LeanPcs.Commitment → Security.Frame.Attempt → Rpm.Comp (Option FrameReads))
    (z : (Option Spec.LeanPcs.Commitment × Rpm.Log) × (Security.Frame.Attempt × Rpm.Log)) : Rpm.Comp TraceOutcome :=
  match z.1.1 with
  | none => pure ⟨default, z.1.2 ++ z.2.2, none, none⟩
  | some index => (fun reads ↦ ⟨z.2.1, z.1.2 ++ z.2.2, some index, reads⟩) <$> check index z.2.1

/-- **The traced experiment is the setup's record, the adversary's record, then the frame check.** -/
theorem experimentT_eq (adversary : Security.Membership.Adversary) :
    experimentT adversary = PcsUse.recordedSeq setupC (adv adversary) >>= checkWith acceptsT := by
  unfold experimentT PcsUse.recordedSeq
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨index, setupLog⟩ := p
  rcases index with _ | index
  · show _ = recorded (pure default : Rpm.Comp Security.Frame.Attempt) >>= _
    rw [PcsUse.recorded_pure, pure_bind]
    simp [checkWith]
  · refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    simp only [checkWith, map_eq_bind_pure_comp]
    rfl

/-! ## The capped experiment -/

/-- **A frame that could be accepted**: at most 64 claims, each well-formed. -/
def capped (attempt : Security.Frame.Attempt) : Bool :=
  decide ((attempt.openings.map Prod.fst).length ≤ Spec.Frame.maxPcsClaimsPerStatement) &&
    (attempt.openings.map Prod.fst).all Spec.Frame.wellFormed

/-- The frame check, only for a frame that could be accepted. -/
def acceptsC (index : Spec.LeanPcs.Commitment) (attempt : Security.Frame.Attempt) : Rpm.Comp (Option FrameReads) :=
  if capped attempt then acceptsT index attempt else pure none

/-- **The capped experiment.** -/
def experimentC (adversary : Security.Membership.Adversary) : Rpm.Comp TraceOutcome :=
  PcsUse.recordedSeq setupC (adv adversary) >>= checkWith acceptsC

/-- An accepted frame could be accepted. -/
theorem capped_of_verdict {index : Spec.LeanPcs.Commitment} {attempt : Security.Frame.Attempt}
    {r : Option FrameReads} (h : verdict index attempt r = true) : capped attempt = true := by
  rcases r with _ | ⟨chals, returned, _ | ⟨verdicts, computed⟩⟩
  · cases h
  · simp only [verdict] at h
    split at h <;> simp at h
  · simp only [verdict] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, ⟨⟨⟨⟨-, hD⟩, hE⟩, -⟩, -⟩⟩ := h
      unfold capped
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hD, hE⟩
    · cases h

/-- A frame that could not be accepted is not. -/
theorem verdict_of_not_capped {index : Spec.LeanPcs.Commitment} {attempt : Security.Frame.Attempt}
    (h : capped attempt = false) (r : Option FrameReads) : verdict index attempt r = false := by
  by_contra hv
  rw [Bool.not_eq_false] at hv
  rw [capped_of_verdict hv] at h
  cases h

/-- **An event of an accepted frame is no likelier than in the capped experiment.** -/
theorem Pr_capped (adversary : Security.Membership.Adversary) (E : TraceOutcome → Prop)
    (hE : ∀ o, E o → o.accepted = true) :
    Rpm.Pr (Rpm.run (experimentT adversary)) E ≤ Rpm.Pr (Rpm.run (experimentC adversary)) E := by
  rw [experimentT_eq, experimentC]
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ (PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun z E' ↦ ?_) [])
  unfold checkWith
  rcases z.1.1 with _ | index
  · exact le_rfl
  · dsimp only
    unfold acceptsC
    by_cases hc : capped z.2.1 = true
    · simp only [hc, ite_true, le_rfl]
    · rw [PcsUse.Pr_runFrom_map]
      refine le_of_eq_of_le (PcsUse.Pr_runFrom_eq_zero _ _ _ fun r hr ↦ ?_) zero_le
      have := hE _ hr
      simp only [TraceOutcome.accepted] at this
      rw [verdict_of_not_capped (by simpa using hc)] at this
      exact Bool.false_ne_true this

/-! ## The capped experiment's calls -/

/-- leanPCS's commitment at the index's `2^24` words makes `setupCalls` calls. -/
theorem commitCost_index : LeanPcs.Zk.Masked.Calls.commitCost indexShape = Security.Membership.setupCalls := by
  decide +kernel

/-- leanPCS's opening at the index's `2^24` words makes at most `indexOpenCalls` calls. -/
theorem openCost_index :
    LeanPcs.Zk.Masked.Calls.openCost Spec.Prover.grindTries indexShape = Security.Membership.indexOpenCalls := by
  decide +kernel

/-- The capped setup costs at most `setupCalls`. -/
theorem setupC_cost : setupC.QueryCostAtMost Rpm.permutationCallCost Security.Membership.setupCalls :=
  cost_map _ (commitCost_index ▸ PcsUse.commit_cost' _ _)

/-- An adversary within budget `Q` costs at most `Q`. -/
theorem adv_cost {adversary : Security.Membership.Adversary} {Q : ℕ} (h : Budget adversary Q) :
    ∀ i, (adv adversary i).QueryCostAtMost Rpm.permutationCallCost Q
  | some index => h index
  | none => trivial

end Membership.Soundness

end
