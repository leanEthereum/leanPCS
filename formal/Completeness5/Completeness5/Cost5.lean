-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsCost.lean` (today's protocol) to v5z (`Defs.lean`'s staged run); leanerVM
-- `mumbai` 6175f1a0, MIT OR Apache-2.0: the block cost `hashBlocks` and the weight calculus
-- `Common.QueryCostAtMost`.
import Completeness5.Duplex5
import E2ECompleteness.PcsCost

/-!
# The block count of v5z's staged run

**`hcost_deployed5`**: the deployed v5z staged run (`stagedRun5`, `Defs.lean`) makes at most `2^48` block calls
(`hashBlocks`: a Keccak-256 of `n` bytes costs `⌊n / 136⌋ + 1`, a Keccak-f[1600] one).

Today's generic calculus (`PcsCost.lean`: `comCost`, `cost_proveClaimWithH28`, `cost_checkAllWithH`, `pOpen`,
`vOpen`, `blockFactor`) carries over; what is new is v5z's:

* **the reduction** (`qc_reduceWith5H_bind`): the label (`134` bytes, one block), `α` after `W`'s three scalars
  (`128` bytes), `s` after `T`'s (`128` bytes), `c₀` after the six values (`224` bytes, two blocks), `c₂₃` and `r`
  (`32` bytes each): `7` blocks; its claims' points have at most `m + 4` coordinates (`claimsAt5_len`: `W`'s
  `m + 2`, the wiring's `m`, `T`'s `m + 4`);
* **the stages** (`stagedV`): the setup's and the prover's index commitments (`24` variables), `W`'s (`26`), the
  label; `s₁`; `T`'s commitment (`28`); `s₂`; the prover's reduction and three openings, the verifier's reduction and
  three openings.

The total is below `2^48` blocks, nearly all of it the three WHIR provers'. Nothing of the deployed circuit is
evaluated: its size is read off its record (`membership_logRows`).
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Rpm (hashBlocks)
open LeanVM.Prover (Tree)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript
open E2ECompleteness.Pcs E2ECompleteness.Pcs.Cost

set_option autoImplicit false

-- The membership circuit is a closed term of `2^22` rows: never evaluate it.
attribute [local irreducible] PcsQuotient.membershipBuilder

namespace PcsQuotient5

/-! ## The deployed sizes -/

theorem hc5_logRows : hc5.logRows = 22 := membership_logRows

theorem hc5_cellVars : hc5.cellVars = 24 := by
  rw [HalfCircuit.cellVars, hc5_logRows]

/-! ## The reduction -/

/-- The label: `134` bytes. -/
theorem length_label5 (index : Commitment) (stmt : Statement) : (label5 index stmt).length = 134 := by
  simp only [label5, List.length_append, E2ECompleteness.length_digestBytes, length_elementBytes, Vector.length_toList]
  have h14 : protocolName5.length = 14 := by unfold protocolName5; decide +kernel
  omega

/-- **v5z's claims' points**: `W`'s `m + 2` coordinates, the wiring's `m`, `T`'s `m + 4`. -/
theorem claimsAt5_len {logRows : ℕ} {stmt : Statement} {α s c0 c23 r : E} {vals : Fin 4 → E} {nU nV : E}
    {cl : Claims} (h : claimsAt5 logRows stmt α s c0 c23 r vals nU nV = some cl) :
    ClaimsLen (cellVars logRows + 4) cl := by
  unfold claimsAt5 at h
  simp only at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [ClaimsLen, MaskHA.embedPoint, MaskKer.point, coords5, List.length_append, List.length_cons,
      List.length_nil, List.length_take, List.length_drop, List.length_map, List.length_range, cellVars]
    omega

theorem redOK_map5 {logRows : ℕ} {stmt : Statement} {α s c0 c23 r : E} {vals : Fin 4 → E} {nU nV : E}
    (cs : Commitments) :
    RedOK logRows ((claimsAt5 logRows stmt α s c0 c23 r vals nU nV).map
      fun claims ↦ (⟨cs, claims⟩ : Reduced)) := by
  intro red hr
  rcases hc : claimsAt5 logRows stmt α s c0 c23 r vals nU nV with _ | cl
  · rw [hc] at hr
    cases hr
  · rw [hc] at hr
    cases hr
    exact claimsAt5_len hc

/-- **v5z's reduction's transcript**, then a continuation charged only at what the reduction may return: the label
(`134` bytes), `α` and `s` after three scalars (`128` bytes), `c₀` after six values (`224` bytes, two blocks), `c₂₃`
and `r`. -/
theorem qc_reduceWith5H_bind {β : Type} (logRows : ℕ) (index : Commitment) (stmt : Statement)
    (p : V5zCore.ReductionProof5) (f : Option Reduced → OracleComp KeccakCalls β) (b : ℕ)
    (hf : ∀ o, RedOK logRows o → QC (f o) b) :
    QC (reduceWith5H callKeccak256 logRows index stmt p >>= f) (7 + b) := by
  by_cases hs : Supported logRows
  · simp only [reduceWith5H, hs, not_true_eq_false, ↓reduceIte, startWithH, squeezeWithH, bind_assoc,
      pure_bind]
    refine (qc_H_le (k := 1) ?_).bind_le (b := 6 + b) (fun s₀ ↦ ?_) (by omega)
    · rw [length_label5]; omega
    split
    next w c₁ hc₁ =>
      have e₁ := (readCommitment_pending hc₁).2
      simp only [bind_assoc]
      refine (qc_H_le (k := 1) ?_).bind_le (b := 5 + b) (fun s₁ ↦ ?_) (by omega)
      · rw [length_squeezeIn, e₁]; simp
      split
      next t c₂ hc₂ =>
        have e₂ := (readCommitment_pending hc₂).2
        simp only [bind_assoc]
        refine (qc_H_le (k := 1) ?_).bind_le (b := 4 + b) (fun s₂ ↦ ?_) (by omega)
        · rw [length_squeezeIn, e₂]; simp
        refine (qc_H_le (k := 2) ?_).bind_le (b := 2 + b) (fun s₃ ↦ ?_) (by omega)
        · rw [length_squeezeIn]
          simp only [Chain.absorb, foldl_absorb, List.length_append, List.nil_append, List.length_ofFn,
            List.length_cons, List.length_nil]
          omega
        refine (qc_H_le (k := 1) ?_).bind_le (b := 1 + b) (fun s₄ ↦ ?_) (by omega)
        · simp [E2ECompleteness.length_digestBytes]
        refine (qc_H_le (k := 1) ?_).bind_le (b := b) (fun s₅ ↦ ?_) (by omega)
        · simp [E2ECompleteness.length_digestBytes]
        rw [pure_bind]
        exact hf _ (redOK_map5 _)
      next => rw [pure_bind]; exact (hf none (redOK_none _)).mono (by omega)
    next => rw [pure_bind]; exact (hf none (redOK_none _)).mono (by omega)
  · simp only [reduceWith5H, hs, not_false_eq_true, ↓reduceIte, pure_bind]
    exact (hf none (redOK_none _)).mono (by omega)

/-- **v5z's verifier**: the reduction, then the three openings. -/
theorem cost_verifyWith5H (logRows : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) :
    QC (verifyWith5H callKeccak256 callKeccakF1600 logRows index stmt proof) (7 + 3 * vOpen) := by
  unfold verifyWith5H
  refine qc_reduceWith5H_bind _ _ _ _ _ _ fun o _ ↦ ?_
  split
  · exact qc_pure _ _
  · exact (cost_checkAllWithH _).mono (by simp [Reduced.checks])

/-! ## The stages -/

/-- A computation of `stagedV`'s shape: its stages and the chain's two hashes (`128` bytes each). -/
theorem cost_stagedV {α β : Type} (chal : Digest → E)
    (A : OracleComp KeccakCalls (α × Digest × CommitmentScalars))
    (B : α → Digest → OracleComp KeccakCalls (Option (β × CommitmentScalars)))
    (C : α → β → Digest → Digest → OracleComp KeccakCalls Bool) (a b c : ℕ) (hA : QC A a)
    (hB : ∀ x s₁, QC (B x s₁) b) (hC : ∀ x y s₁ s₂, QC (C x y s₁ s₂) c) :
    QC (stagedV chal A B C) (a + (1 + (b + (1 + (c + 0))))) := by
  unfold stagedV
  refine hA.bind fun x ↦ (qc_H_le (k := 1) (by rw [length_in3]; omega)).bind fun s₁ ↦
    (hB _ _).bind fun o ↦ ?_
  rcases o with _ | y
  · exact qc_pure _ _
  · exact (qc_H_le (k := 1) (by rw [length_in3]; omega)).bind fun _ ↦ (hC _ _ _ _).bind fun _ ↦ qc_pure _ 0

section Stages

variable (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5)

/-- **Stage A**: the setup, the prover's index and `W`'s commitments, the label's hash. -/
theorem cost_stageA5 :
    QC (stageA5 stmt w coins)
      (comCost hc5.cellVars + (comCost hc5.cellVars + (comCost (hc5.cellVars + 2) + (1 + 0)))) := by
  unfold stageA5 setupWith5H
  exact ((qc_commitmentWithH _ _).map _).bind fun _ ↦ (qc_commitmentWithH _ _).bind fun _ ↦
    (qc_commitmentWithH _ _).bind fun _ ↦
      (qc_H_le (k := 1) (by rw [length_label5]; omega)).bind fun _ ↦ qc_pure _ 0

set_option linter.auxLemma false in
/-- Stage B's body (`stageB5_eq`), for any data: `T`'s commitment, or nothing. -/
theorem cost_stageB5Body (coins : V5zCore.Coins5) (o : Option MaskKer.TData) :
    QC (stageB5.match_1 (fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars)))
        o (fun _ ↦ pure none) fun dt ↦ (do
        let __x ← commitmentWithH callKeccak256 (hc5.cellVars + 4) (honestT coins dt)
        completenessExperiment5.match_3 (fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars))) __x
          fun tTree tCom ↦ pure (some ((dt, tTree, tCom), CommitmentScalars.of tCom))))
      (comCost (hc5.cellVars + 4) + 0) := by
  rcases o with _ | dt
  · exact qc_pure _ _
  · exact (qc_commitmentWithH _ _).bind fun _ ↦ qc_pure _ 0

/-- **Stage B**: `T`'s commitment, or nothing. -/
theorem cost_stageB5 (a : AuxA5) (s₁ : Digest) :
    QC (stageB5 stmt w coins a s₁) (comCost (hc5.cellVars + 4) + 0) := by
  rw [stageB5_eq]
  exact cost_stageB5Body coins _

/-- **The prover's tail**: its reduction and the three openings, their points of at most `28` coordinates. -/
theorem cost_proverTail5 (a : AuxA5) (b : AuxB5) (s₂ : Digest) :
    QC (proverTail5 stmt w coins a b s₂) (7 + 3 * pOpen nonceFuel) := by
  unfold proverTail5
  refine qc_reduceWith5H_bind _ _ _ _ _ _ fun o ho ↦ ?_
  rcases o with _ | r
  · exact qc_pure _ _
  obtain ⟨h1, h2, h3⟩ := ho r rfl
  have hv : cellVars hc5.logRows + 4 ≤ 28 := by rw [hc5_logRows]; decide
  dsimp only
  refine (cost_proveClaimWithH28 _ _ _ _ _ (h1.trans hv)).bind_le (b := 2 * pOpen nonceFuel)
    (fun o₁ ↦ ?_) (by omega)
  split
  · refine (cost_proveClaimWithH28 _ _ _ _ _ (h2.trans hv)).bind_le (b := pOpen nonceFuel)
      (fun o₂ ↦ ?_) (by omega)
    split
    · refine (cost_proveClaimWithH28 _ _ _ _ _ (h3.trans hv)).bind_le (b := 0) (fun o₃ ↦ ?_) (by omega)
      split <;> exact qc_pure _ _
    · exact qc_pure _ _
  · exact qc_pure _ _

/-- **Stage C**: the prover's tail, then the verifier. -/
theorem cost_stageC5 (a : AuxA5) (b : AuxB5) (s₁ s₂ : Digest) :
    QC (stageC5 stmt w coins a b s₁ s₂) (7 + 3 * pOpen nonceFuel + (7 + 3 * vOpen)) := by
  unfold stageC5
  refine (cost_proverTail5 stmt w coins a b s₂).bind fun o ↦ ?_
  split
  · exact qc_pure _ _
  · exact cost_verifyWith5H _ _ _ _

/-- **The deployed v5z staged run makes at most `2^48` block calls**: the setup's and the prover's commitments
(`24`, `26` and `28` variables), the chain, the reductions, the three openings proved and verified. -/
theorem hcost_deployed5 : Common.QueryCostAtMost (stagedRun5 stmt w coins) hashBlocks (2 ^ 48) := by
  unfold stagedRun5
  refine (cost_stagedV _ _ _ _ _ _ _ (cost_stageA5 stmt w coins) (fun a s₁ ↦ cost_stageB5 stmt w coins a s₁)
    (fun a b s₁ s₂ ↦ cost_stageC5 stmt w coins a b s₁ s₂)).mono ?_
  rw [hc5_cellVars]
  norm_num [comCost, pOpen, vOpen, blockFactor, whirQ, whirBound, costHeight, nonceFuel]

end Stages

end PcsQuotient5

/-- info: 'PcsQuotient5.hcost_deployed5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.hcost_deployed5
