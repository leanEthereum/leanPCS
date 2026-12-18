-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsDuplex.lean` (today's protocol) to v5z (`Defs.lean`'s staged run); leanerVM
-- `mumbai` 6175f1a0, MIT OR Apache-2.0: the duplex discipline (`LeanVM.Rpm.DuplexVm`, `DuplexP`, `HOnly`).
import Completeness5.Defs
import E2ECompleteness.PcsDuplex

/-!
# The duplex discipline of v5z's staged run

Every Keccak-f[1600] call of the honest v5z run either continues a duplex or starts one at a zero capacity (an
opening's seed): mumbai's `DuplexVm`. The setup, the commitments, the label's hash and the reduction
(`reduceWith5H`: five squeezes) only hash (`HOnly`); each opening, the prover's (`proveClaimWithH`) and the
verifier's, starts its own duplex (today's `disc_proveClaimWithH`, `disc_checkAllWithH`).
**`duplexVm_stagedRun5`**.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover (Tree)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript
open E2ECompleteness.Pcs

set_option autoImplicit false

-- The membership circuit is a closed term of `2^22` rows: never evaluate it.
attribute [local irreducible] PcsQuotient.membershipBuilder

namespace PcsQuotient5

/-- **v5z's reduction only hashes.** -/
theorem hOnly_reduceWith5H (logRows : ℕ) (index : Commitment) (stmt : Statement)
    (p : V5zCore.ReductionProof5) : HOnly (reduceWith5H callKeccak256 logRows index stmt p) := by
  unfold reduceWith5H
  split
  · exact hOnly_pure _
  · refine (hOnly_startWithH _).bind fun c ↦ ?_
    split
    · refine (hOnly_squeezeWithH _).bind fun ⟨α, c₁⟩ ↦ ?_
      dsimp only
      split
      · refine (hOnly_squeezeWithH _).bind fun ⟨s, c₂⟩ ↦ ?_
        refine (hOnly_squeezeWithH _).bind fun ⟨c0, c₃⟩ ↦ ?_
        refine (hOnly_squeezeWithH _).bind fun ⟨c23, c₄⟩ ↦ ?_
        exact (hOnly_squeezeWithH _).bind fun ⟨r, _⟩ ↦ hOnly_pure _
      · exact hOnly_pure _
    · exact hOnly_pure _

/-- **v5z's verifier is disciplined.** -/
theorem disc_verifyWith5H (logRows : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) :
    Disc (verifyWith5H callKeccak256 callKeccakF1600 logRows index stmt proof) := by
  unfold verifyWith5H
  refine (disc_of_hOnly (hOnly_reduceWith5H _ _ _ _)).bind fun o ↦ ?_
  split
  · exact disc_pure _
  · exact disc_checkAllWithH _

/-- A computation of `stagedV`'s shape is disciplined when its stages are. -/
theorem disc_stagedV {α β : Type} (chal : Digest → E)
    (A : OracleComp KeccakCalls (α × Digest × CommitmentScalars))
    (B : α → Digest → OracleComp KeccakCalls (Option (β × CommitmentScalars)))
    (C : α → β → Digest → Digest → OracleComp KeccakCalls Bool)
    (hA : Disc A) (hB : ∀ a s₁, Disc (B a s₁)) (hC : ∀ a b s₁ s₂, Disc (C a b s₁ s₂)) :
    Disc (stagedV chal A B C) := by
  unfold stagedV
  refine hA.bind fun x ↦ (disc_of_hOnly (hOnly_queryH _)).bind fun s₁ ↦ (hB _ _).bind fun o ↦ ?_
  split
  · exact disc_pure _
  · exact (disc_of_hOnly (hOnly_queryH _)).bind fun _ ↦ (hC _ _ _ _).bind fun _ ↦ disc_pure _

/-! ## Stage B by its body

`stageB5` matches on `T`'s data, a closed computation over the deployed circuit. The kernel ignores
`irreducible` and unfolds a matcher (an abbreviation) before a regular definition, so relating `stageB5` to its
body as elaborated anew (`unfold`, `rw [stageB5]`, its equation lemmas) makes it evaluate `honestTData`. Its body
is written here with `stageB5`'s own matchers, so that the kernel unfolds `stageB5` and finds the same term
(`stageB5_eq`); the stage's properties are proved of the body for any data (`hOnly_stageB5Body`). -/

set_option linter.auxLemma false in
/-- **`stageB5` is its body**, written with its own matchers. -/
theorem stageB5_eq (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) :
    stageB5 stmt w coins = fun (_a : AuxA5) (s₁ : Digest) ↦
      stageB5.match_1 (fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars)))
        (honestTData stmt w coins (challengeOf s₁)) (fun _ ↦ pure none) fun dt ↦ (do
        let __x ← commitmentWithH callKeccak256 (hc5.cellVars + 4) (honestT coins dt)
        completenessExperiment5.match_3 (fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars))) __x
          fun tTree tCom ↦ pure (some ((dt, tTree, tCom), CommitmentScalars.of tCom))) := rfl

set_option linter.auxLemma false in
/-- Stage B's body only hashes, for any data. -/
theorem hOnly_stageB5Body (coins : V5zCore.Coins5) (o : Option MaskKer.TData) :
    HOnly (stageB5.match_1 (fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars)))
        o (fun _ ↦ pure none) fun dt ↦ (do
        let __x ← commitmentWithH callKeccak256 (hc5.cellVars + 4) (honestT coins dt)
        completenessExperiment5.match_3 (fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars))) __x
          fun tTree tCom ↦ pure (some ((dt, tTree, tCom), CommitmentScalars.of tCom)))) := by
  rcases o with _ | dt
  · exact hOnly_pure _
  · exact (hOnly_commitmentWithH _ _).bind fun _ ↦ hOnly_pure _

section Stages

variable (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5)

theorem hOnly_stageA5 : HOnly (stageA5 stmt w coins) := by
  unfold stageA5 setupWith5H
  refine (hOnly_map _ (hOnly_commitmentWithH _ _)).bind fun _ ↦
    (hOnly_commitmentWithH _ _).bind fun x ↦ ?_
  rcases x with ⟨_, _⟩
  refine (hOnly_commitmentWithH _ _).bind fun y ↦ ?_
  rcases y with ⟨_, _⟩
  exact (hOnly_queryH _).bind fun _ ↦ hOnly_pure _

theorem hOnly_stageB5 (a : AuxA5) (s₁ : Digest) : HOnly (stageB5 stmt w coins a s₁) := by
  rw [stageB5_eq]
  exact hOnly_stageB5Body coins _

theorem disc_proverTail5 (a : AuxA5) (b : AuxB5) (s₂ : Digest) : Disc (proverTail5 stmt w coins a b s₂) := by
  unfold proverTail5
  refine (disc_of_hOnly (hOnly_reduceWith5H _ _ _ _)).bind fun o ↦ ?_
  split
  · refine (disc_proveClaimWithH _ _ _ _ _).bind fun o₁ ↦ ?_
    split
    · refine (disc_proveClaimWithH _ _ _ _ _).bind fun o₂ ↦ ?_
      split
      · refine (disc_proveClaimWithH _ _ _ _ _).bind fun o₃ ↦ ?_
        split <;> exact disc_pure _
      · exact disc_pure _
    · exact disc_pure _
  · exact disc_pure _

theorem disc_stageC5 (a : AuxA5) (b : AuxB5) (s₁ s₂ : Digest) : Disc (stageC5 stmt w coins a b s₁ s₂) := by
  unfold stageC5
  refine (disc_proverTail5 _ _ _ _ _ _).bind fun o ↦ ?_
  split
  · exact disc_pure _
  · exact disc_verifyWith5H _ _ _ _

/-- **v5z's staged run follows the duplex discipline.** -/
theorem duplexVm_stagedRun5 : DuplexVm (stagedRun5 stmt w coins) [] :=
  (duplexVm_iff_duplexP _ _).mpr
    (disc_stagedV _ _ _ _ (disc_of_hOnly (hOnly_stageA5 stmt w coins))
      (fun a s₁ ↦ disc_of_hOnly (hOnly_stageB5 stmt w coins a s₁))
      (fun a b s₁ s₂ ↦ disc_stageC5 stmt w coins a b s₁ s₂) [])

end Stages

end PcsQuotient5

/-- info: 'PcsQuotient5.duplexVm_stagedRun5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.duplexVm_stagedRun5
