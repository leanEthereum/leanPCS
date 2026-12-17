-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/EndToEnd/Soundness/PcsVHDuplex.lean` of this repository (`hOnly_reduceWithH`,
-- `hOnly_setupWithH`, `disc_verifyWithH`) to v5z; the openings' discipline (`disc_checkAllWithH`) is today's.
import Soundness5.VH
import Soundness.PcsVHDuplex

/-!
# The duplex discipline of v5z's verifier

The reduction and the setup only hash (`hOnly_reduceWithH5`, `hOnly_setupWithH5`); each opening starts its own
duplex (`PcsKS.VH.disc_checkAllWithH`), so the verifier is disciplined from any earlier answers
(**`disc_verifyWithH5`**).
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 PcsKS.VH

set_option autoImplicit false

namespace PcsKS5.VH

theorem hOnly_reduceWithH5 (logRows : ℕ) (index : Commitment) (stmt : Statement)
    (p : V5zCore.ReductionProof5) : HOnly (reduceWithH5 callKeccak256 logRows index stmt p) := by
  unfold reduceWithH5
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

theorem hOnly_setupWithH5 : HOnly (setupWithH5 callKeccak256) :=
  hOnly_commitmentWithH _ _

/-- **v5z's verifier is disciplined.** -/
theorem disc_verifyWithH5 (logRows : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) :
    Disc (verifyWithH5 callKeccak256 callKeccakF1600 logRows index stmt proof) := by
  unfold verifyWithH5
  refine (disc_of_hOnly (hOnly_reduceWithH5 _ _ _ _)).bind fun o ↦ ?_
  split
  · exact disc_pure _
  · exact disc_checkAllWithH _

end PcsKS5.VH
