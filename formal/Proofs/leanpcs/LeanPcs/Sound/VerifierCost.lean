module

public import LeanPcs.Sound.Verifier
public import LeanPcs.Sound.Calls

/-!
# The permutation calls of leanPCS's verifier

`pcsV_cost`: the verifier over the calls makes at most `verifierCallBound = 2^15 - 2` permutation
calls on every proof at every shape, a hash costing the blocks of its padded message
(`pcsBlocks`).
-/

@[expose] public section

namespace LeanPcs

open Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile Spec.Verifier.Compile LeanPcs.Protocol.Compile.Rom Spec.Verifier LeanPcs.Protocol.Rpm
open OracleComp OracleSpec
open LeanPcs.Common (lazyRandomPermutationOracles)

/-- **leanPCS's verifier makes at most `verifierCallBound` permutation calls**, a hash costing the
blocks of its padded message. -/
theorem pcsV_cost (z : ExtractionInput) :
    Common.QueryCostAtMost (pcsV z) pcsBlocks verifierCallBound := by
  have hc : Sound.Calls.HashCost pcsBlocks callShake callPermutation :=
    ⟨fun data ↦ (Common.isWeightBound_query pcsBlocks (.inl (data ++ [shakeTag]))).mono
        (by rw [pcsBlocks_shake]; rfl),
      fun x ↦ Common.isWeightBound_query pcsBlocks (.inr x)⟩
  have hK : ∀ data : Bytes, Common.QueryCostAtMost (callKeccak data) pcsBlocks
      (Sound.Calls.blocks data.length) := fun data ↦
    Common.isWeightBound_map _ ((Common.isWeightBound_query pcsBlocks
      (.inl (data ++ [keccakTag]))).mono (by rw [pcsBlocks_keccak]; rfl))
  unfold pcsV verifyWithHash
  exact Sound.Calls.cost_bind (a := verifierCallBound) (b := 0)
    (Sound.Calls.verifyFoldsWithHash_cost hc hK z.shape z.commitment z.claim z.proof)
    (fun _ ↦ Sound.Calls.cost_pure _ _) le_rfl


end LeanPcs

end
