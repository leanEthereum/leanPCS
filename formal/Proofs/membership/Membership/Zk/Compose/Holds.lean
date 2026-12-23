-- New here: membership v5d's zero knowledge, the steps put together.
module

public import Membership.Zk.Compose.Real.All
public import Membership.Zk.Compose.Multi.All

/-!
# Membership v5d's zero knowledge: the end

* **`zeroKnowledge_both_of`**: one proof and with a pre-proof phase (`Security.Membership.ZeroKnowledge`,
  `ZeroKnowledgePre`) for `simulator`, from the deployed prover's step (`DeployedClose`), the masked prover's calls
  (`MaskedCost`) and the last step (`EndClose`); everything else of the chain is proved.
* **`zeroKnowledgeMulti_of_end`**: several proofs (`Security.Membership.ZeroKnowledgeMulti`) from the last step, the
  transfer for the whole game with `hybW1`'s prover (`MultiTransfer maskedE`) and a proof's calls (`ProofCost`),
  when their errors fit `zkMultiBound`.
-/

@[expose] public section

namespace Membership.Zk.Compose

/-- **Membership's zero knowledge, one proof and with a pre-proof phase**, from the deployed prover's step, the
masked prover's calls and the last step. -/
theorem zeroKnowledge_both_of (hd : DeployedClose) (hc : MaskedCost) (hend : EndClose) :
    Security.Membership.ZeroKnowledge simulator ∧ Security.Membership.ZeroKnowledgePre simulator :=
  zeroKnowledge_both_of_steps (realClosePre_of hd hc) hend

/-- **Membership's zero knowledge for several proofs**, from the last step (one step a request, `stepClose_of_end`),
the transfer for the whole game with `hybW1`'s prover and a proof's calls, when the errors fit `zkMultiBound`. -/
theorem zeroKnowledgeMulti_of_end {C : Nat} {eT : Nat → Nat → Rat} (hend : EndClose)
    (heT : ∀ k Q, 0 ≤ eT k Q) (htr : Multi.MultiTransfer Multi.maskedE eT) (hC : Multi.ProofCost Multi.maskedE C)
    (harith : ∀ k Q, eT k Q + k * (2 * Multi.chainError (Q + k * C)) ≤ Security.Membership.zkMultiBound k Q) :
    Security.Membership.ZeroKnowledgeMulti simulator :=
  Multi.zeroKnowledgeMulti_of Multi.maskedE (fun N ↦ by have := Multi.chainError_nonneg N; positivity) heT
    (Multi.stepClose_of_end hend) htr hC harith

/-- info: 'Membership.Zk.Compose.zeroKnowledge_both_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroKnowledge_both_of

/--
info: 'Membership.Zk.Compose.zeroKnowledgeMulti_of_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zeroKnowledgeMulti_of_end

end Membership.Zk.Compose

end
