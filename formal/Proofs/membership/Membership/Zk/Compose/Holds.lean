-- New here: membership v5d's zero knowledge, the steps put together.
module

public import Membership.Zk.Compose.Real.All
public import Membership.Zk.Compose.Multi.All
public import Membership.Zk.Compose.EndClose.All

/-!
# Membership v5d's zero knowledge: the end

* **`zeroKnowledge_both_of`**: one proof and with a pre-proof phase (`Security.Membership.ZeroKnowledge`,
  `ZeroKnowledgePre`) for `simulator`, from the deployed prover's step (`DeployedClose`), the masked prover's calls
  (`MaskedCost`) and the last step (`EndClose`); everything else of the chain is proved.
* **`zeroKnowledgeMulti_of_end`**: several proofs (`Security.Membership.ZeroKnowledgeMulti`) from the last step, the
  transfer for the whole game with `hybW1`'s prover (`MultiTransfer maskedE`) and a proof's calls (`ProofCost`),
  when their errors fit `zkMultiBound`.
* **`zeroKnowledge_both_of_open`**, **`zeroKnowledgeMulti_of_open`**: from what is left of the first step
  (`UnifCoupling`, `DeployedBad`, `Real/`) and of the last (`AlphaFresh`, `VerifierAccepts`, `EndClose/`), the
  evaluated `wiringCheck`, and for several proofs the provers' calls (`multi_arith`: the errors fit from one request on
  with `2^33` calls a proof).
* **`zeroKnowledgeMulti_of`**: the same with the transfer proved (`multiTransfer_of`, `abortBound_of_end`): from
  `DeployedClose`, `EndClose` and the provers' calls (an environment's `C`, the model's `Cd`, the transfer's oracles'
  `Cz` a proof), when the errors fit `zkMultiBound`.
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

/-- **Membership's zero knowledge for several proofs** from the deployed prover's step, the last step and the provers'
calls, when the errors fit `zkMultiBound`. -/
theorem zeroKnowledgeMulti_of {C Cd Cz : Nat} (hd : DeployedClose) (hend : EndClose)
    (hC : Multi.ProofCost Multi.maskedE C) (hCd : Multi.ProofCostR Cd)
    (hz : ∀ st w, Multi.InScope st w → Common.QueryCostAtMost (maskedZ st w) LeanPcs.Zk.Masked.zCost Cz)
    (harith : ∀ k Q : Nat,
      (k * (gapError (Q + k * Cd) + (Multi.chainError (Q + k * C) +
          ((Q + k * Cz + Cz : Nat) : Rat) ^ 2 / 2 ^ 508)) + ((Q + k * Cz : Nat) : Rat) ^ 2 / 2 ^ 508) +
        k * (2 * Multi.chainError (Q + k * C)) ≤ Security.Membership.zkMultiBound k Q) :
    Security.Membership.ZeroKnowledgeMulti simulator :=
  zeroKnowledgeMulti_of_end hend (fun k Q ↦ by
      have := gapError_nonneg (Q + k * Cd)
      have := Multi.chainError_nonneg (Q + k * C)
      positivity)
    (Multi.multiTransfer_of hd hCd hz (Multi.abortBound_of_end hend hC hz)) hC harith

/-- **The deployed prover's step**, from the uniform tables' coupling and the deployed prover's bad runs
(`Real/`). -/
theorem deployedClose_of_unif (hu : UnifCoupling) (hb : DeployedBad) : DeployedClose :=
  deployedClose_of (deployedCoupled_of (deployedCoupling_of (proverCoupling_of_unif hu))) hb

/-- **Membership's zero knowledge, one proof and with a pre-proof phase**, from what is left of the first step
(`UnifCoupling`, `DeployedBad`) and of the last (`AlphaFresh`, `VerifierAccepts`), and the evaluated `wiringCheck`. -/
theorem zeroKnowledge_both_of_open (hu : UnifCoupling) (hb : DeployedBad)
    (hW : Membership.Completeness.wiringCheck = true) (hα : AlphaFresh) (hv : VerifierAccepts) :
    Security.Membership.ZeroKnowledge simulator ∧ Security.Membership.ZeroKnowledgePre simulator :=
  zeroKnowledge_both_of_steps (realClosePre_of_unif hu hb) (endClose_of_accepts hW (honestAccepts_of hα hv))

/-- **Membership's zero knowledge for several proofs**, from what is left of the first and last steps (as above), the
evaluated `wiringCheck` and the provers' calls (`C` an environment's, `Cd` the model's), when the errors fit
`zkMultiBound` (`hybW1`'s prover makes at most `2^90` calls of the transfer's oracles, `maskedCost_holds`). -/
theorem zeroKnowledgeMulti_of_open {C Cd : Nat} (hu : UnifCoupling) (hb : DeployedBad)
    (hW : Membership.Completeness.wiringCheck = true) (hα : AlphaFresh) (hv : VerifierAccepts)
    (hC : Multi.ProofCost Multi.maskedE C) (hCd : Multi.ProofCostR Cd)
    (harith : ∀ k Q : Nat,
      (k * (gapError (Q + k * Cd) + (Multi.chainError (Q + k * C) +
          ((Q + k * 2 ^ 90 + 2 ^ 90 : Nat) : Rat) ^ 2 / 2 ^ 508)) + ((Q + k * 2 ^ 90 : Nat) : Rat) ^ 2 / 2 ^ 508) +
        k * (2 * Multi.chainError (Q + k * C)) ≤ Security.Membership.zkMultiBound k Q) :
    Security.Membership.ZeroKnowledgeMulti simulator :=
  zeroKnowledgeMulti_of (deployedClose_of_unif hu hb) (endClose_of_accepts hW (honestAccepts_of hα hv)) hC hCd
    (fun st w h ↦ maskedCost_holds st w (claimBounded _ _ h.1 h.2)) harith

/-- info: 'Membership.Zk.Compose.zeroKnowledgeMulti_of_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zeroKnowledgeMulti_of_open

/-- info: 'Membership.Zk.Compose.zeroKnowledge_both_of_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zeroKnowledge_both_of_open

/-- info: 'Membership.Zk.Compose.zeroKnowledgeMulti_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroKnowledgeMulti_of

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
