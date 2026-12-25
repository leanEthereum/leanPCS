module

public import Pi2.Contract.D8t
public import Pi2.Contract.S32

/-!
# π2's contracts are its verifiers

For both folds (D8t's fold values, S32's block fold), the deployed PIOP contract (`Spec.Evm.run` of its recorded graph)
returns, on every calldata, exactly what π2's verifier returns (`Security.Contracts.Pi2ContractIsVerifier`):
`pi2ContractIsVerifier`. The proof replays the verifier against the graph (`Pi2.Contract.Replay`, evaluated in the
kernel: `d8t_check`, `s32_check`), and shows the replay simulates the verifier on every calldata
(`Pi2.Contract.Ctx.Sim.reduce`, `contract_eq_verifyFrame`).

Its one hypothesis, `Pi2Deployed`, is about data only, evaluated by `lake exe pi2-contract-check`: the instance's
verifier view (`VerifierSpec.of` of the deployed circuit) is the written-out one, and the graph's seed prefix is the
transcript's name and the instance's IV (Keccak-256 of the circuit's encoding). The kernel could check both, in
principle; in practice `VerifierSpec.of` runs out of memory and the IV takes minutes to hours of `GF(2^64)` and
Keccak-f[1600] evaluation.

`pi2ModelIsDeployed`: the games' verifier (`Spec.Recursion.instanceAt` at the deployment, over Keccak-f[1600]) is the
deployed one, and the deployed setup commitment the games' honest one, given that the instance the games build is
the deployed one (`Spec.Recursion.instanceAgrees`, evaluated by `pi2-circuit-diff deployed`) and that its setup
commitment is the honest one of its circuit (`Security.Contracts.Pi2SetupHolds`, evaluated by `pi2-setup-check`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Pi2

/-- The written-out verifier view of a fold's deployed instance. -/
def specOf : Fold → VerifierSpec
  | .values => Data.d8tSpec
  | .block => Data.s32Spec

/-- **The deployment's evaluated facts**, both folds (`lake exe pi2-contract-check`). -/
def Pi2Deployed : Prop := ∀ fold, Deployed fold (specOf fold)

/-- **π2's contract of either fold is its verifier**, on every calldata. -/
theorem pi2ContractIsVerifier (h : Pi2Deployed) (fold : Fold) : Security.Contracts.Pi2ContractIsVerifier fold :=
  match fold with
  | .values => d8t_contract (h .values)
  | .block => s32_contract (h .block)

/-- **The games' verifier is the deployed one, and the deployed setup commitment the games' honest one**, given that
the instance the games build is the deployed one and that its setup commitment is the honest one of its circuit
(`Security.Contracts.Pi2SetupHolds`, evaluated by `lake exe pi2-setup-check`). -/
theorem pi2ModelIsDeployed (fold : Fold)
    (h : Spec.Recursion.instanceAt fold (Spec.Recursion.reference fold).pi1Shape Spec.Pi1.Data.programIv
      Spec.Pi1.Data.setupReference (Spec.Recursion.reference fold).inst.setup = referenceInstance fold)
    (hs : Security.Contracts.Pi2SetupHolds (Spec.Recursion.reference fold)) :
    Security.Contracts.Pi2ModelIsDeployed fold := by
  refine ⟨?_, fun input ↦ by rw [h]; rfl⟩
  have key : ∀ c : Circuit, c = (Spec.Recursion.reference fold).inst.circuit →
      Security.Contracts.keccakCommitment c.setupShape (setupWords c) =
        some (Spec.Recursion.reference fold).inst.setup := by
    rintro c rfl
    exact hs
  exact key _ (congrArg Instance.circuit h)

/-- info: 'Pi2.Contract.pi2ContractIsVerifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pi2ContractIsVerifier

/-- info: 'Pi2.Contract.pi2ModelIsDeployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pi2ModelIsDeployed

/-- info: 'Pi2.Contract.d8t_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d8t_contract

/-- info: 'Pi2.Contract.s32_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s32_contract

/-- info: 'Pi2.Contract.contract_eq_verifyFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contract_eq_verifyFrame

end Pi2.Contract

end
