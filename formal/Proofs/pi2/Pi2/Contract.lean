module

public import Pi2.Contract.Xmss

/-!
# π2's contracts are its verifiers

At the deployment (`Xmss`) and for both folds (D8t's fold values, S32's block fold), the released contract
(`Spec.Evm.run` of its recorded graph) returns, on every calldata, exactly what π2's verifier returns (`IsVerifier`, the
deployment's `isVerifier`). The proof replays the verifier against the graph (`Pi2.Contract.Replay`, evaluated in the
kernel: the deployment's `d8t_check`, `s32_check`), and shows that the replay simulates the verifier on every calldata
(`contract_eq_verifyFrame`). Its hypotheses are data that `lake exe pi2-release-check` (`formal/tools`) evaluates: the
instance's verifier view and seed (`Deployed`), no inner claim, and the setup root of the release.
`contract_is_verifier` is the statement at the deployment.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Spec.Inner

/-- **The released contract of a fold is its verifier**, given the deployment's evaluated facts. -/
theorem contract_is_verifier (fold : Fold) {inst : Instance}
    (hD : Deployed inst (Release.contract fold) (View.view fold)) (hcalls : inst.innerCalls = [])
    (hroot : inst.setup = Release.sigma fold) (d : Bytes) :
    Evm.run (Release.contract fold) d = inst.verifyFrame d :=
  Xmss.isVerifier fold hD hcalls hroot d

end Pi2.Contract

end
