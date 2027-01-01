module

public import EipFormal.Closed
public import Pi2.Contract.Xmss
public import LeanPCS.Spec.Inner.View
public import VerifierCircuit.Proof.ComposeUGuards

/-!
# The end theorems at the deployment of the benchmark program

One deployment of M at the capacity `Verifier.Whir.maxLogStack` (`pipeline::CAPACITY`) replays each stock proof of the
program that the stock verifier accepts, at each size and rate.
-/

open LeanPCS

@[expose] public section

namespace EipFormal

/-- The deployment of the benchmark program at the capacity `Verifier.Whir.maxLogStack`. -/
def xmss : Class where
  data := Spec.Inner.Data.xmss
  release := Spec.Inner.Release.xmss
  view := Spec.Inner.View.xmss
  capacity := Spec.Verifier.Whir.maxLogStack
  mem := by simp [Spec.Inner.Data.classes]
  contracts := Pi2.Contract.Xmss.isVerifier

-- M's error bounds have powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- The deployment admits each program of `2^18` instructions, the size of the benchmark program, and no program at a
capacity above its own. M's soundness and completeness errors are below one at `2^128` calls. -/
theorem Xmss.guard :
    (∀ p : Spec.LeanIsa.LeanIsaProgram, p.logSize = 18 → VerifierCircuit.Statement.Admitted p xmss.capacity) ∧
      (∀ p, ¬ VerifierCircuit.Statement.Admitted p (xmss.capacity + 1)) ∧
      Security.Middle.ksBound (2 ^ 128) < 1 ∧ Security.Middle.completenessBound (2 ^ 128) < 1 := by
  refine ⟨VerifierCircuit.Proof.ComposeU.admitted_deployed, VerifierCircuit.Proof.ComposeU.not_admitted_above, ?_, ?_⟩
  · norm_num [Security.Middle.ksBound]
  · norm_num [Security.Middle.completenessBound, Security.LeanPcs.completenessBound]

/-- **Every end theorem of `formal/` at the deployment of the benchmark program.** -/
theorem Xmss.theorems_hold : Closed xmss := closed xmss

end EipFormal

end
