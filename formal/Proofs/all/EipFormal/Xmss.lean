module

public import EipFormal.Closed
public import Pi2.Contract.Xmss
public import Spec.Inner.View
public import VerifierCircuit.Proof.ComposeUGuards

/-!
# The end theorems at the deployment of the benchmark program

One deployment of M at the capacity `LeanVM.Parameters.Whir.maxLogStack` (`pipeline::CAPACITY`) replays each stock
    proof of the
program that the stock verifier accepts, at each size and rate.
-/

@[expose] public section

namespace EipFormal

/-- The deployment of the benchmark program at the capacity `LeanVM.Parameters.Whir.maxLogStack`. -/
def xmss : Class where
  data := Spec.Inner.Data.xmss
  release := Spec.Inner.Release.xmss
  view := Spec.Inner.View.xmss
  capacity := LeanVM.Parameters.Whir.maxLogStack
  mem := by simp [Spec.Inner.Data.classes]
  contracts := Pi2.Contract.Xmss.isVerifier

-- π1's error bounds have powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- The deployment admits each program of `2^18` instructions, the size of the benchmark program, and no program at a
capacity above its own. π1's soundness and completeness errors are below one at `2^128` calls. -/
theorem Xmss.guard :
    (∀ p : LeanVM.Semantics.LeanIsaProgram, p.logSize = 18 → VerifierCircuit.Statement.Admitted p xmss.capacity) ∧
      (∀ p, ¬ VerifierCircuit.Statement.Admitted p (xmss.capacity + 1)) ∧
      Security.Pi1.ksBound (2 ^ 128) < 1 ∧ Security.Pi1.completenessBound (2 ^ 128) < 1 := by
  refine ⟨VerifierCircuit.Proof.ComposeU.admitted_deployed, VerifierCircuit.Proof.ComposeU.not_admitted_above, ?_, ?_⟩
  · norm_num [Security.Pi1.ksBound]
  · norm_num [Security.Pi1.completenessBound, Security.LeanPcs.completenessBound]

/-- **Every end theorem of `formal/` at the deployment of the benchmark program.** -/
theorem Xmss.theorems_hold : Closed xmss := closed xmss

end EipFormal

end
