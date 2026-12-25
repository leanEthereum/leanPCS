/-
  LeanPcs.Protocol.Compile.SpecRules.Grind

  The per-message security target, and a follower that starts with a challenge.
-/

module

public import LeanPcs.Field
import LeanPcs.Protocol.Field
public import Spec.Verifier.Transcript
public import Spec.Verifier.Parameters
public import Mathlib.Basic.ENNReal.Basic

/-!
# Grinds

Every verifier message's round-by-round error, after the grind before it, is at most
`εmsg = 2^-securityBits` (`SECURITY_BITS`, `crates/verifier/src/transcript.rs`).

`q.StartsSample R`: `q` starts with a challenge, or returns at once a value satisfying `R`, what
the follower of a program that may end on a grind must do (`EndToEnd.Sound.Moves`).
-/

namespace LeanPcs.Protocol.Compile

open _root_.Spec.Field Spec.Verifier.Compile.VerifierProgram

@[expose] public section

variable {α : Type}

/-! ## A follower that starts with a challenge -/

end
end LeanPcs.Protocol.Compile

namespace Spec.Verifier.Compile.VerifierProgram

@[expose] public section

open LeanPcs.Protocol.Compile
open _root_.Spec.Field Spec.Verifier.Compile.VerifierProgram
variable {α : Type}

/-- `q` starts with a challenge, or returns at once a value satisfying `R`. -/
def StartsSample (R : α → Prop) : VerifierProgram α → Prop
  | sample _ => True
  | ret a => R a
  | _ => False

theorem StartsSample.mono {R R' : α → Prop} (hR : ∀ a, R a → R' a) :
    ∀ {q : VerifierProgram α}, q.StartsSample R → q.StartsSample R'
  | sample _, _ => trivial
  | ret a, h => hR a h

end
end Spec.Verifier.Compile.VerifierProgram

namespace LeanPcs.Protocol.Compile
@[expose] public section

open _root_.Spec.Field Spec.Verifier.Compile.VerifierProgram
variable {α : Type}

end
end LeanPcs.Protocol.Compile
