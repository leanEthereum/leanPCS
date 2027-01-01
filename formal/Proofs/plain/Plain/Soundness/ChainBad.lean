-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/ChainBad.lean` (`stOfLabel`), for v5p.
module

public import Plain.Soundness.Runs
public import Membership.Soundness.ChainWords

/-!
# The transcript's bad answers: v5p's chain kit

The chain's bad answers, their counts and the transcript off them are membership's
(`Membership/Soundness/{ChainBad,ChainWords}.lean`), at a chain kit (`Membership.Soundness.ChainKit`): v5p's
(`plainKit`) names the statement of its label (`stOfLabel`, after the name `quotient-v5p-plain`) and the shapes
of `W` and `T` (`shapeW`, `shapeT`).
-/

open LeanPCS

@[expose] public section

namespace Plain.Soundness

open Spec Spec.Membership

/-- The statement a plain label names: `piop`, `msg` after the name (`18` bytes), the IV and the lengths. -/
def stOfLabel (lab : Bytes) : Statement := ⟨(lab.drop 92).take 40, (lab.drop 60).take 32⟩

/-- **v5p's chain kit**: its label's statement (`stOfLabel`), `W`'s `2^24` words and `T`'s `2^27`. -/
def plainKit : Membership.Soundness.ChainKit := ⟨stOfLabel, shapeW, shapeT⟩

end Plain.Soundness

end
