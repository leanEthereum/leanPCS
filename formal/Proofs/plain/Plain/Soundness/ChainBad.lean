-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/ChainBad.lean` (`stOfLabel`, `listMax0_W`, `shapeW_valid`), for v5p.
module

public import Plain.Soundness.Runs
public import Membership.Soundness.ChainWords

/-!
# The transcript's bad answers: v5p's chain kit

The chain's bad answers, their counts and the transcript off them are membership's
(`Membership/Soundness/{ChainBad,ChainWords}.lean`), at a chain kit (`Membership.Soundness.ChainKit`): v5p's
(`plainKit`) names the statement of its label (`stOfLabel`, after the name `quotient-v5p-plain`) and `W`'s `2^25`
words (`shapeW`; `T`'s `2^28` are membership's).
-/

@[expose] public section

namespace Plain.Soundness

open Spec Spec.Membership

/-- The statement a plain label names: `piop`, `msg` after the name (`18` bytes), the IV and the lengths. -/
def stOfLabel (lab : Bytes) : Statement := ⟨(lab.drop 92).take 40, (lab.drop 60).take 32⟩

/-- leanPCS's level-0 list at plain `W`'s `2^25` words. -/
theorem listMax0_W : LeanPcs.listMax0 shapeW = 86 := by decide +kernel

theorem shapeW_valid : shapeW.Valid := by decide

/-- **v5p's chain kit**: its label's statement (`stOfLabel`), `W`'s `2^25` words. -/
def plainKit : Membership.Soundness.ChainKit := ⟨stOfLabel, shapeW, shapeW_valid, listMax0_W.le, by decide⟩

end Plain.Soundness

end
