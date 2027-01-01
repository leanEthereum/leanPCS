-- New here: membership's zero knowledge, the steps put together.
module

public import Membership.Zk.Compose.Real.All
public import Membership.Zk.Compose.EndClose.All

/-!
# Membership's zero knowledge: the end

**`zeroKnowledge_holds`**, **`zeroKnowledgePre_holds`**: proved, given only the evaluated `wiringCheck`
(`realClosePre_holds`: `Real/`; `endClose`: `EndClose/`).
-/

open LeanPCS

@[expose] public section

namespace Membership.Zk.Compose

/-- **Membership's zero knowledge, one proof** (`Security.Membership.ZeroKnowledge`), given the evaluated
`wiringCheck`: the first step (`realClosePre_holds`) and the last (`endClose`). -/
theorem zeroKnowledge_holds (hW : Membership.Completeness.wiringCheck = true) :
    Security.Membership.ZeroKnowledge simulator :=
  (zeroKnowledge_both (realClosePre_holds hW) hW).1

/-- **Membership's zero knowledge with a pre-proof phase** (`Security.Membership.ZeroKnowledgePre`), given the
evaluated `wiringCheck`. -/
theorem zeroKnowledgePre_holds (hW : Membership.Completeness.wiringCheck = true) :
    Security.Membership.ZeroKnowledgePre simulator :=
  (zeroKnowledge_both (realClosePre_holds hW) hW).2

end Membership.Zk.Compose

end
