-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Flock.Uni.Shape
public import Pi1.Rounds.FlockStatement

@[expose] public section

/-!
# The fixed challenges' number

`length_fixedChallenges`: Flock's verifier has `7` fixed challenges (`Flock.fixedChallenges`).
-/

namespace FlockSound.Uni

open UniStatement UniSound LeanVM.Parameters LeanVM.Semantics

/-- There are `7` fixed challenges. -/
theorem length_fixedChallenges : Flock.fixedChallenges.length = 7 := rfl

end FlockSound.Uni

end
