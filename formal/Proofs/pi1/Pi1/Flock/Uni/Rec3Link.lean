-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Flock.Uni.Link
public import Pi1.Rounds.RecStatement

@[expose] public section

/-!
# The squares' number

`length_squares`: `squares c n` (`c, c², c⁴, …`) has `n` elements.
-/

namespace FlockSound.Uni

open UniStatement UniSound LeanVM.Parameters LeanVM.Semantics

/-- `squares c n` has length `n`. -/
theorem length_squares : ∀ (c : E) (n : ℕ), (squares c n).length = n
  | _, 0 => rfl
  | c, n + 1 => by simp [squares, length_squares (c * c) n]

end FlockSound.Uni

end
