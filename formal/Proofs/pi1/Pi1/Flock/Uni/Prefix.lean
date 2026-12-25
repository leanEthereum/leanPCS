-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Flock.Uni.Parse

@[expose] public section

/-!
# Transcripts that agree up to a challenge

`AgreeAt`: two transcripts agree at challenge `i` of round `j` (the rounds before `j`, round `j`'s message and its
challenges before `i`). A completed transcript agrees there with its prefix (`agree_pfx`).
-/

namespace FlockSound.Uni

open UniStatement UniSound LeanVM.Parameters LeanVM.Semantics Finset Polynomial
open LeanVM.Protocol (Column)

variable {κ : ℕ}

/-- **Two transcripts agree at challenge `i` of round `j`**: on the rounds before `j`, round `j`'s
message and its challenges before `i`. -/
def AgreeAt (d d' : Done) (j i : ℕ) : Prop :=
  (∀ a < j, rd d a = rd d' a) ∧ (rd d j).1 = (rd d' j).1 ∧
    ∀ b < i, (rd d j).2.getD b 0 = (rd d' j).2.getD b 0

section Fields

variable {d d' : Done}

end Fields

/-! ## The prefix property -/

/-- **A transcript agrees with its prefix** at `(j, i)`: its rounds before `j`, round `j`'s message
and its first `i` challenges. -/
theorem agree_pfx {done : Done} {j : ℕ} (hj : j < done.length) (i : ℕ) :
    AgreeAt (done.take j ++ [((rd done j).1, (rd done j).2.take i)]) done j i := by
  have hl : (done.take j).length = j := by simp only [List.length_take]; omega
  refine ⟨fun a ha ↦ ?_, ?_, fun b hb ↦ ?_⟩
  · rw [rd_append_left (by omega), rd_take ha]
  · rw [rd_append_right (by omega), hl, Nat.sub_self]
    rfl
  · rw [rd_append_right (by omega), hl, Nat.sub_self]
    show ((rd done j).2.take i).getD b 0 = (rd done j).2.getD b 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hb, ite_true]

end FlockSound.Uni

end
