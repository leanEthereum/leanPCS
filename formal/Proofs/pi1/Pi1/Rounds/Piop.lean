-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Rounds.Sumcheck

@[expose] public section

/-!
# Reading an opened transcript

The candidate stacks (`Stk`) and the readers of an opened transcript the rounds' states use: round `j` (`rd`),
Flock's transcript, rounds `1 … nF` (`fdOf`), and the batching sumcheck's records, from round `nF + 3` on (`brOf`),
with their lemmas under appending a round.
-/

namespace Pi1.Rounds

open LeanVM.Parameters Pi1.Rounds Finset
open scoped ENNReal

/-! ## The statement, the candidates -/

/-- **A candidate**: a stack, word by word. -/
abbrev Stk := ℕ → K

/-! ## Reading an opened transcript -/

/-- Round `j` of an opened transcript. -/
def rd {M : Type} (q : Op M) (j : ℕ) : (Option M × List E) × List E := q.getD j ((none, []), [])

/-- Flock's transcript in an opened one: rounds `1 … nF`, their values and challenges. -/
def fdOf {M : Type} (nF : ℕ) (q : Op M) : Done :=
  ((q.drop 1).take nF).map fun x => ((none, x.1.2), x.2)

/-- The batching sumcheck's rounds in an opened one: from round `nF + 3` on. -/
def brOf {M : Type} (nF : ℕ) (q : Op M) : List (List E × List E) :=
  (q.drop (nF + 3)).map fun x => (x.1.2, x.2)

section Read

variable {M : Type}

/-- Appending rounds does not change an earlier round. -/
theorem rd_append_lt (q l : Op M) (j : ℕ) (h : j < q.length) : rd (q ++ l) j = rd q j := by
  simp [rd, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The round at index `q.length` of `q ++ [x]` is `x`. -/
theorem rd_append_self (q : Op M) (x : (Option M × List E) × List E) : rd (q ++ [x]) q.length = x := by
  simp [rd, List.getD_eq_getElem?_getD]

/-- A round appended within Flock's appends to `fdOf`. -/
theorem fdOf_append_le (nF : ℕ) (q : Op M) (x : (Option M × List E) × List E) (h1 : 1 ≤ q.length)
    (h2 : q.length ≤ nF) : fdOf nF (q ++ [x]) = fdOf nF q ++ [((none, x.1.2), x.2)] := by
  unfold fdOf
  rw [List.drop_append_of_le_length h1, List.take_of_length_le (by simp; omega),
    List.take_of_length_le (by simp; omega)]
  simp

/-- A round appended after Flock's keeps `fdOf`. -/
theorem fdOf_append_gt (nF : ℕ) (q : Op M) (x : (Option M × List E) × List E)
    (h : nF + 1 ≤ q.length) : fdOf nF (q ++ [x]) = fdOf nF q := by
  unfold fdOf
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- A round appended in the batch appends to `brOf`. -/
theorem brOf_append (nF : ℕ) (q : Op M) (x : (Option M × List E) × List E)
    (h : nF + 3 ≤ q.length) : brOf nF (q ++ [x]) = brOf nF q ++ [(x.1.2, x.2)] := by
  unfold brOf
  rw [List.drop_append_of_le_length h]
  simp

/-- There are no batch rounds in a transcript of at most `nF + 3` rounds. -/
theorem brOf_of_length (nF : ℕ) (q : Op M) (h : q.length ≤ nF + 3) : brOf nF q = [] := by
  simp [brOf, List.drop_eq_nil_of_le h]

/-- The batch has `q.length - (nF + 3)` rounds. -/
theorem length_brOf (nF : ℕ) (q : Op M) : (brOf nF q).length = q.length - (nF + 3) := by
  simp [brOf]

end Read

end Pi1.Rounds

end
