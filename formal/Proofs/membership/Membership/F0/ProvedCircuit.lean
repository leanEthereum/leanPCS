-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Membership.Circuit

open LeanPCS

@[expose] public section

/-!
# The circuit the proofs read, and the deployed one

`finishT` is `Spec.Membership.finish` but for the anchors of the constants `1` and `3`, which read their constant as
`Y` too (`(0, c, c)`); `membershipT` the membership circuit closed by it. The deployed circuit
(`Spec.Membership.membership`) is `circuitV5c (membershipT n)`: the same rows with every anchor `(0, 0, s_k)`, the
wiring rebuilt (`rows_eq_v5c`, `sigma_eq_wiring`). The proofs of F0 read `membershipT`'s rows and move to the
deployed circuit through `circuitV5c`.
-/

namespace Membership.F0

open Spec.Membership

attribute [local irreducible] membershipBuilder

/-- `finish` with the anchors of `1` and `3` reading their constant as `Y` too. -/
def finishT (logRows : Nat) (public_ : List (List Src)) (b : Builder) : Circuit :=
  let start := b.rows.size
  let r := ((public_.mapM packWord).run b).run
  let words := r.1
  let b := r.2
  let sources : List Src := words ++ [.zero, .one, .three]
  let n := 2 ^ logRows
  let rows := Array.ofFn (n := n) fun r ↦
    if r.val < publicRows then
      let c := sources.getD r.val .zero
      ⟨.zero, (if c = .one ∨ c = .three then c else .zero), c⟩
    else if n - randomRows ≤ r.val then (RandomShape.of (n - 1 - r.val)).row
    else b.rows.getD r.val idle
  ⟨logRows, b.rows.size, rows, b.inputs, wiring logRows rows, (start, b.rows.size - start), 0⟩

/-- The membership circuit closed by `finishT`. -/
def membershipT (logRows : Nat) : Circuit :=
  let r := (membershipBuilder.run Builder.new).run
  finishT logRows (publicWordWires r.1) r.2

/-- **A circuit with v5c's anchors**: every anchor row (`k < publicRows`) `(0, 0, s_k)`, the wiring rebuilt. -/
def circuitV5c (c : Circuit) : Circuit :=
  let rows := Array.ofFn (n := c.rows.size) fun r ↦
    let row := c.rows.getD r.val idle
    if r.val < publicRows then ⟨.zero, .zero, row.c⟩ else row
  { c with rows := rows, sigma := wiring c.logRows rows }

/-- **The deployed circuit's rows are `membershipT`'s with v5c's anchors.** -/
theorem rows_eq_v5c (n : Nat) : (membership n).rows = (circuitV5c (membershipT n)).rows := by
  apply Array.ext
  · simp [membership, finish, membershipT, finishT, circuitV5c]
  · intro i h1 h2
    have hi : i < 2 ^ n := by simpa [membership, finish] using h1
    simp only [membership, finish, membershipT, finishT, circuitV5c, Array.getElem_ofFn,
      Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, dite_true, Option.getD_some]
    by_cases h : i < publicRows
    · simp only [h, ite_true]
    · simp only [h, ite_false]

/-- The deployed circuit's `sigma` is the wiring of its rows. -/
theorem sigma_eq_wiring (n : Nat) : (membership n).sigma = wiring n (membership n).rows := rfl

/-- The deployed circuit at `n` has `logRows = n`. -/
theorem logRows_v5c (n : Nat) : (membership n).logRows = n := rfl

/-- The deployed circuit at `n` uses as many rows as `membershipT n`. -/
theorem usedRows_v5c (n : Nat) : (membership n).usedRows = (membershipT n).usedRows := rfl

/-- The deployed circuit has the inputs of `membershipT`. -/
theorem inputs_v5c (n : Nat) : (membership n).inputs = (membershipT n).inputs := rfl

/-- The deployed circuit has the packing of `membershipT`. -/
theorem packing_v5c (n : Nat) : (membership n).packing = (membershipT n).packing := rfl

end Membership.F0

end
