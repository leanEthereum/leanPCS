-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Plain.Circuit

/-!
# The permutation and the pole condition of a padded wiring, as compiled checks

The checks `Plain.Pole` proves sound (`permOn_of_permCheck`, `poleCondition_of_poleCheck`), defined apart from their
proofs with Lean's core alone, so that a runner (`lake exe mldsa-soundness-check`) compiles them without Mathlib:

* **`permCheck σ`**: `σ` maps every one of the `2^24` cells into the cells, and an inverse table takes it back;
* **`poleCheck σ`**: `half::peel`'s peeling (`Spec.Membership.peel`) as a loop on a stack, every term resolved.
-/

open LeanPCS

@[expose] public section

namespace Plain

open LeanPCS.Spec.Membership (predOf)
open LeanPCS.Spec.Plain (plainLogRows)

/-! ## The permutation -/

/-- An inverse table of `σ` on the cells (unchecked: `permCheck` checks it). -/
def inverseOf (sigma : Array Nat) : Array Nat :=
  (List.range Spec.Plain.plainCells).foldl (fun inv c ↦ inv.set! (sigma.getD c 0) c)
    (Array.replicate Spec.Plain.plainCells 0)

/-- **`σ` permutes the cells**, checked: each cell's image is a cell that the inverse table takes back. -/
def permCheck (sigma : Array Nat) : Bool :=
  let inv := inverseOf sigma
  (List.range Spec.Plain.plainCells).all fun c ↦
    decide (sigma.getD c 0 < Spec.Plain.plainCells) && inv.getD (sigma.getD c 0) 0 == c

/-- The terms: `2^22` gates and `8` pins. -/
def termCount : Nat := 2 ^ plainLogRows + 8

/-- **The term owning a cell's out edge** (`half::owner`), by number: row `c / 4`'s gate for an `X` or `C` cell, pin
`c / 4` for the `V` cell of a row below `8`. -/
def ownerNum (c : Nat) : Option Nat :=
  if c % 4 = 0 ∨ c % 4 = 2 then some (c / 4)
  else if c % 4 = 3 ∧ c / 4 < 8 then some (2 ^ plainLogRows + c / 4) else none

/-! ## The peeling -/

variable (sigma : Array Nat)

/-- An owner open at `done`: none if resolved. -/
def openOwner (done : Array Bool) (o : Option Nat) : Option Nat := o.filter fun t ↦ !done.getD t false

/-- **One step's term** at cell `c` of predecessor `p` (`half::peel`'s pick): the one open owner of the two edges. -/
def pickAt (done : Array Bool) (c p : Nat) : Option Nat :=
  match openOwner done (ownerNum p), openOwner done (ownerNum c) with
  | some a, some b => if a = b then some a else none
  | some t, none => some t
  | none, some t => some t
  | none, none => none

/-- An owner is none, `t` or done. -/
def okOwner (done : Array Bool) (t : Nat) : Option Nat → Bool
  | none => true
  | some u => u == t || done.getD u false

/-- **A step is sound**: `t` owns the edge out of `c` or out of `p`, each of the two owners is none, `t` or done. -/
def stepOk (done : Array Bool) (t c p : Nat) : Bool :=
  (ownerNum c == some t || ownerNum p == some t) && okOwner done t (ownerNum c) && okOwner done t (ownerNum p)

/-- The cells whose edges a term owns, and their successors (pushed when it is resolved). -/
def edgesOf (t : Nat) : List Nat :=
  let cells := if t < 2 ^ plainLogRows then [4 * t, 4 * t + 2] else [4 * (t - 2 ^ plainLogRows) + 3]
  cells.flatMap fun e ↦ [sigma.getD e 0, e]

/-- **The term resolved at cell `c`**, if any: for `c < 2^24` whose table predecessor `p` is one (`σ p = c`), the
picked term, if the step is sound. -/
def stepAt (pred : Array Nat) (done : Array Bool) (c : Nat) : Option Nat :=
  if c < Spec.Plain.plainCells then
    let p := pred.getD c 0
    if p < Spec.Plain.plainCells ∧ sigma.getD p 0 = c then
      match pickAt done c p with
      | some t => if stepOk done t c p then some t else none
      | none => none
    else none
  else none

/-- **The peeling loop**, with fuel: the stack first, else the next cell `i`; a resolved term's edges pushed. -/
def peelLoop (pred : Array Nat) : Nat → Nat → List Nat → Array Bool → Array Bool
  | 0, _, _, done => done
  | fuel + 1, i, c :: rest, done =>
    match stepAt sigma pred done c with
    | some t => peelLoop pred fuel i (edgesOf sigma t ++ rest) (done.set! t true)
    | none => peelLoop pred fuel i rest done
  | fuel + 1, i, [], done =>
    match stepAt sigma pred done i with
    | some t => peelLoop pred fuel (i + 1) (edgesOf sigma t) (done.set! t true)
    | none => peelLoop pred fuel (i + 1) [] done

/-- **The pole condition, checked**: after the peeling (`2^24 + 4 · terms + 1` steps, `half::peel`'s), every term is
resolved. -/
def poleCheck : Bool :=
  let done := peelLoop sigma (predOf sigma) (Spec.Plain.plainCells + 4 * termCount + 1) 0 []
    (Array.replicate termCount false)
  (List.range termCount).all fun t ↦ done.getD t false

end Plain

end
