module

public import Pi2.Eval.Circuit.Bits
public import Pi2.Eval.Circuit.Rows
public import LeanPCS.Spec.Pi2.Compile.Builder

/-!
# `Pi2.Circuit.Lin`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Lin` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Lin`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Circuit

open Spec.Field Spec.Pi2 Spec.Pi2.Compile Lay

/-- **A linear form over values**: a constant plus `Σ coefficient · word(value)`. -/
structure LinForm where
  const : K
  terms : List (Nat × K)
  deriving Inhabited, DecidableEq

namespace LinForm

/-- One value. -/
def atom (u : Nat) : LinForm := ⟨0, [(u, 1)]⟩

/-- A constant. -/
def ofConst (k : K) : LinForm := ⟨k, []⟩

def add (A B : LinForm) : LinForm := ⟨A.const + B.const, A.terms ++ B.terms⟩

def scale (k : K) (A : LinForm) : LinForm := ⟨k * A.const, A.terms.map fun t ↦ (t.1, k * t.2)⟩

/-- A sum of forms. -/
def sum (l : List LinForm) : LinForm := l.foldl add (ofConst 0)

/-- Add `k · u` to sorted terms, merging an equal value's coefficient. -/
def insert (t : Nat × K) : List (Nat × K) → List (Nat × K)
  | [] => [t]
  | s :: rest =>
    if s.1 = t.1 then (s.1, s.2 + t.2) :: rest
    else if t.1 < s.1 then t :: s :: rest
    else s :: insert t rest

/-- The terms sorted by value, equal values merged, zero coefficients dropped. -/
def normTerms (l : List (Nat × K)) : List (Nat × K) :=
  (l.foldl (fun acc t ↦ insert t acc) []).filter fun t ↦ t.2 != 0

/-- The form with its terms sorted. -/
def norm (A : LinForm) : LinForm := ⟨A.const, normTerms A.terms⟩

end LinForm

/-- **Two forms are equal after sorting.** -/
def linEq (A B : LinForm) : Bool := A.norm == B.norm

namespace Flow

variable (c : Layout.Circuit) (F : Flow)

/-- **The linear step** of value `u`: its producer's formula, if linear, as a constant and `(coefficient, cell
value)` terms of its row, every cell it reads placed. -/
def linStep (u : Nat) : Option (K × List (K × Nat)) :=
  let p := F.producerOf u
  if p = noneV then none else
  match formulaAt c p with
  | .expr P =>
    let base := p / width c * width c
    if P.quadratic.isEmpty && decide (p < size c) &&
        P.linear.all (fun t ↦ decide (base + t.1 < size c) && F.cellAt (base + t.1) != noneV) then
      some (P.constant + kappaAt c p, P.linear.map fun t ↦ (t.2, F.cellAt (base + t.1)))
    else none
  | _ => none

/-- **Value `u` as a linear form**: its linear step, each cell's value read on (`fuel` steps deep), a value of
`stop` or with no linear step being an atom. -/
def linOf (stop : Nat → Bool) : Nat → Nat → LinForm
  | 0, u => .atom u
  | fuel + 1, u =>
    match linStep c F u with
    | none => .atom u
    | some (k0, terms) =>
      (terms.map fun t ↦ (if stop t.2 then LinForm.atom t.2 else linOf stop fuel t.2).scale t.1).foldl
        LinForm.add (.ofConst k0)

variable {c F} {w : Nat → K}

/-- The polynomial of a free bit's slot reading cell `r` (`c²`, `Bools`). -/
def sqPoly (r : Nat) : Layout.Poly := ((PolyBuilder.mk []).quadratic r r 1).build

variable (c F) in
/-- **Value `u` is a free bit**: its producer's formula is `c_r²`, `κ` zero, and cell `r` of its row holds `u`. -/
def isBit (u : Nat) : Bool :=
  let p := F.producerOf u
  let base := p / width c * width c
  u != noneV && p != noneV && decide (p < size c) && kappaAt c p == 0 &&
    (match formulaAt c p with
     | .expr P => P == sqPoly (p % width c) && decide (base + p % width c < size c) &&
        F.cellAt (base + p % width c) == u
     | _ => false)

end Flow

end Pi2.Circuit

end
