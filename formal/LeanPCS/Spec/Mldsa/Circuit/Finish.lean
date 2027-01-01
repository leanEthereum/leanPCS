module

public import LeanPCS.Spec.Mldsa.Circuit.Gb

/-!
# ML-DSA-87's circuit: closing it

`crates/membership/quotient/src/circuit.rs` (`Builder::assert_eq`, `Builder::finish` with its union-find) and
`crates/mldsa/circuit/src/gadgets.rs` (`Gb::finish`).

**The equalities.** `Builder::assert_eq(a, b)` records `a = b` (unless `a = b` already; a free source cannot be
asserted). `finish` puts the cells reading two asserted sources on one cycle of the wiring: a union-find over the
slots (`0`, `1`, `3`, row `r` at `3 + r`, wire `i` at `n + 3 + i`), linking the larger root under the smaller
with path halving (`classRep`). Each cell then joins the cycle of its slot's representative, in membership's order
(`Spec.Membership.wiring`: every row's `V` cell in row order, then every reading cell in row order, roles `X, Y, C`).
Without equalities or wires this is membership's wiring.

**`Gb::finish`**: the Rust's `Gb` records each row into its `quotient` builder as it goes; here the gadgets' rows are
replayed into one at the end (a bit row as `input`, every other as `row`: the same rows, the bits its inputs), the
recorded equalities asserted, and it is closed as membership's `finish`
(`Spec.Membership.finish`: the packing rows, the anchors, idle rows, the random rows) with the wiring above.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Circuit

open Spec.Membership

/-- `quotient::circuit::Builder` with its equalities: the rows (the anchors first, idle until `finish`), the input
rows, the pairs asserted equal. -/
structure QBuilder where
  rows : Array Row
  inputs : Array Nat
  equal : Array (Src × Src)
  wires : Nat

/-- `Builder::assert_eq`: `a = b` recorded unless the sources are one; `false` when one is free (the Rust panics). -/
def QBuilder.assertEq (b : QBuilder) (x y : Src) : QBuilder × Bool :=
  (if x = y then b else { b with equal := b.equal.push (x, y) }, x != .free && y != .free)

/-- A source's slot in `finish`. The constants `0, 1, 3` have slots `0, 1, 2`, row `r` has slot `3 + r`, wire `i` has
slot `n + 3 + i`, and a free cell has none. -/
def slot (n : Nat) : Src → Option Nat
  | .zero => some 0
  | .one => some 1
  | .three => some 2
  | .row r => some (3 + r)
  | .wire i => some (n + 3 + i)
  | .free => none

/-- `find` with path halving, `parent.size` steps at most (the depth of a tree of `size` slots is below `size`). -/
def findRoot (parent : Array Nat) (x : Nat) : Array Nat × Nat := Id.run do
  let mut parent := parent
  let mut x := x
  for _ in [0:parent.size] do
    let p := parent.getD x x
    if p = x then break
    parent := parent.set! x (parent.getD p p)
    x := parent.getD x x
  return (parent, x)

/-- **The representatives** (`finish`'s union-find over `size` slots): for each asserted pair, the roots of its two
slots found; if they differ, the larger linked under the smaller; then each slot's root. (A root is the least slot
of its class: linking keeps it so.) A pair with a free source is skipped (the Rust asserts there are none). -/
def classRep (n size : Nat) (equal : Array (Src × Src)) : Array Nat := Id.run do
  let mut parent := Array.range size
  for (a, b) in equal do
    match slot n a, slot n b with
    | some sa, some sb =>
      let (p, ra) := findRoot parent sa
      let (p, rb) := findRoot p sb
      parent := if ra = rb then p else p.set! (max ra rb) (min ra rb)
    | _, _ => pure ()
  let mut rep := Array.replicate size 0
  for x in [0:size] do
    let (p, r) := findRoot parent x
    parent := p
    rep := rep.set! x r
  return rep

/-- **The wiring with equalities** (`finish`): membership's (`Spec.Membership.wiring`), each cell joining the cycle of
its slot's representative (`classRep`). -/
def wiringEq (logRows wires : Nat) (rows : Array Row) (equal : Array (Src × Src)) : Array Nat := Id.run do
  let n := 2 ^ logRows
  let none := 4 * n
  let slots := n + 3 + wires
  let rep := classRep n slots equal
  let mut first : Array Nat := Array.replicate slots none
  let mut last : Array Nat := Array.replicate slots none
  let mut sigma : Array Nat := Array.range (4 * n)
  for r in [0:n] do
    let (at_, cell) := (rep.getD (3 + r) (3 + r), 4 * r + 3)
    if first[at_]! = none then first := first.set! at_ cell
    else sigma := sigma.set! last[at_]! cell
    last := last.set! at_ cell
    sigma := sigma.set! cell first[at_]!
  for r in [0:n] do
    let row := rows.getD r idle
    for (role, src) in [(0, row.x), (1, row.y), (2, row.c)] do
      match slot n src with
      | Option.none => pure ()
      | some s =>
        let at_ := rep.getD s s
        let cell := 4 * r + role
        if first[at_]! = none then first := first.set! at_ cell
        else sigma := sigma.set! last[at_]! cell
        last := last.set! at_ cell
        sigma := sigma.set! cell first[at_]!
  return sigma

/-- **`Builder::finish` with equalities** on `2^logRows` rows: as membership's `finish` (`Spec.Membership.finish`:
the packing rows after every row built, the anchors `(0, 0, s_k)`, idle rows, the last `16` rows random rows), the
wiring `wiringEq`; with whether the Rust's assertions hold (every public word of `64` bits, room for the used rows
and the random rows). -/
def QBuilder.finish (logRows : Nat) (public_ : List (List Src)) (b : QBuilder) : Membership.Circuit × Bool :=
  let start := b.rows.size
  let r := ((public_.mapM packWord).run ⟨b.rows, b.inputs⟩).run
  let words := r.1
  let built := r.2
  let sources : List Src := words ++ [.zero, .one, .three]
  let n := 2 ^ logRows
  let rows := Array.ofFn (n := n) fun r ↦
    if r.val < publicRows then ⟨.zero, .zero, sources.getD r.val .zero⟩
    else if n - randomRows ≤ r.val then (RandomShape.of (n - 1 - r.val)).row
    else built.rows.getD r.val idle
  let ok := public_.all (·.length == wordBits) && built.rows.size + randomRows ≤ n
  (⟨logRows, built.rows.size, rows, built.inputs, wiringEq logRows b.wires rows b.equal,
    (start, built.rows.size - start), b.wires⟩, ok)

/-- `Gb::finish`'s flags: the bit rows among the rows so far. -/
def Gb.isBit (g : Gb) : Array Bool :=
  g.bitRows.foldl (fun f r ↦ f.set! r true) (Array.replicate (publicRows + g.rows.size) false)

/-- The replay step for the gadgets' row `i` (row `8 + i`): `input` if it is a bit row, else `row`. -/
def Gb.replayStep (g : Gb) (isBit : Array Bool) (b : QBuilder) (i : Nat) : QBuilder :=
  if isBit.getD (publicRows + i) false then
    { b with rows := b.rows.push ⟨.row (publicRows + i), .row (publicRows + i), .row (publicRows + i)⟩,
             inputs := b.inputs.push (publicRows + i) }
  else { b with rows := b.rows.push (g.rows.getD i idle) }

/-- The replay: a `quotient` builder holding the anchors, then every row of the gadgets in order (the Rust's builder at
`Gb::finish`). -/
def Gb.replay (g : Gb) : QBuilder :=
  (List.range g.rows.size).foldl (g.replayStep g.isBit) ⟨Array.replicate publicRows idle, #[], #[], g.wires.size⟩

/-- `Gb::finish`'s assertions: each equality asserted in order, with whether none reads a free cell. -/
def QBuilder.assertAll (b : QBuilder) (equal : Array (Src × Src)) : QBuilder × Bool :=
  equal.foldl (fun (b, ok) (x, y) ↦ let (b', fine) := b.assertEq x y; (b', ok && fine)) (b, true)

/-- **`Gb::finish`**: the gadgets' rows replayed into a `quotient` builder holding the anchors (a bit row as
`input`, reading itself three times; every other as `row`: `replay`), the equalities asserted in order
(`assertAll`), then closed on `2^logRows` rows with the public words' bits; with whether the Rust's assertions hold
(`ok` of the gadgets too). -/
def Gb.finish (logRows : Nat) (public_ : List (List Src)) (g : Gb) : Membership.Circuit × Bool :=
  let (b, fine) := g.replay.assertAll g.equal
  let (circuit, fits) := b.finish logRows public_
  (circuit, g.ok && fine && fits)

end LeanPCS.Spec.Mldsa.Circuit

end
