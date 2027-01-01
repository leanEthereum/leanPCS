-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Mldsa.Circuit.Deployed
public import LeanPCS.Spec.Plain.Circuit

/-!
# The wiring's evaluated check

What v5p's relation (`Spec.Plain.Satisfies σ words cells`) says about the builder's sources depends on the wiring
alone: two cells on one cycle of `σ` hold one value (the copies), and every row holds the gate (all `2^22` of them).
`wireCheck σ g pub` checks, on `σ` and the gadgets' state `g` (rows from row `8`, equalities) and the public words'
bits `pub` (`Gb.run`'s result), that the cells the soundness argument reads lie on the cycles it needs:

* **`certOk σ R D`**: `R`, `D` certify cycles: for each cell `c`, either `D c = 0` and `R c = c`, or `σ c` is a cell
  with `R (σ c) = R c` and `D (σ c) + 1 = D c`. Then `σ^{D c} c = R c`, so every cell holds its representative's
  value (`Mldsa.Wire.cert_cells`). `cycleCert σ` computes them by walking each cycle (its correctness is not needed:
  the check is what the proof reads);
* **`anchorsOk`**: the `X`, `Y` cells of the anchors `5, 6, 7` (rows `(0, 0, 0)`, `(0, 0, 1)`, `(0, 0, 3)`) share the
  representative of anchor `5`'s `C` cell, which reads the constant `0`; with the pins `0, 1, 3` the `C` cells of the
  anchors `5, 6, 7` hold `0, 1, 3` (`refCell` of the constants);
* **`rowsOk`**: every gadget row `i` (circuit row `8 + i`): its `X`, `Y`, `C` cells share their sources'
  representatives (`refCell`: a row's `V`, a wire's first read, or a constant's anchor `C`);
* **`equalOk`**: every asserted pair's sources share a representative;
* **`packOk`**: the packing rows (from row `8 + |g.rows|`, `63` a word, `(3, b, acc)` from bit `62` down to bit `0`,
  `acc` bit `63` first) and the anchors `0 … 4` (`(0, 0, s_k)`, `s_k` the last packing row of word `k`) read as
  `Spec.Membership.finish` builds them.

`deployedWireCheck ()` is `wireCheck` on the circuit for OpenSSL's key; `lake exe mldsa-wire-check` evaluates it.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Wire

open Spec.Membership Spec.Mldsa.Circuit

/-- The cells of v5p's circuit: `4 · 2^22`. -/
abbrev cellCount : Nat := Spec.Plain.plainCells

/-- `p i` for every `i < n` (`Nat.all`, compiled tail-recursive). -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool := Nat.all n fun i _ ↦ p i

/-- The cell whose value a source is: row `r`'s `V` cell; for the constants `0`, `1`, `3` the `C` cell of the anchor
`5`, `6`, `7` that reads it (`22`, `26`, `30`); a wire its first read, a free source none (`cellCount`). -/
def refCell (wires : Array Nat) : Src → Nat
  | .zero => 22
  | .one => 26
  | .three => 30
  | .row r => 4 * r + 3
  | .wire i => wires.getD i cellCount
  | .free => cellCount

/-- Two cells, both cells of the circuit, with one representative. -/
def same (R : Array Nat) (a b : Nat) : Bool := a < cellCount && b < cellCount && R.getD a 0 == R.getD b 0

/-- **The cycle certificate**: every cell `c` has `D c = 0` and `R c = c`, or `σ c` a cell, `R (σ c) = R c` and
`D (σ c) + 1 = D c`. -/
def certOk (sigma R D : Array Nat) : Bool :=
  allBelow cellCount fun c ↦
    sigma.getD c 0 < cellCount &&
      if D.getD c 0 = 0 then R.getD c 0 == c
      else R.getD (sigma.getD c 0) 0 == R.getD c 0 && D.getD (sigma.getD c 0) 0 + 1 == D.getD c 0

/-- The certificate of `σ`'s cycles: each cycle, from its least cell `c`, labelled `c`, its cells at distance
`len − i` from `c` along `σ` (`i` steps after `c`). Unverified: `certOk` checks it. -/
def cycleCert (sigma : Array Nat) : Array Nat × Array Nat := Id.run do
  let n := sigma.size
  let mut rep : Array Nat := Array.replicate n n
  let mut dist : Array Nat := Array.replicate n 0
  for c in [0:n] do
    if rep.getD c 0 = n then
      let mut len := 1
      let mut x := sigma.getD c c
      for _ in [0:n] do
        if x = c ∨ n ≤ x then break
        len := len + 1
        x := sigma.getD x x
      rep := rep.set! c c
      x := sigma.getD c c
      let mut d := len - 1
      for _ in [0:n] do
        if x = c ∨ n ≤ x then break
        rep := rep.set! x c
        dist := dist.set! x d
        d := d - 1
        x := sigma.getD x x
  return (rep, dist)

/-- **The anchors' constants**: the `X`, `Y` cells of the anchors `5`, `6`, `7` share the representative of anchor
`5`'s `C` cell (cell `22`, reading `0`). -/
def anchorsOk (R : Array Nat) : Bool :=
  same R 20 22 && same R 21 22 && same R 24 22 && same R 25 22 && same R 28 22 && same R 29 22

/-- **The gadget rows**: row `i` of `g` is circuit row `8 + i`; its `X`, `Y`, `C` cells share their sources'
representatives, and its `V` cell is a cell. -/
def rowsOk (R : Array Nat) (g : Gb) : Bool :=
  allBelow g.rows.size fun i ↦
    let row := g.rows.getD i idle
    let r := publicRows + i
    same R (4 * r) (refCell g.wires row.x) && same R (4 * r + 1) (refCell g.wires row.y) &&
      same R (4 * r + 2) (refCell g.wires row.c) && 4 * r + 3 < cellCount

/-- **The equalities**: every asserted pair's sources share a representative. -/
def equalOk (R : Array Nat) (g : Gb) : Bool :=
  g.equal.all fun p ↦ same R (refCell g.wires p.1) (refCell g.wires p.2)

/-- Packing row `j < 63` of word `k`: after the gadgets' rows (`8 + |g.rows|`, `QBuilder.finish`'s `start`), `63` a
word. -/
def packRow (g : Gb) (k j : Nat) : Nat := publicRows + g.rows.size + 63 * k + j

/-- **The packing and the anchors `0 … 4`**: for word `k` (its bits `pub[k]`), anchor `k`'s `X`, `Y` cells on `0`'s
representative, its `C` cell on the `V` cell of the word's last packing row; packing row `j` reading `(3, bit 62 − j,
acc)`, `acc` bit `63` for `j = 0`, else the previous packing row. -/
def packOk (R : Array Nat) (g : Gb) (pub : List (List Src)) : Bool :=
  allBelow publicWords fun k ↦
    let w := pub.getD k []
    same R (4 * k) 22 && same R (4 * k + 1) 22 && same R (4 * k + 2) (4 * packRow g k 62 + 3) &&
      allBelow 63 fun j ↦
        let p := packRow g k j
        let acc := if j = 0 then refCell g.wires (w.getD 63 .zero) else 4 * (p - 1) + 3
        same R (4 * p) (refCell g.wires .three) && same R (4 * p + 1) (refCell g.wires (w.getD (62 - j) .zero)) &&
          same R (4 * p + 2) acc && 4 * p + 3 < cellCount

/-- **The wiring's check**: `σ`'s cycles certified (`cycleCert`, `certOk`), and the anchors, the gadget rows, the
equalities and the packing on the cycles the soundness argument reads. -/
def wireCheck (sigma : Array Nat) (g : Gb) (pub : List (List Src)) : Bool :=
  let (R, D) := cycleCert sigma
  certOk sigma R D && anchorsOk R && rowsOk R g && equalOk R g && packOk R g pub

/-- The gadgets' run for OpenSSL's key: the public words' bits and the state (`build key`'s first step). -/
def deployedRun (_ : Unit) : List (List Src) × Gb := (Gb.run key).run Gb.new |>.run

/-- **The evaluated check** on the circuit for OpenSSL's key: `wireCheck` on its padded wiring, its gadgets' state
and its public words' bits (the circuit `Gb.finish` of the run, `(deployed ()).1`: `deployed_eq`). -/
def deployedWireCheck (_ : Unit) : Bool :=
  let (pub, g) := deployedRun ()
  wireCheck (paddedSigma (g.finish Spec.Mldsa.Circuit.logRows pub).1) g pub

/-- The deployed circuit is `Gb.finish` of the deployed run. -/
theorem deployed_eq :
    (deployed ()).1 = ((deployedRun ()).2.finish Spec.Mldsa.Circuit.logRows (deployedRun ()).1).1 := by
  unfold deployed build deployedRun
  generalize ((Gb.run key).run Gb.new).run = x
  obtain ⟨_, _⟩ := x
  rfl

end Mldsa.Wire

end
