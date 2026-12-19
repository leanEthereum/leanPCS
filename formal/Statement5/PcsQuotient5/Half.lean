-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Transcribed from `crates/membership/quotient/src/half.rs` (`column`, `cell_at`, `label_index`, `label`, `Term`,
-- `edges`, `owner`, `peel`, `seeded`, `double_poles`, `padded_sigma`) and
-- `crates/membership/quotient/src/v5z/circuit.rs` (`HalfCircuit`, `pins`, `rows_vanishing`), v5c
-- (`docs/night/mgas.md`). The circuit is `formal/Statement`'s (`PcsQuotient.Circuit`) with the v5c anchors
-- (`circuitV5c`: anchor `k` is `(0, 0, s_k)` for every public word and the constants `0`, `1`, `3`).
import PcsQuotient.Circuit

/-!
# v5c's circuit on the half domain

The membership circuit of `formal/Statement` (`PcsQuotient.Circuit`), relabelled on the half domain
(`docs/membership/V5Z.md` §1, `V5.md` §1) and its rows from `usedRows` on made **padding rows**.

**Labels** (`halfLabel`). Of `n = 2^m` cells, cell `c` sits at position `c >> 1` of the column `ũ` (`c` even) or
`ṽ` by its role (`column`: `ũ` for `X, V`, `ṽ` for `Y, C`) over `T' = span(β₀ … β_{m−2})`; its label is
`point(c >> 1) + column(c) γ`, `γ = β_{m−1}`, a bijection of the cells onto `span(β₀ … β_{m−1})` (`labelIndex`).
Row `r`'s cells `X, Y, C, V` (`4r … 4r + 3`) are `ũ(y)`, `ṽ(y)`, `ṽ(y + 1)`, `ũ(y + 1)` at `y = point(2r)`; the
copy slot at `y` pairs `ũ(y)` with `ṽ(y + 1)`, a row's `X` and `C` at its own point.

**Padding rows** (`paddedSigma`): every cell of a row from `usedRows` on is taken out of its cycle and made a
fixed point of the wiring, the other cells keeping their order.

**The pole condition** (`peel`, `docs/membership/V5Z_POLES.md`): the errors' part `B(α)` of `Σ_{T'} h` has one term
a row's gate (owning the edges `c → σ c` of its `X` and `C` cells) and one a pin (owning its `V` cell's edge,
`pinnedCell`). The
lemma resolves a term when, at some cell, exactly one unresolved term owns one of the cell's two edges (in and
out); `peel` applies it until nothing changes, in the Rust's order, and `Peeling.complete` says every term is
resolved: then `B ≡ 0` forces every gate and pin error to zero. `seeded` states the same condition by cycles
(`V5Z_POLES.md` §3). These are the evaluated forms; the proof that `complete` gives the pole condition is WP-J2's,
its deployed instance WP-K2's.
-/

namespace PcsQuotient5

open LeanVM.Parameters PcsQuotient PcsQuotient.Domain

/-! ### Labels -/

/-- **`column`** (`half.rs`): `0` (`ũ`) for roles `X, V`, `1` (`ṽ`) for roles `Y, C`: `(cell ^ (cell >> 1)) & 1`. -/
def column (cell : ℕ) : ℕ := (cell ^^^ (cell >>> 1)) &&& 1

/-- **`cell_at`** (`half.rs`): the cell at position `position` of column `column` (the inverse of `labelIndex`):
row `position >> 1`, role `X, Y` at an even position (`ũ`, `ṽ`), `V, C` at an odd one. -/
def cellAt (position column : ℕ) : ℕ := 2 * position + (column ^^^ (position &&& 1))

/-- **`label_index`** (`half.rs`): the index of cell `cell`'s label among `cells = 2^m` cells,
`(cell >> 1) | column(cell) · 2^(m−1)`. -/
def labelIndex (cell cells : ℕ) : ℕ := cell / 2 + column cell * (cells / 2)

/-- **`label`** (`half.rs`): cell `cell`'s label, `point(cell >> 1)`, plus `γ = β_{m−1}` for a `ṽ`-cell. -/
def halfLabel (cell cells : ℕ) : K := point (labelIndex cell cells)

/-! ### The error terms and the edges they own -/

/-- **`Term`** (`half.rs`): an error term of `B`, row `r`'s gate or anchor `k`'s pin. -/
inductive Term where
  | gate (r : ℕ)
  | pin (k : ℕ)
  deriving DecidableEq, Repr

/-- **`pinned_cell`** (`circuit.rs`): the cell the verifier pins for anchor `k`, its `V` cell (a fixed point of the
wiring; the anchor's gate `V = C` carries the pin to `anchorCell k = 4k + 2`, its `C` cell). -/
def pinnedCell (k : ℕ) : ℕ := 4 * k + 3

/-- **`edges`** (`half.rs`): the cells whose edges `c → σ c` a term owns, a row's `X` and `C` cells (the copy slot
at its point), a pin's cell (`pinnedCell k`). -/
def Term.edges : Term → List ℕ
  | .gate r => [4 * r, 4 * r + 2]
  | .pin k => [pinnedCell k]

/-- **`owner`** (`half.rs`): the term owning the edge out of `cell`, if any. -/
def owner (cell : ℕ) : Option Term :=
  if cell % 4 = 0 ∨ cell % 4 = 2 then some (.gate (cell / 4))
  else if cell % 4 = 3 ∧ cell / 4 < publicRows then some (.pin (cell / 4))
  else none

/-- The term's index among `rows + publicRows` (`term_id`, `half.rs`). -/
def Term.id (rows : ℕ) : Term → ℕ
  | .gate r => r
  | .pin k => rows + k

/-- The term of an index (`term_id`'s inverse). -/
def Term.ofId (rows t : ℕ) : Term := if t < rows then .gate t else .pin (t - rows)

/-- The predecessors of a permutation given as successors. -/
def predOf (sigma : Array ℕ) : Array ℕ := Id.run do
  let mut pred := Array.replicate sigma.size 0
  for c in [0:sigma.size] do
    pred := pred.set! (sigma.getD c 0) c
  return pred

/-! ### The peeling (`peel`, `half.rs`) -/

/-- **What `peel` found** (`Peeling`, `half.rs`). -/
structure Peeling where
  /-- The error terms: one gate a row and one a pin. -/
  terms : ℕ
  /-- The terms the lemma forces to zero. -/
  resolved : ℕ
  /-- Of those, the ones forced at a double pole (a cell whose two edges the term owns). -/
  atDoublePoles : ℕ
  deriving DecidableEq, Repr

/-- **`complete`** (`half.rs`): `B ≡ 0` forces every error to zero by the lemma. -/
def Peeling.complete (p : Peeling) : Bool := p.resolved == p.terms

/-- **`peel`** (`half.rs`): the lemma applied until nothing changes, on the wiring `sigma` (cell `4r + role`). The
cells are examined from a stack holding `0, 1, …` (popped in that order); a cell whose edges (from its predecessor,
to its successor) have exactly one owner not yet resolved resolves it (a double pole when both edges are that
owner's), and resolving a term pushes the ends of its edges. Each pop either resolves a term (pushing at most four
cells) or not, so `cells + 4 · terms` steps suffice. -/
def peel (sigma : Array ℕ) : Peeling := Id.run do
  let cells := sigma.size
  let rows := cells / 4
  let terms := rows + publicRows
  let pred := predOf sigma
  let ownerId (c : ℕ) : Option ℕ := (owner c).map (Term.id rows)
  let mut resolved : Array Bool := Array.replicate terms false
  let mut count := 0
  let mut doubles := 0
  let mut work : Array ℕ := (Array.range cells).reverse
  for _ in [0:cells + 4 * terms + 1] do
    match work.back? with
    | none => break
    | some c =>
      work := work.pop
      let openOwner (o : Option ℕ) : Option ℕ := o.filter fun t ↦ !resolved.getD t true
      let a := openOwner (ownerId (pred.getD c 0))
      let b := openOwner (ownerId c)
      let pick : Option (ℕ × Bool) := match a, b with
        | some a, some b => if a = b then some (a, true) else none
        | none, none => none
        | some t, none => some (t, false)
        | none, some t => some (t, false)
      match pick with
      | none => pure ()
      | some (t, double) =>
        if double then doubles := doubles + 1
        resolved := resolved.set! t true
        count := count + 1
        for e in (Term.ofId rows t).edges do
          work := (work.push e).push (sigma.getD e 0)
  return ⟨terms, count, doubles⟩

/-- **`seeded`** (`half.rs`): the same condition by cycles. Each term is joined to the cycles of the edges it
owns; a component is seeded if one of its cycles has an edge no term owns, or a cell whose two edges one term
owns. The number of terms in unseeded components (zero exactly when `peel` is complete). -/
def seeded (sigma : Array ℕ) : ℕ := Id.run do
  let cells := sigma.size
  let rows := cells / 4
  let terms := rows + publicRows
  let ownerId (c : ℕ) : Option ℕ := (owner c).map (Term.id rows)
  -- The cycles, named by their least cell.
  let none_ := cells
  let mut cycle : Array ℕ := Array.replicate cells none_
  for start in [0:cells] do
    let mut at_ := start
    for _ in [0:cells + 1] do
      if cycle.getD at_ 0 ≠ none_ then break
      cycle := cycle.set! at_ start
      at_ := sigma.getD at_ 0
  -- Union–find on the cycles (nodes `0 … cells − 1`) and the terms (`cells + t`), by path halving.
  let mut parent : Array ℕ := Array.range (cells + terms)
  let find (parent : Array ℕ) (x : ℕ) : ℕ × Array ℕ := Id.run do
    let mut p := parent
    let mut x := x
    for _ in [0:cells + terms + 1] do
      let px := p.getD x x
      if px = x then break
      let up := p.getD px px
      p := p.set! x up
      x := up
    return (x, p)
  for c in [0:cells] do
    match ownerId c with
    | none => pure ()
    | some t =>
      let (a, p) := find parent (cycle.getD c 0)
      let (b, p) := find p (cells + t)
      parent := p.set! a b
  let mut seed : Array Bool := Array.replicate (cells + terms) false
  for c in [0:cells] do
    let s := sigma.getD c 0
    let unowned := (ownerId c).isNone
    let doubled := (ownerId c).isSome && ownerId c == ownerId s
    if unowned || doubled then
      let (root, p) := find parent (cycle.getD c 0)
      parent := p
      seed := seed.set! root true
  let mut count := 0
  for t in [0:terms] do
    let (root, p) := find parent (cells + t)
    parent := p
    if !seed.getD root false then count := count + 1
  return count

/-- **`double_poles`** (`half.rs`): the cells whose two edges (in and out) one term owns. -/
def doublePoles (sigma : Array ℕ) : ℕ :=
  let pred := predOf sigma
  (List.range sigma.size).countP fun c ↦ (owner c).isSome && owner c == owner (pred.getD c 0)

/-- **`padded_sigma`** (`half.rs`): the wiring with every cell of a row from `usedRows` on taken out of its cycle
(its predecessor sent to its successor) and made a fixed point. -/
def paddedSigma (c : Circuit) : Array ℕ := Id.run do
  let mut sigma := c.sigma
  let mut pred := predOf c.sigma
  for cell in [4 * c.usedRows:sigma.size] do
    let p := pred.getD cell cell
    let s := sigma.getD cell cell
    sigma := sigma.set! p s
    pred := pred.set! s p
    sigma := sigma.set! cell cell
    pred := pred.set! cell cell
  return sigma

/-! ### The v5c anchors -/

/-- **The v5c circuit** (`finish`, `circuit.rs`, v5c): `c` with every anchor row (`k < publicRows`) the row
`(0, 0, s_k)`, the constants `1` and `3` no longer read as `Y` too (the old anchors `(0, 1, 1)`, `(0, 3, 3)`), the
wiring rebuilt from the rows. The pinned cell is the anchor's `V` cell (`pinnedCell`), a fixed point of the wiring. -/
def circuitV5c (c : Circuit) : Circuit :=
  let rows := Array.ofFn (n := c.rows.size) fun r ↦
    let row := c.rows.getD r.val idle
    if r.val < publicRows then ⟨.zero, .zero, row.c⟩ else row
  { c with rows := rows, sigma := wiring c.logRows rows }

/-- **The membership circuit, v5c** on `2^logRows` rows (`membership`, `circuit.rs`). -/
def membership5 (logRows : ℕ) : Circuit := circuitV5c (membership logRows)

/-! ### The circuit as v5c sees it (`HalfCircuit`, `v5z/circuit.rs`) -/

/-- **`HalfCircuit`** (`v5z/circuit.rs`): a circuit's size, the rows its gates use, and its wiring with every row
from `usedRows` on a padding row; `circuit` keeps the rest (rows, inputs) for the cells. -/
structure HalfCircuit where
  circuit : Circuit
  sigma : Array ℕ

/-- `HalfCircuit::of`. -/
def HalfCircuit.of (c : Circuit) : HalfCircuit := ⟨c, paddedSigma c⟩

/-- `log_rows`. -/
def HalfCircuit.logRows (c : HalfCircuit) : ℕ := c.circuit.logRows

/-- `used_rows`. -/
def HalfCircuit.usedRows (c : HalfCircuit) : ℕ := c.circuit.usedRows

/-- The padding rows' number, `2^logRows − usedRows`. -/
def HalfCircuit.padRows (c : HalfCircuit) : ℕ := 2 ^ c.logRows - c.usedRows

/-- **`pole_condition_holds`** (`v5z/circuit.rs`): `peel` resolves every term; `Index::new` asserts it. -/
def HalfCircuit.poleConditionHolds (c : HalfCircuit) : Bool := (peel c.sigma).complete

/-! ### The pins and the rows' polynomial (`v5z/circuit.rs`) -/

/-- **`pins`** (`v5z/circuit.rs`): the pins' points `p_k = label(pinnedCell k) = point(2k + 1)`, `k < 11`. -/
def pinPoints5 : List K := (List.range publicRows).map fun k ↦ point (2 * k + 1)

/-- **`pins`**: the pins' Lagrange weights `λ_k = 1 / Π_{j ≠ k} (p_k + p_j)`, so that the interpolant of values
`v_k` is `v(x) = Z_{P'}(x) Σ_k v_k λ_k / (x + p_k)`. -/
def pinWeights5 : List K :=
  (List.range publicRows).map fun k ↦
    ((List.range publicRows).foldl
      (fun acc j ↦ if j = k then acc else acc * (pinPoints5.getD k 0 + pinPoints5.getD j 0)) 1)⁻¹

/-- The pins' interpolant at `x` (`pin_interpolant`, evaluated): `Σ_k λ_k v_k Π_{j ≠ k} (x + p_j)`. -/
def pinInterpolantAt (values : ℕ → K) (x : K) : K :=
  (List.range publicRows).foldl
    (fun acc k ↦ acc + pinWeights5.getD k 0 * values k *
      (List.range publicRows).foldl (fun pr j ↦ if j = k then pr else pr * (x + pinPoints5.getD j 0)) 1) 0

/-- **`rows_vanishing`** (`v5z/circuit.rs`): `τ` with `Z_{R'} = Σ_{k ≤ h−1} τ_k w_k` vanishing on
`R' = span(β₁ … β_{h−1})`, `τ_{h−1} = 1`: unknowns `τ₀ … τ_{h−2}`, one equation a basis vector `β_j`
(`1 ≤ j ≤ h − 1`), `Σ_{k ≤ j, k < h−1} τ_k β_{j−k} = [j = h − 1]`, as `w_k(β_j) = β_{j−k}`; solved by
Gauss–Jordan elimination (`Domain.eliminate`; the system is regular, so its solution is the Rust's). -/
def rowsVanishing5 (h : ℕ) : List K :=
  let n := h - 1
  let rows : Array (Array K) := Array.ofFn (n := n) fun r ↦
    let j := r.val + 1
    Array.ofFn (n := n + 1) fun k ↦
      if k.val < n then (if k.val ≤ j then betaAt (j - k.val) else 0)
      else if j + 1 ≥ h then betaAt (j + 1 - h) else 0
  let reduced := (List.range n).foldl (eliminate n) rows
  (List.range n).map (fun k ↦ (reduced.getD k #[]).getD n 0) ++ [1]

/-- `Σ_k τ_k w_k(x)` (`eval_linearized`). -/
def evalLinearized (tau : List K) (x : K) : K :=
  ((chain x tau.length).zip tau).foldl (fun acc (w, t) ↦ acc + t * w) 0

end PcsQuotient5


namespace PcsQuotient5

open PcsQuotient

/-- **The deployed pole condition, as an evaluated check** (the fallback of `docs/LEAN_V5Z_PLAN.md`, WP-K2):
`peel` resolves every error term of the v5c membership circuit's padded wiring (`2^22` rows). The kernel cannot evaluate
it at `2^24` cells; `lake exe membership-p5z-check` runs it (compiled), as `membership-wiring-check` runs
`WiringCheck`. -/
def P5zChecked : Prop := (peel (paddedSigma (membership5 22))).complete = true

end PcsQuotient5
