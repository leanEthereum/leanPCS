module

public import LeanPCS.Spec.Membership.Circuit
public import LeanPCS.Spec.Membership.Domain

/-!
# Membership: the half domain

`crates/membership/quotient/src/half.rs` (`column`, `cell_at`, `label_index`, `label`, `Term`, `edges`, `owner`,
`peel`, `padded_sigma`; `label` as `cellLabel`) and `crates/membership/quotient/src/v5z/circuit.rs` (`gamma1`, `pins`, `pin_interpolant`,
`rows_vanishing`), v5c's placement.

**Labels.** Of `n = 2^m` cells, cell `c` sits at position `c >> 1` of the column `ũ` (roles `X, V`) or `ṽ` (roles
`Y, C`) over `T' = span(β₀ … β_{m−2})`; its label is `point(c >> 1) + column(c) γ`, `γ = β_{m−1}`. Row `r`'s cells
`X, Y, C, V` are `ũ(y), ṽ(y), ṽ(y + 1), ũ(y + 1)` at `y = point(2r)`: the copy slot at `y` pairs `ũ(y)` with
`ṽ(y + 1)`, a row's `X` and `C`.

**Padding rows** (`paddedSigma`): every cell of a row from `usedRows` on is taken out of its cycle and made a
fixed point of the wiring.

**The pole condition** (`peel`, `docs/membership.md` §5): the errors' part of `Σ_{T'} h` has one term a row's
gate (owning the edges `c → σ c` of its `X` and `C` cells) and one a pin (its `V` cell's edge); the lemma resolves a
term when exactly one unresolved term owns one of a cell's two edges; `Peeling.complete` says every term is
resolved. `Index::new` asserts it.
-/

@[expose] public section

namespace LeanPCS.Spec.Membership

open Spec.Field

/-! ## Labels -/

/-- `column`: `0` (`ũ`) for roles `X, V`, `1` (`ṽ`) for roles `Y, C`. -/
def column (cell : Nat) : Nat := (cell ^^^ (cell >>> 1)) &&& 1

/-- `cell_at`: the cell at position `position` of column `column`. -/
def cellAt (position column : Nat) : Nat := 2 * position + (column ^^^ (position &&& 1))

/-- `label_index`: the index of cell `cell`'s label among `cells = 2^m` cells. -/
def labelIndex (cell cells : Nat) : Nat := cell / 2 + column cell * (cells / 2)

/-- `label`: cell `cell`'s label, `point(label_index)`. -/
def cellLabel (cell cells : Nat) : K := point (labelIndex cell cells)

/-- `gamma1`: `1 + γ` for `n'` positions, `γ = point(n')`, the copy slot's `ṽ`-cell's offset. -/
def gamma1 (np : Nat) : K := point np + 1

/-! ## The pole condition -/

/-- An error term (`Term`): row `r`'s gate or anchor `k`'s pin. -/
inductive Term where
  | gate (r : Nat)
  | pin (k : Nat)
  deriving DecidableEq

/-- `edges`: the cells whose edges a term owns. -/
def Term.edges : Term → List Nat
  | .gate r => [4 * r, 4 * r + 2]
  | .pin k => [pinnedCell k]

/-- `owner`: the term owning the edge out of `cell`. -/
def owner (cell : Nat) : Option Term :=
  if cell % 4 = 0 ∨ cell % 4 = 2 then some (.gate (cell / 4))
  else if cell % 4 = 3 ∧ cell / 4 < publicRows then some (.pin (cell / 4))
  else none

/-- `term_id`. -/
def Term.id (rows : Nat) : Term → Nat
  | .gate r => r
  | .pin k => rows + k

/-- `term_id`'s inverse. -/
def Term.ofId (rows t : Nat) : Term := if t < rows then .gate t else .pin (t - rows)

/-- Each cell's predecessor on its cycle (`predecessors`). -/
def predOf (sigma : Array Nat) : Array Nat := Id.run do
  let mut pred := Array.replicate sigma.size 0
  for c in [0:sigma.size] do
    pred := pred.set! (sigma.getD c 0) c
  return pred

/-- What `peel` found (`Peeling`). -/
structure Peeling where
  terms : Nat
  resolved : Nat
  atDoublePoles : Nat
  deriving DecidableEq

/-- `complete`: every term resolved. -/
def Peeling.complete (p : Peeling) : Bool := p.resolved == p.terms

/-- **`peel`**: the lemma applied until nothing changes, from a stack holding `0, 1, …`; resolving a term pushes the
ends of its edges. Each pop resolves a term (pushing at most four cells) or not, so `cells + 4 terms` pops
suffice. -/
def peel (sigma : Array Nat) : Peeling := Id.run do
  let cells := sigma.size
  let rows := cells / 4
  let terms := rows + publicRows
  let pred := predOf sigma
  let ownerId (c : Nat) : Option Nat := (owner c).map (Term.id rows)
  let mut resolved : Array Bool := Array.replicate terms false
  let mut count := 0
  let mut doubles := 0
  let mut work : Array Nat := (Array.range cells).reverse
  for _ in [0:cells + 4 * terms + 1] do
    match work.back? with
    | none => break
    | some c =>
      work := work.pop
      let openOwner (o : Option Nat) : Option Nat := o.filter fun t ↦ !resolved.getD t true
      let pick : Option (Nat × Bool) := match openOwner (ownerId (pred.getD c 0)), openOwner (ownerId c) with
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

/-- **`padded_sigma`**: the wiring with every cell of a row from `usedRows` on taken out of its cycle (its
predecessor sent to its successor) and made a fixed point. -/
def paddedSigma (c : Circuit) : Array Nat := Id.run do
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

/-- **The wiring's digest**: the Keccak-256 of the Keccak-256 digests of its runs of `2^12` cells, each cell's
successor four little-endian bytes (the Rust's `tests/lean_data.rs`, which writes `Data.circuitDigest`). -/
def sigmaDigest (sigma : Array Nat) : Bytes :=
  let run := 2 ^ 12
  keccak256 ((List.range ((sigma.size + run - 1) / run)).flatMap fun k ↦
    keccak256 ((sigma.extract (k * run) ((k + 1) * run)).toList.flatMap fun s ↦ (beBytes 4 s).reverse))

/-- `pole_condition_holds`. -/
def poleConditionHolds (sigma : Array Nat) : Bool := (peel sigma).complete

/-! ## The pins and the rows' polynomial -/

/-- `pins`: the pins' points `p_k = point(2k + 1)`. -/
def pinPoints : List K := (List.range publicRows).map fun k ↦ point (2 * k + 1)

/-- `pins`: the Lagrange weights `λ_k = 1 / Π_{j ≠ k} (p_k + p_j)`. -/
def pinWeights : List K :=
  (List.range publicRows).map fun k ↦
    ((List.range publicRows).foldl
      (fun acc j ↦ if j = k then acc else acc * (pinPoints.getD k 0 + pinPoints.getD j 0)) 1)⁻¹

/-- The pins' interpolant of `values` at `x` (`pin_interpolant`, evaluated): `Σ_k λ_k v_k Π_{j ≠ k} (x + p_j)`. -/
def pinInterpolantAt (values : Nat → K) (x : K) : K :=
  (List.range publicRows).foldl
    (fun acc k ↦ acc + pinWeights.getD k 0 * values k *
      (List.range publicRows).foldl (fun pr j ↦ if j = k then pr else pr * (x + pinPoints.getD j 0)) 1) 0

/-- One Gauss–Jordan step on column `col` (`rows_vanishing`): the first row at or below `col` with a nonzero entry
there brought to row `col`, scaled to `1`, the column cleared in every other row. -/
def eliminate (n : Nat) (rows : Array (Array K)) (col : Nat) : Array (Array K) :=
  let at_ (r c : Nat) : K := (rows.getD r #[]).getD c 0
  match (List.range (n - col)).find? (fun d ↦ at_ (col + d) col ≠ 0) with
  | none => rows
  | some d =>
    let p := col + d
    let swapped : Array (Array K) := Array.ofFn (n := rows.size) fun r ↦
      if r.val = col then rows.getD p #[] else if r.val = p then rows.getD col #[] else rows.getD r #[]
    let pivotRow := (swapped.getD col #[]).map (· * ((swapped.getD col #[]).getD col 0)⁻¹)
    Array.ofFn (n := swapped.size) fun r ↦
      if r.val = col then pivotRow
      else
        let row := swapped.getD r #[]
        let factor := row.getD col 0
        if factor = 0 then row else Array.zipWith (fun x q ↦ x + factor * q) row pivotRow

/-- **`rows_vanishing`**: `τ` with `Z_{R'} = Σ_{k ≤ h−1} τ_k w_k` vanishing on `R' = span(β₁ … β_{h−1})`,
`τ_{h−1} = 1`: unknowns `τ₀ … τ_{h−2}`, equation `j` (`1 ≤ j ≤ h − 1`)
`Σ_{k ≤ j, k < h−1} τ_k β_{j−k} = [j = h − 1]`, by Gauss–Jordan elimination. -/
def rowsVanishing (h : Nat) : List K :=
  let n := h - 1
  let rows : Array (Array K) := Array.ofFn (n := n) fun r ↦
    let j := r.val + 1
    Array.ofFn (n := n + 1) fun k ↦
      if k.val < n then (if k.val ≤ j then betaAt (j - k.val) else 0)
      else if j + 1 ≥ h then betaAt (j + 1 - h) else 0
  let reduced := (List.range n).foldl (eliminate n) rows
  (List.range n).map (fun k ↦ (reduced.getD k #[]).getD n 0) ++ [1]

end LeanPCS.Spec.Membership

end
