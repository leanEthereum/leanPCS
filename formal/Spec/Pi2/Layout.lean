module

public import Spec.Pi2.Circuit

/-!
# π2: the compiler's circuit

`crates/leanvm/rec/src/circuit/spec.rs`: π2's circuit as the circuit compiler writes it, before `pi2::adapt` makes
the PIOP's `Circuit` of it. `N = 2^logN` positions `i = W·y + k` (row `y`, role `k < W = 2^logWidth`). Every position
pulls its word `w_i` and pushes `P_i = F_i + κ_i` to `σ_i`: `F_i` is the formula of `i`'s role in the region of the
block holding its row (a row in no block forwards). A `Port` role is a hole: it pushes `Σ_l γ^l · cells[limbs[l]]` to
the outside tag `N + J` of its port `J`, whose limbs the public inputs give (`Source`). `σ` is injective, its image
every non-hole position and the ports' tags.
-/

@[expose] public section

namespace Spec.Pi2.Layout

open LeanVM.Parameters

/-- A polynomial of degree at most 2 in a row's cells, coefficients in `K` (`Poly`). -/
structure Poly where
  /-- `(cell, coefficient)`. -/
  linear : List (Nat × K)
  /-- `(cell a, cell b, coefficient)`, `a ≤ b`. -/
  quadratic : List (Nat × Nat × K)
  constant : K
  deriving Inhabited, DecidableEq

/-- `p` on a row's cells (`Poly::eval`, over `K`). -/
def Poly.eval (p : Poly) (cells : Nat → K) : K :=
  p.quadratic.foldl (fun acc (a, b, k) ↦ acc + k * (cells a * cells b))
    (p.linear.foldl (fun acc (c, k) ↦ acc + k * cells c) p.constant)

/-- The cells a polynomial reads (`Poly::reads`). -/
def Poly.reads (p : Poly) : List Nat :=
  p.linear.map (·.1) ++ p.quadratic.flatMap fun (a, b, _) ↦ [a, b]

/-- What a role pushes (`Formula`). -/
inductive Formula where
  /-- Its own pull. -/
  | forward
  /-- A polynomial of degree at most 2 in the row's cells. -/
  | expr (p : Poly)
  /-- `Σ_l γ^l · cells[limbs[l]]`, to its port's outside tag; the position is a hole. -/
  | port (limbs : List Nat)
  deriving Inhabited, DecidableEq

/-- The cells a formula reads (`Formula::reads`; a forward reads none). -/
def Formula.reads : Formula → List Nat
  | .forward => []
  | .expr p => p.reads
  | .port limbs => limbs

/-- A row type: the formula of each of its `W` roles (`Region`). -/
structure Region where
  name : String
  roles : List Formula
  deriving Inhabited, DecidableEq

/-- `2^logRows` rows of one region from row `row`, a multiple of `2^logRows` (`Block`). -/
structure Block where
  row : Nat
  logRows : Nat
  region : Nat
  deriving Inhabited, DecidableEq

/-- Where a port's limbs come from in the public inputs (`Source`). -/
inductive Source where
  /-- The statement's four 64-bit words, big-endian. -/
  | statement
  /-- Root `i`'s 40 bytes as five big-endian words, limb `l` its bytes `32 − 8l .. 40 − 8l`. -/
  | root (i : Nat)
  /-- Element `i`: its limbs `c0, c1, c2`. -/
  | element (i : Nat)
  /-- `h40("leanPCS-claim", claim)` of the `i`-th hashed claim of π1: five big-endian words, limb `l` its bytes
  `8l .. 8l + 8`. -/
  | claimHash (i : Nat)
  /-- A check of π1's verifier: three zero limbs. -/
  | zero
  /-- Padding of the zero checks to a power of two: three zero limbs. -/
  | pad
  deriving Inhabited, DecidableEq

/-- A source's limbs (`Source::limbs`). -/
def Source.limbs : Source → Nat
  | .statement => 4
  | .root _ => 5
  | .claimHash _ => 5
  | .element _ | .zero | .pad => 3

/-- A port: a hole whose push goes to the outside tag `N + J` of its index `J` (`Port`). -/
structure Port where
  position : Nat
  source : Source
  deriving Inhabited, DecidableEq

/-- A 32-byte word of one of π1's claims (`CallWord`). -/
inductive CallWord where
  | const (bytes : Bytes)
  /-- Root `i`'s first 32 bytes. -/
  | root (i : Nat)
  /-- Root `i`'s tail word: its last 8 bytes on top, zeros below. -/
  | rootTail (i : Nat)
  /-- An element's word: `c2, c1, c0` big-endian in bytes `8 .. 32`. -/
  | element (i : Nat)
  /-- Coordinate `coordinate` of `pair_point` of element `element`, as an element's word. -/
  | pair (element coordinate : Nat)
  deriving Inhabited, DecidableEq

/-- **The compiler's circuit** (`spec::Circuit`): the layout, the setup columns, the public side. -/
structure Circuit where
  logN : Nat
  logWidth : Nat
  regions : List Region
  /-- Aligned and disjoint; rows in none forward. -/
  blocks : List Block
  /-- The push's tag index, a position `< N` or `N + J`. -/
  sigma : Array Nat
  /-- `κ ≠ 0` at these positions (increasing), expression slots only. -/
  kappa : List (Nat × K)
  /-- Port `J` pushes to `N + J`; in block order. -/
  ports : List Port
  /-- π1's claims the contract encodes (those not hashed), in call order. -/
  calls : List (List CallWord)
  /-- π1's claims (indices, increasing) whose hashes the circuit computes. -/
  hashed : List Nat
  /-- The elements that are narrow challenges, increasing. -/
  narrow : List Nat
  deriving Inhabited

end Spec.Pi2.Layout

namespace Spec.Pi2

open LeanVM.Parameters

/-! ## The PIOP's circuit of the compiler's (`pi2::adapt`) -/

/-- The fingerprint of a port's limbs on the cells `limbs` (`adapt::port_formula`): three limbs as
`L_0 + Y L_1 + Y² L_2`; four as `(L_0 + Y L_1) + γ (L_2 + Y L_3)`; five as
`(L_0 + Y L_1 + Y² L_2) + γ (L_3 + Y L_4)`. -/
def portFormula (limbs : List Nat) : Formula :=
  let coeffs : List Coeff := match limbs.length with
    | 3 => [Coeff.one, Coeff.e yE, Coeff.e (yE * yE)]
    | 4 => [Coeff.one, Coeff.e yE, Coeff.gammaPow 1, ⟨yE, 1⟩]
    | _ => [Coeff.one, Coeff.e yE, Coeff.e (yE * yE), Coeff.gammaPow 1, ⟨yE, 1⟩]
  Formula.linear ⟨coeffs.zip limbs, none⟩

/-- A polynomial as a formula (`adapt::expr`). -/
def exprFormula (p : Layout.Poly) : Formula :=
  ⟨⟨p.linear.map (fun (c, k) ↦ (Coeff.k k, c)), if p.constant == 0 then none else some (Coeff.k p.constant)⟩,
    p.quadratic.map fun (a, b, k) ↦ (Coeff.k k, Lin.cell a, Lin.cell b)⟩

namespace Layout

/-- How many roots and elements the public inputs hold: one past the largest index the ports and calls name
(`adapt::public_counts`). -/
def Circuit.publicCounts (c : Circuit) : Nat × Nat :=
  let fromPorts := c.ports.map fun p ↦ match p.source with
    | .root i => (i + 1, 0)
    | .element i => (0, i + 1)
    | _ => (0, 0)
  let fromCalls := c.calls.flatten.map fun w ↦ match w with
    | .root i | .rootTail i => (i + 1, 0)
    | .element i | .pair i _ => (0, i + 1)
    | .const _ => (0, 0)
  (fromPorts ++ fromCalls).foldl (fun (r, e) (r', e') ↦ (max r r', max e e')) (0, 0)

/-- The index of `f` in `formulas`, appending it if new. -/
def internFormula (formulas : Array Pi2.Formula) (f : Pi2.Formula) : Array Pi2.Formula × Nat :=
  match formulas.toList.idxOf? f with
  | some i => (formulas, i)
  | none => (formulas.push f, formulas.size)

/-- The formulas and pairs, block by block, role by role, forwards skipped. -/
def Circuit.pairsAndFormulas (c : Circuit) : Array Pi2.Formula × Array Pi2.Pair :=
  c.blocks.foldl (fun (formulas, pairs) block ↦
    let roles := (c.regions.getD block.region default).roles
    roles.zipIdx.foldl (fun (formulas, pairs) (f, k) ↦
      match f with
      | .forward => (formulas, pairs)
      | .expr p =>
        let (formulas, i) := internFormula formulas (exprFormula p)
        (formulas, pairs.push ⟨block.row, block.logRows, k, i, true⟩)
      | .port limbs =>
        let (formulas, i) := internFormula formulas (portFormula limbs)
        (formulas, pairs.push ⟨block.row, block.logRows, k, i, false⟩)) (formulas, pairs)) (#[], #[])

/-- A port's value on the public scalars (`adapt`'s public terms): the statement's words `0 .. 4`, the claim hashes'
five words from `4`, then each root's two scalars, then each element. -/
def Circuit.portValue (c : Circuit) (roots : Nat) (source : Source) : Pi2.Lin :=
  let hashes := c.hashed.length
  let rootAt := fun i ↦ 4 + 5 * hashes + 2 * i
  let elementAt := fun i ↦ 4 + 5 * hashes + 2 * roots + i
  let hashAt := fun i ↦ 4 + 5 * i
  let terms : List (Coeff × Nat) := match source with
    | .statement => [(Coeff.one, 0), (Coeff.e yE, 1), (Coeff.gammaPow 1, 2), (⟨yE, 1⟩, 3)]
    | .root i => [(Coeff.one, rootAt i + 1), (Coeff.gammaPow 1, rootAt i)]
    | .claimHash i => [(Coeff.one, hashAt i), (Coeff.e yE, hashAt i + 1), (Coeff.e (yE * yE), hashAt i + 2),
        (Coeff.gammaPow 1, hashAt i + 3), (⟨yE, 1⟩, hashAt i + 4)]
    | .element i => [(Coeff.one, elementAt i)]
    | .zero | .pad => []
  ⟨terms, none⟩

end Layout

/-- **The PIOP's circuit** of the compiler's (`adapt::adapt`): every non-forward (block, role) a pair (a port's
pull-less), formulas interned in first appearance; the reads: the hashed claims' hashes, the roots, the elements
(narrow ones as such); a public term a port, tag `N + J`; `σ`'s and `κ`'s hashes, and `σ`. -/
def adapt (c : Layout.Circuit) : Circuit :=
  let n := 2 ^ c.logN
  let (formulas, pairs) := c.pairsAndFormulas
  let (roots, elements) := c.publicCounts
  let reads := List.replicate c.hashed.length Read.hash ++ List.replicate roots Read.root ++
    (List.range elements).map fun e ↦ if c.narrow.contains e then Read.narrow else Read.scalar
  let kappa := c.kappa.filter (·.2 != 0)
  { logN := c.logN, logRow := c.logWidth, formulas, pairs, reads
    publicTerms := c.ports.zipIdx.map fun (p, j) ↦ ⟨n + j, c.portValue roots p.source⟩
    kappa
    sigmaHash := sigmaHashOf c.sigma
    kappaHash := kappaHashOf n kappa
    sigma := c.sigma }

end Spec.Pi2

end
