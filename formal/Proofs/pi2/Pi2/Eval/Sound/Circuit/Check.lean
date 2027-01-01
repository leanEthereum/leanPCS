module

public import Pi2.Eval.Sound.Algebra
public import Pi2.Eval.Sound.Cells
public import Pi2.Eval.Sound.Rel
public import LeanPCS.Spec.Pi2.Verifier
public import LeanPCS.Spec.Pi2.VerifierSpec

/-!
# `Pi2.Sound.Circuit.Check`: the definitions of the evaluated checks

The definitions of `Pi2.Sound.Circuit.Check` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Sound.Circuit.Check`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Sound

open Spec.Field Spec.Pi2 Pi2.Circuit

open LeanPCS.Spec.Pi2.Compile (noneV Trace)

/-- What `adapt` makes of a role's formula. -/
def adaptFormula : Layout.Formula → Formula
  | .forward => default
  | .expr p => exprFormula p
  | .port limbs => portFormula limbs

/-- Role `k`'s formula in a block's region. -/
def roleOf (L : Layout.Circuit) (b : Layout.Block) (k : Nat) : Layout.Formula :=
  (L.regions.getD b.region default).roles.getD k .forward

/-- **The blocks are pairwise disjoint.** -/
def blocksOk (L : Layout.Circuit) : Bool :=
  L.blocks.all fun b ↦ L.blocks.all fun b' ↦
    b == b' || decide (b.row + 2 ^ b.logRows ≤ b'.row) || decide (b'.row + 2 ^ b'.logRows ≤ b.row)

/-- **The pairs are the blocks' non-forward roles**, with their formulas. -/
def pairsOk (L : Layout.Circuit) (C : Circuit) : Bool :=
  (C.pairs.toList.all fun p ↦ L.blocks.any fun b ↦ b.row == p.firstRow && b.logRows == p.logRows &&
    roleOf L b p.role != .forward && C.formulas.getD p.formula default == adaptFormula (roleOf L b p.role)) &&
  L.blocks.all fun b ↦ (List.range (2 ^ L.logWidth)).all fun k ↦ roleOf L b k == .forward ||
    C.pairs.toList.any fun p ↦ p.firstRow == b.row && p.logRows == b.logRows && p.role == k

/-- A pair's shape (`Pi2.Piop.PairShape`'s first three fields). -/
def pairShapeOk (C : Circuit) (p : Pair) : Bool :=
  p.firstRow % 2 ^ p.logRows == 0 && decide (p.firstRow + 2 ^ p.logRows ≤ 2 ^ (C.logN - C.logRow)) &&
    decide (p.role < 2 ^ C.logRow)

/-- Two pairs share no position. -/
def pairsApart (p p' : Pair) : Bool :=
  p.role != p'.role || decide (p.firstRow + 2 ^ p.logRows ≤ p'.firstRow) ||
    decide (p'.firstRow + 2 ^ p'.logRows ≤ p.firstRow)

/-- **The PIOP circuit's shape and sizes** (`Pi2.Piop.Shape`, `Facts`' bounds). -/
def shapeOk (C : Circuit) : Bool :=
  decide (16 ≤ C.logN) && decide (C.logN ≤ 24) && decide (C.logRow ≤ 5) && C.kappa.isEmpty &&
    C.pairs.toList.all (pairShapeOk C) &&
    (List.range C.pairs.size).all (fun i ↦ (Piop.formulaAt C i).cells.all (· < 2 ^ C.logRow)) &&
    (List.range C.pairs.size).all (fun i ↦ (List.range C.pairs.size).all fun i' ↦
      i == i' || pairsApart (C.pairs.getD i default) (C.pairs.getD i' default)) &&
    decide (pubJ C ≤ 2 ^ 24) && decide (1 ≤ C.maxGamma) && decide (C.maxGamma ≤ 2 ^ 10) &&
    (VerifierSpec.of C).groups.all fun g ↦ g.formula.cells.all (· < 2 ^ C.logRow)

/-- `σ`'s inverse on its image (a certificate: how it is computed does not matter). -/
def sigmaInv (L : Layout.Circuit) : Array Nat := Id.run do
  let n := 2 ^ L.logN
  let mut inv := Array.replicate (n + L.ports.length) noneV
  for i in [0:n] do inv := inv.set! (L.sigma.getD i 0) i
  return inv

/-- **`σ` is injective, into the positions and the ports' tags, each tag pushed to.** -/
def sigmaOk (L : Layout.Circuit) : Bool :=
  let n := 2 ^ L.logN
  let inv := sigmaInv L
  allFrom (fun i ↦ decide (L.sigma.getD i 0 < n + L.ports.length) && inv.getD (L.sigma.getD i 0) noneV == i) 0 n &&
    allFrom (fun j ↦ decide (inv.getD (n + j) noneV < n) && L.sigma.getD (inv.getD (n + j) noneV) 0 == n + j) 0
      L.ports.length

/-- The sources whose ports the circuit part reads. -/
def namedSources : List Layout.Source := [.statement, .claimHash 0, .claimHash 1, .claimHash 2]

/-- **Each port is a hole of its row's first cells, `σ` sends it to its tag; the named ports are found.** -/
def portsOk (L : Layout.Circuit) : Bool :=
  (L.ports.zipIdx.all fun (pt, J) ↦ decide (pt.position < 2 ^ L.logN) &&
    Lay.formulaAt L pt.position == .port (List.range pt.source.limbs) &&
    L.sigma.getD pt.position 0 == 2 ^ L.logN + J) &&
  namedSources.all fun src ↦ decide (portOf L src < L.ports.length) &&
      (L.ports.getD (portOf L src) default).source == src

/-- A value sits at its place, a position. -/
def placedOk (L : Layout.Circuit) (F : Flow) (u : Nat) : Bool :=
  decide (placeOf F u < 2 ^ L.logN) && F.cellAt (placeOf F u) == u && u != noneV

/-- **Each value the stream is read from sits at its place.** -/
def streamOk (L : Layout.Circuit) (F : Flow) (tr : Trace) : Bool :=
  let owner := freeOwner tr
  (List.range tr.hashed.size).all fun i ↦
    if tr.hashed.getD i false then (List.range 8).all fun j ↦ placedOk L F (tr.bitSelf.getD (8 * i + j) 0)
    else
      let id := owner.getD i noneV
      match tr.nodes.getD id default with
      | .input o _ => placedOk L F ((limbsOf tr id).getD (2 - (i - o) / 8) 0)
      | _ => true

/-- **The layout's checks** for a fold, on the recorded graph, the compiler's layout `L`, its run's flow and trace. -/
def layoutCheck (fold : Fold) (graph : Spec.Record.Graph) (L : Layout.Circuit) (F : Flow) (tr : Trace) : Bool :=
  let C := adapt L
  L.logN == foldLogN fold && L.logWidth == foldLogRow fold && (VerifierSpec.of C).fold == fold &&
    C.reads == [.hash, .hash, .hash] && L.calls.isEmpty && L.hashed == [0, 1, 2] && graph.calls.length == 3 &&
    L.kappa.all (·.2 == 0) && blocksOk L && pairsOk L C && shapeOk C && sigmaOk L && portsOk L && streamOk L F tr

end Pi2.Sound

end
