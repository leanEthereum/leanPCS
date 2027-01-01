module

public import VerifierCircuit.Proof.SizesUBase

/-! # The readings of the stacked claims and the placements of a range

A point of the circuit has the largest length of the range. It reads as the point of the class followed by zeros
(`PointReads`), and a weight of the circuit reads as the stock weight of the class at such points (`WeightReadsU`).

The placements of the circuit read as the stock placements of the class (`PlacementsReads`). A fixed place holds the
bits of its index. A grouped place splits its index into the candidate of its group, the bits of its window and its
carry. The stacking reads as the stock placements by the powers of its blocks (`StackingBlocks`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement Layout BusLayout busLayout gpow)

attribute [local instance] lexOrd

/-- `point` reads as `y` followed by zeros. -/
def PointReads (w : Word → UInt64) (point : List Val) (y : List E) : Prop :=
  y.length ≤ point.length ∧ point.map (eval w) = y ++ List.replicate (point.length - y.length) 0

/-- A weight of the circuit reads as the stock weight `g` at each point that reads as a point of `n` coordinates
followed by zeros. -/
def WeightReadsU (w : Word → UInt64) (n : Nat) (f : Weight) (g : List E → E) : Prop :=
  ∀ xs y, PointReads w xs y → y.length = n → Reads w (f xs) (fun v => eval w v = g y)

/-- A weight of the circuit reads as the stock weight `g` at each point of `N` coordinates that reads as a point of `n`
coordinates followed by zeros. -/
def WeightReadsAtU (w : Word → UInt64) (N n : Nat) (f : Weight) (g : List E → E) : Prop :=
  ∀ xs y, PointReads w xs y → y.length = n → xs.length = N → Reads w (f xs) (fun v => eval w v = g y)

/-- A stacked claim of the circuit reads as a stock stacked claim of a stack of `n` variables. -/
def StackReadsU (w : Word → UInt64) (n : Nat) (c : StackClaim) (d : LeanVM.Protocol.Verifier.StackClaim) : Prop :=
  WeightReadsU w n c.1 d.1 ∧ eval w c.2 = d.2

/-- A column claim of the circuit reads as a stock column claim: the same column and value, and its point followed by
zeros. -/
def ClaimReads (w : Word → UInt64) (c : ColumnClaim) (d : LeanVM.Protocol.Verifier.ColumnClaim) : Prop :=
  c.column = d.column ∧ PointReads w c.point d.point ∧ eval w c.value = d.value

/-- The stock bus layout of side `side` (push, pull, count) of the class `l`, as the stock verifier builds it. -/
def stockSide (l : Layout) (side : Nat) : BusLayout :=
  let framework := [0, 1, l.logMemory, l.logBytecode]
  match side with
  | 0 => busLayout framework l.push
  | 1 => busLayout framework l.pull
  | _ => busLayout [] l.count

/-- A block of the stacking reads as a stock placement: the value of its kappa as the size of the placement and its
power as `x^index`. -/
def BlockReads (w : Word → UInt64) (value : Source → Nat) (block : Block) (p : Placement) : Prop :=
  value block.kappa = p.variableCount ∧ eval w block.power = gpow p.index

/-- A place reads as a stock placement. A fixed place holds the bits of the index. A grouped place holds the candidate
`U` of its group under its carry, the bits `W` of its window, and `index = U + W 2^size` with `U` a multiple of
`2^(size + width)`. -/
def PlaceReads (w : Word → UInt64) (value : Source → Nat) (groups : List Group) : Place → Placement → Prop
  | .fixed bits kappa, p => value kappa = p.variableCount ∧
    bits.map (eval w) = LeanVM.Protocol.Verifier.selectorPoint p.index bits.length
  | .grouped g kappa window carry, p => value kappa = p.variableCount ∧
    ∃ (group : Group) (c : Fin 2) (U W : Nat), groups[g]? = some group ∧ group.high[c] ≠ [] ∧
      eval w carry = (if c = 1 then 1 else 0) ∧
      group.high[c].map (eval w) = LeanVM.Protocol.Verifier.selectorPoint U group.high[c].length ∧
      window.map (eval w) = LeanVM.Protocol.Verifier.selectorPoint W window.length ∧ W < 2 ^ window.length ∧
      value group.kappa + group.width = p.variableCount + window.length ∧
      2 ^ (p.variableCount + window.length) ∣ U ∧ p.index = U + W * 2 ^ p.variableCount

/-- The placements read as the stock placements of the class `l`, whose kappa of each source is `value`. The pull side
has the places of the push side. The push selectors that the placements keep read as the selectors of the stock push
side at their point. -/
structure PlacementsReads (w : Word → UInt64) (value : Source → Nat) (P : Placements) (l : Layout) : Prop where
  kappas : ∀ (source : Source) (kappa : Kappa), P.kappas[source]? = some kappa →
    OneHotReads w kappa.oneHot (value source)
  above : ∀ (source : Source) (above : List Val), P.aboveWindow[source]? = some above →
    above.map (eval w) = (List.range above.length).map fun k => if value source ≤ k then 1 else 0
  aboveLength : ∀ (source : Source) (above : List Val), P.aboveWindow[source]? = some above →
    value source ≤ above.length
  columns : List.Forall₂ (Option.Rel (PlaceReads w value P.groups[0])) P.columns l.placements
  push : List.Forall₂ (PlaceReads w value P.groups[1]) P.sides[0][0] (stockSide l 0).framework ∧
    List.Forall₂ (PlaceReads w value P.groups[1]) P.sides[0][1] (stockSide l 0).tables
  pull : P.sides[1] = P.sides[0]
  count : List.Forall₂ (PlaceReads w value P.groups[2]) P.sides[2][0] (stockSide l 2).framework ∧
    List.Forall₂ (PlaceReads w value P.groups[2]) P.sides[2][1] (stockSide l 2).tables
  pushed : ∀ point selectors, P.pushed = some (point, selectors) →
    selectors[0].map (eval w) = (stockSide l 0).framework.map (·.eqAbove (point.map (eval w))) ∧
    selectors[1].map (eval w) = (stockSide l 0).tables.map (·.eqAbove (point.map (eval w)))

/-- An open fact of `Stacking.new` and `Order.layOut`. A satisfying assignment reads the stacking as the stock
placements of the class `l`, whose kappa of each source is `value`. The kappas read as their values, the block of each
column as the column's stock placement, and the blocks of the push and the count sides as the placements of the stock
bus layouts. Each stock index lies below `2^32`. -/
structure StackingBlocks (w : Word → UInt64) (value : Source → Nat) (st : Stacking) (l : Layout) : Prop where
  kappas : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
    OneHotReads w kappa.oneHot (value source) ∧
    kappa.mask.map (eval w) = (List.range kappa.oneHot.high).map (fun k => if k < value source then 1 else 0) ∧
    eval w kappa.step = gpow (2 ^ value source)
  columns : List.Forall₂ (Option.Rel (BlockReads w value)) st.columns l.placements
  push : List.Forall₂ (BlockReads w value) st.sides[0] ((stockSide l 0).framework ++ (stockSide l 0).tables)
  count : List.Forall₂ (BlockReads w value) st.sides[1] ((stockSide l 2).framework ++ (stockSide l 2).tables)
  small : (∀ (c : Nat) (p : Placement), l.placements[c]? = some (some p) → p.index < 2 ^ 32) ∧
    (∀ p ∈ (stockSide l 0).framework ++ (stockSide l 0).tables, p.index < 2 ^ 32) ∧
    ∀ p ∈ (stockSide l 2).framework ++ (stockSide l 2).tables, p.index < 2 ^ 32

/-- The kappas and the windows above of the placements read as `value`: each one-hot as its value, each step as
`x^(2^value)` and each window above as `[k ≥ value]`. -/
def KappasRead (w : Word → UInt64) (value : Source → Nat) (P : Placements) : Prop :=
  (∀ (source : Source) (kappa : Kappa), P.kappas[source]? = some kappa →
    OneHotReads w kappa.oneHot (value source) ∧ eval w kappa.step = gpow (2 ^ value source)) ∧
  ∀ (source : Source) (above : List Val), P.aboveWindow[source]? = some above →
    above.map (eval w) = (List.range above.length).map fun k => if value source ≤ k then 1 else 0

/-- Each cell of a place is bounded by `s`. -/
def PlaceBound (place : Place) (s : Builder) : Prop :=
  match place with
  | .fixed bits _ => ListBound bits s
  | .grouped _ _ window carry => ListBound window s ∧ ValBound carry s

/-- Each cell of the placements is bounded by `s`. -/
structure PlacementsBound (P : Placements) (s : Builder) : Prop where
  kappas : ∀ (source : Source) (kappa : Kappa), P.kappas[source]? = some kappa →
    OneHotBound kappa.oneHot s ∧ ListBound kappa.mask s ∧ ValBound kappa.step s
  above : ∀ (source : Source) (above : List Val), P.aboveWindow[source]? = some above → ListBound above s
  groups : ∀ groups ∈ P.groups.toList, ∀ group ∈ groups, ∀ c : Fin 2, ListBound group.high[c] s
  columns : ∀ column ∈ P.columns, ∀ place ∈ column, PlaceBound place s
  sides : ∀ side ∈ P.sides.toList, ∀ places ∈ side.toList, ∀ place ∈ places, PlaceBound place s
  pushed : ∀ point selectors, P.pushed = some (point, selectors) →
    ListBound point s ∧ ∀ values ∈ selectors.toList, ListBound values s

end VerifierCircuit.Proof
