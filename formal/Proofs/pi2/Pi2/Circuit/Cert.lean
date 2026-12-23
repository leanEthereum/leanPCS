module

public import Pi2.Circuit.Flow
public import Pi2.Circuit.D8Check
public import Pi2.Circuit.S32Check
public import Spec.Pi2.Compile

/-!
# π2's compiled circuit: the certificates, computed

The flow (`Flow`) and the other certificates the checks read are computed from the compiler's own run
(`Spec.Pi2.Compile.compileSteps`, then `finish`): the builder's state holds each value's producer and placements at
their creation positions, `finish`'s placement (`rowMapOf`, the same code) moves them to their final positions. Nothing
here is trusted: a certificate only matters through the checks it passes.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile Spec.Pi2.Layout

/-- The claims the compiler hashes (`compile::pi2`'s choice, `Spec.Pi2.Compile.compileLayout`'s loop). -/
def chosenHashed (rows : Rows) (pi1 : Pi1Record) : List Nat :=
  let hashed0 := pi1.hashable.filter (· < pi1.calls.length)
  ((List.range (hashed0.length + 1)).foldl (fun (acc : Option (List Nat)) d ↦
    match acc with
    | some h => some h
    | none =>
      let h := hashed0.take (hashed0.length - d)
      let f := compileHashing rows.logWidth pi1 h
      if (f.circuit.logN ≤ fitLogN && f.positionsUsed ≤ 2 ^ fitLogN) || d == hashed0.length then some h
      else none) none).getD []

/-- **The builder's state after the compiler's run and `finish`** (the junk slots' values made). -/
def finalSt (logWidth : Nat) (pi1 : Pi1Record) (hashed : List Nat) : St :=
  ((compileSteps pi1 hashed *> finish).run (emptySt logWidth)).2

/-- `finish`'s placement: each creation row's final row (the regions' rows in aligned blocks, the largest first). -/
def rowMapOf (s : St) : Array Nat := Id.run do
  let mut count : Array Nat := Array.replicate s.regions.size 0
  for r in s.rowRegion do count := count.modify r (· + 1)
  let padded := padCounts count s.regions
  let mut wanted : Array (Nat × Nat) := #[]
  for r in [0:padded.size] do
    for bit in [0:64] do
      if padded.getD r 0 / 2 ^ bit % 2 == 1 then wanted := wanted.push (bit, r)
  wanted := wanted.qsort fun a b ↦ a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut regionStarts : Array (Array (Nat × Nat)) := Array.replicate s.regions.size #[]
  let mut next := 0
  for (bit, r) in wanted do
    regionStarts := regionStarts.modify r (·.push (next, 2 ^ bit))
    next := next + 2 ^ bit
  let mut rowMap : Array Nat := Array.emptyWithCapacity s.rowRegion.size
  let mut cursor : Array (Nat × Nat) := Array.replicate s.regions.size (0, 0)
  for r in s.rowRegion do
    let (b, off) := cursor.getD r (0, 0)
    let (start, len) := (regionStarts.getD r #[]).getD b (0, 0)
    rowMap := rowMap.push (start + off)
    cursor := cursor.set! r (if off + 1 == len then (b + 1, 0) else (b, off + 1))
  return rowMap

/-- A creation position's final position. -/
def fposOf (s : St) (rowMap : Array Nat) (p : Nat) : Nat :=
  rowMap.getD (p / 2 ^ s.logWidth) 0 * 2 ^ s.logWidth + p % 2 ^ s.logWidth

/-- **The flow of a run**, at the final positions of the circuit `c` it made: the placements, the producers, the
ranks along the chains (a produced value's `k`-th forward `k + 1`, its end one more; a free value's `k`-th forward
`k`, its first the anchor) and `σ`'s inverse. -/
def flowOf (c : Layout.Circuit) (s : St) : Flow := Id.run do
  let w := 2 ^ s.logWidth
  let n := 2 ^ c.logN
  let rowMap := rowMapOf s
  let fpos := fposOf s rowMap
  let total := s.rowRegion.size * w
  let values := s.producer.size
  let kindOf := fun (p : Nat) ↦
    formulaKind (((s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward))
  let mut cell : Array Nat := Array.replicate n noneV
  let mut fwds : Array (Array Nat) := Array.replicate values #[]
  let mut slotEnd : Array Nat := Array.replicate values noneV
  for p in [0:total] do
    let v := s.cell.getD p noneV
    if v != noneV then
      cell := cell.set! (fpos p) v
      if kindOf p == 0 then fwds := fwds.modify v (·.push (fpos p))
      else if kindOf p == 1 then slotEnd := slotEnd.set! v (fpos p)
  let producer := s.producer.map fun p ↦ if p == noneV then noneV else fpos p
  let mut rank : Array Nat := Array.replicate n 0
  let mut anchor : Array Nat := Array.replicate values noneV
  for v in [0:values] do
    let chain := fwds.getD v #[]
    let free := s.producer.getD v noneV == noneV
    let base := if free then 0 else 1
    for (q, k) in chain.zipIdx do rank := rank.set! q (k + base)
    if free then anchor := anchor.set! v (chain.getD 0 noneV)
    else if slotEnd.getD v noneV != noneV then rank := rank.set! (slotEnd.getD v 0) (chain.size + 1)
  let mut inv : Array Nat := Array.replicate n noneV
  for i in [0:n] do
    let t := c.sigma.getD i 0
    if t < n then inv := inv.set! t i
  return ⟨cell, producer, anchor, rank, inv⟩

/-- **The D8t Keccak-f instances of a run** (`permute8` makes, at once, round by round, 320 Θ rows then the Χ rows:
320, the last round's `64 · planes`), at their final rows. -/
def d8InstsOf (s : St) : List D8Inst := Id.run do
  let rowMap := rowMapOf s
  let n := s.rowRegion.size
  let regionOf := fun (r : Nat) ↦ s.rowRegion.getD r noneV
  let mut out : Array D8Inst := #[]
  let mut r := 0
  for _ in [0:n] do
    if r ≥ n then break
    if regionOf r != s.t0 then
      r := r + 1
      continue
    let mut theta : Array Nat := #[]
    let mut chi : Array Nat := #[]
    let mut planes := 0
    for j in [0:24] do
      for k in [0:320] do theta := theta.push (rowMap.getD (r + k) 0)
      r := r + 320
      let mut cnt := 0
      for _ in [0:320] do
        if regionOf r == s.t1 then
          chi := chi.push (rowMap.getD r 0)
          r := r + 1
          cnt := cnt + 1
        else break
      if j == 23 then planes := cnt / 64
    out := out.push ⟨theta, chi, planes⟩
  return out.toList

/-- **The S32 Keccak-f instances of a run** (`permute32` makes, at once, 64 θ rows, `23 · 64` slice rows, then
`⌈64 · planes / 5⌉` χ rows), at their final rows. -/
def s32InstsOf (s : St) : List S32Inst := Id.run do
  let rowMap := rowMapOf s
  let n := s.rowRegion.size
  let regionOf := fun (r : Nat) ↦ s.rowRegion.getD r noneV
  let mut out : Array S32Inst := #[]
  let mut r := 0
  for _ in [0:n] do
    if r ≥ n then break
    if regionOf r != s.t0 then
      r := r + 1
      continue
    let mut rows : Array Nat := #[]
    for k in [0:24 * 64] do rows := rows.push (rowMap.getD (r + k) 0)
    r := r + 24 * 64
    let mut chi : Array Nat := #[]
    for _ in [0:64] do
      if regionOf r == s.t2 then
        chi := chi.push (rowMap.getD r 0)
        r := r + 1
      else break
    let planes := ((List.range 6).find? fun p ↦ (64 * p + 4) / 5 == chi.size).getD 0
    out := out.push ⟨rows, chi, planes⟩
  return out.toList

/-- The deployed circuit's run: the circuit `Spec.Pi2.compileLayout` makes of π1's recorded graph, and the builder's
final state of the same run. -/
def deployedRun (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Layout.Circuit × St :=
  let pi1 := Pi1Record.ofGraph graph iv
  (compileLayout rows graph iv, finalSt rows.logWidth pi1 (chosenHashed rows pi1))

end Pi2.Circuit

end
