module

public import Spec.VerifierCircuit.Universal.Counts
public import Spec.VerifierCircuit.Universal.Transcript

/-! # Bus balance and decomposition, then the table sumcheck, for a range of classes

The batched GKR has a slot for each layer of the largest bus depth of the range. The table sumcheck runs a round for
each variable of the largest height of the range. The rounds and slots that the class does not use are switched off.
-/

@[expose] public section

namespace Spec.VerifierCircuit.Universal

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout Table)
open Transcript

/-- The layer slots of the batched GKR over the bus depths of a range. Slot `i` is layer `i` of each class. The root
layer takes one variable at an odd depth and two at an even depth, each later slot two. `active[i]` switches slot
`i + 1`, and the last round of a later slot runs at an even depth only. -/
structure GkrSlots where
  depth : Nat
  even : Val
  active : List Val

def GkrSlots.new (depth : OneHot) : Build GkrSlots := do
  let even := (List.range' depth.low (depth.high + 1 - depth.low)).map fun d =>
    Val.constant (if d % 2 = 0 then 1 else 0)
  let below ← depth.mask
  let even ← depth.select even
  return ⟨depth.high, even, ((List.range ((depth.high + 1) / 2)).drop 1).map fun slot => below[2 * slot]!⟩

/-- Reads each tree's children of a step, checks their products against the claim, and evaluates them at `y`, padded to
two coordinates. Inside an inactive step the children of a tree are its value, then ones, so the check holds. -/
def children (values : List Val) (claim combiner : Val) (step : Nat) : Walk (List Val × List Val) := do
  let children ← values.mapM fun value => do
    let v ← value.value
    let padding := fun (k : Nat) => if k = 0 then v else 1
    (List.range (2 ^ step)).mapM fun k => nextScalarOr (padding k)
  let products ← liftM (children.mapM product)
  claim.assertEq (← polyEval products combiner)
  let y ← samples step
  let values ← liftM (children.mapM (multilinearEval · y))
  return (values, y ++ List.replicate (2 - step) (.constant 0))

/-- A layer after the root samples its combiner, runs a round for each coordinate of the point, the last one at an even
depth only, and reads the children of two levels. -/
def layer (even : Val) (values point : List Val) : Walk (List Val × List Val) := do
  let combiner ← sample
  let claim ← polyEval values combiner
  let some last := point.getLast? | failure
  let rounds := point.dropLast.map (fun p => (Val.constant 1, some p)) ++ [(even, some last)]
  let (x, claim) ← switchedSumcheck claim 5 rounds
  let (values, y) ← children values claim combiner 2
  return (values, y ++ x)

/-- The batched GKR returns the count root, its point zeta and the leaf values of all three trees at zeta. Zeta has the
largest depth of the range and is zero past the depth of the class. -/
def verifyGkrGrandProducts (slots : GkrSlots) : Walk (Val × List Val × List Val) := do
  let shared ← nextScalar
  let count ← nextScalar
  let values := [shared, shared, count]
  let combiner ← sample
  let claim ← polyEval values combiner
  let odd ← (Val.constant 1).add slots.even
  let root ← switched odd (values, [.constant 0, .constant 0]) (children values claim combiner 1)
  let mut (values, point) ← switched slots.even root (children values claim combiner 2)
  for active in slots.active do
    (values, point) ← switched active (values, point ++ [.constant 0, .constant 0])
      (layer slots.even values point)
  return (count, point.take slots.depth, values)

/-- The first coordinates of `point` that `mask` covers, zero where the mask is zero. -/
def Bus.masked (point mask : List Val) : Build (List Val) :=
  (point.zip mask).mapM fun (p, m) => p.mul m

/-- The verifier reads the fingerprint, the weight of tuple slot `x` being `eq(slotPoint, x)`, the batched GKR, the
framework columns at zeta, then the bytecode's share. Each entry in `rows` gives one table's row count in bits. `l` is
the layout of the largest class of the range. -/
def verifyBusBalance (l : Layout) (counts : Counts) (placements : Placements) (rows : List (List Val))
    (input : Digest) : Walk BusResult := do
  let slotPoint ← samples LeanVM.Protocol.Verifier.busBits
  let weights ← eqKernel slotPoint
  let beta ← sample
  let (count, point, trees) ← verifyGkrGrandProducts (← GkrSlots.new counts.stacking.depth)
  count.assertNonzero
  let m ← Bus.masked point (← counts.memory.mask)
  let b := point.take l.logBytecode
  let memory ← nextScalars 3
  let mf ← nextScalar
  let bf ← nextScalar
  let claims := memory.zipIdx.map (fun (v,i) => ColumnClaim.mk i m v) ++
    [⟨LeanVM.Protocol.Verifier.memoryFinalCounters, m, mf⟩, ⟨LeanVM.Protocol.Verifier.bytecodeFinalCounters, b, bf⟩]
  let mi ← indexMle m
  let bi ← indexMle b
  let value ← nextScalar
  let z := point[0]!
  let w := input.map Val.ofWord
  let inputs ← liftM ([(w[0],w[2]), (w[1],w[3])].mapM fun (low, high) => do
    (← (← (Val.constant 1).add z).mul low).add (← z.mul high))
  let ii ← indexMle (point.take 1)
  let fingerprints := fun pc ic mc bc => do
    let a ← dot (weights.take 3) [.constant LeanVM.Protocol.Verifier.sepState, pc, .constant 1]
    let i ← dot (weights.take 5) ([.constant LeanVM.Protocol.Verifier.sepMem, ii, ic] ++ inputs)
    let m ← dot (weights.take 6) ([.constant LeanVM.Protocol.Verifier.sepMem, mi, mc] ++ memory)
    let b ← (← dot (weights.take 3) [.constant LeanVM.Protocol.Verifier.sepBytecode, bi, bc]).add value
    return [a,i,m,b]
  let pads ← liftM ((rows.zip counts.heights).mapM fun (bs,h) => do paddingWeight (← Bus.masked point (← h.mask)) bs)
  let p ← fingerprints (.constant 1) (.constant (LeanVM.Protocol.Verifier.gpow 1)) (.constant 1) (.constant 1)
  let q ← fingerprints (.constant (LeanVM.Protocol.Verifier.gpow (2 ^ l.logBytecode - 1))) (.constant 1) mf bf
  let sides := [(l.push, p, weights, beta), (l.pull, q, weights, beta), (l.count, [], [.constant 1], Val.constant 0)]
  let mut totals := #[]
  let mut forms := Array.replicate LeanVM.Protocol.Verifier.tables.length (Array.replicate 3 ({} : SymForm))
  let mut placements := placements
  for ((blocks, knownForms, ws, shift), side) in sides.zipIdx do
    let (selectors, next) ← liftM ((Placements.busSelectors side point).run placements)
    placements := next
    let (fs, ts) := (selectors[0], selectors[1])
    let known ← dot fs (← liftM (knownForms.mapM shift.add))
    let mut pad := Val.constant 0
    for (selector, block) in ts.zip blocks do
      let mut form : SymForm := ({} : SymForm).insert [] shift
      for (coord, k) in block.coordinates.zipIdx do
        let terms := (coord.terms.mergeSort (fun a b => compare a.1 b.1 != .gt)).map
          fun (mon,c) => (mon, Val.constant c)
        form ← form.addTerms terms ws[k]!
      let f ← forms[block.owner]![side]!.addTerms form.toList selector
      forms := forms.modify block.owner (·.set! side f)
      let row := LeanVM.Protocol.Verifier.tables[block.owner]!.padding.map Val.constant
      let selected ← selector.mul pads[block.owner]!
      pad ← pad.add (← selected.mul (← (← form.evaluate row).add (.constant 1)))
    let ones ← (← sum (fs ++ ts)).add (.constant 1)
    totals := totals.push (← (← (← trees[side]!.add known).add ones).add pad)
  return ⟨claims, b ++ slotPoint, value, point, forms, totals.toList⟩

/-- The table sumcheck at the heights of `counts`. It runs a round for each variable of the largest height of the
range, the rounds past the largest height of the class first and inactive. Each table's point has the length of its
largest height, zero past its height. -/
def tableSumcheck (tables : List Table) (counts : Counts) (busForms : Array (Array SymForm))
    (formPowers equalityPoint : List Val) (target : Val) : Walk (List TableEvaluations) := do
  let below ← liftM (counts.heights.mapM OneHot.mask)
  let nRounds := (counts.heights.map OneHot.high).foldl max 0
  let inside := fun (table k : Nat) => below[table]!.getD k (.constant 0)
  -- `[k < H]` for the largest height `H` of the class.
  let active ← liftM ((List.range nRounds).mapM fun k => do
    let each := (List.range tables.length).map (inside · k)
    if each.contains (.constant 1) then return Val.constant 1
    (Val.constant 1).add (← product (← each.mapM (Val.constant 1).add)))
  let (challenges, claim) ← switchedSumcheck target 4 (active.reverse.map (·, none))
  let point := challenges.reverse
  let mut weights := Array.replicate tables.length (Val.constant 1)
  for ((challenge, active), k) in (point.zip active).zipIdx do
    let equality ← (← (Val.constant 1).add equalityPoint[k]!).add challenge
    let outside ← (← challenge.add (.constant 1)).add active
    for table in List.range tables.length do
      weights := weights.set! table (← weights[table]!.mul (← mux (inside table k) equality outside))
  let rows ← (tables.zip below).mapM fun (table, mask) => do
    let point ← Bus.masked point mask
    return (point, ← nextScalars table.width)
  let mut terminal := Val.constant 0
  for ((_, xs), i) in rows.zipIdx do
    let vs ← liftM (busForms[i]!.toList.mapM (·.evaluate xs))
    terminal ← terminal.add (← weights[i]!.mul (← dot formPowers vs))
  terminal.assertEq claim
  return rows

end Spec.VerifierCircuit.Universal
