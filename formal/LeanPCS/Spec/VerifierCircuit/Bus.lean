module

public import LeanPCS.Spec.VerifierCircuit.Shape
public import LeanPCS.Spec.VerifierCircuit.RingSwitch

@[expose] public section

namespace LeanPCS.Spec.VerifierCircuit

open Field
open Verifier (Layout Table BusBlock busLayout)
open Transcript

abbrev StackClaim := Weight × Val

structure ColumnClaim where
  column : Nat
  point : List Val
  value : Val

def ColumnClaim.onStack (c : ColumnClaim) (l : Layout) : Option StackClaim := do
  let p ← l.placements[c.column]?.join
  let point := stackPoint p c.point l.stackLog
  return (eqEval point, c.value)

abbrev SymForm := Std.TreeMap (List Nat) Val

def SymForm.addTerms (f : SymForm) (terms : List (List Nat × Val)) (w : Val) : Build SymForm :=
  terms.foldlM (fun f (m,c) => do
    return f.insert m (← (f.getD m (.constant 0)).add (← w.mul c))) f

def SymForm.evaluate (f : SymForm) (vs : List Val) : Build Val := do
  f.toList.foldlM (fun total (m,c) => do
    total.add (← m.foldlM (fun v j => v.mul vs[j]!) c)) (.constant 0)

structure BusResult where
  claims : List ColumnClaim
  bytecodePoint : List Val
  bytecodeValue : Val
  point : List Val
  forms : Array (Array SymForm)
  totals : List Val

def verifyGkrGrandProducts (depth : Nat) : Walk (Val × List Val × List Val) := do
  let shared ← nextScalar
  let count ← nextScalar
  let mut vs := [shared, shared, count]
  let mut point := []
  for consumed in [:depth] do
    let remaining := depth - consumed
    if consumed = 0 || remaining % 2 = 0 then
      let step := if remaining % 2 = 0 then 2 else 1
      let r ← sample
      let (x, target) ← sumcheck (← polyEval vs r) (2 ^ step + 1) (point.map some)
      let children ← (List.range 3).mapM fun _ => nextScalars (2 ^ step)
      let products ← liftM (children.mapM product)
      target.assertEq (← polyEval products r)
      let y ← samples step
      vs ← liftM (children.mapM (multilinearEval · y))
      point := y ++ x
  return (count, point, vs)

def verifyBusBalance (l : Layout) (rows : List (List Val)) : Walk BusResult := do
  let framework := [0, l.logMemory, l.logBytecode]
  let push := busLayout framework l.push
  let weights ← samples (2 ^ Verifier.busBits)
  let beta ← sample
  let (count, point, trees) ← verifyGkrGrandProducts push.depth
  count.assertNonzero
  let m := point.take l.logMemory
  let b := point.take l.logBytecode
  let memory ← nextScalars 3
  let mf ← nextScalar
  let bf ← nextScalar
  let claims := memory.zipIdx.map (fun (v,i) => ColumnClaim.mk i m v) ++
    [⟨Verifier.memoryFinalCounters, m, mf⟩, ⟨Verifier.bytecodeFinalCounters, b, bf⟩]
  let mi ← indexMle m
  let bi ← indexMle b
  let share ← nextScalar
  let (slots, target) ← sumcheck share 3 (List.replicate Verifier.busBits none)
  let value ← nextScalar
  target.assertEq (← (← dot (← eqKernel slots) weights).mul value)
  let fingerprints := fun pc mc bc => do
    let a ← dot (weights.take 3) [.constant Verifier.sepState, pc, .constant 1]
    let m ← dot (weights.take 6) ([.constant Verifier.sepMem, mi, mc] ++ memory)
    let b ← (← dot (weights.take 3) [.constant Verifier.sepBytecode, bi, bc]).add share
    return [a,m,b]
  let pads ← liftM ((rows.zip l.tableLogHeights).mapM fun (bs,h) => paddingWeight (point.take h) bs)
  let p ← fingerprints (.constant 1) (.constant 1) (.constant 1)
  let q ← fingerprints (.constant (Verifier.gpow (2 ^ l.logBytecode - 1))) mf bf
  let sides := [(l.push, push, p, weights, beta),
    (l.pull, busLayout framework l.pull, q, weights, beta),
    (l.count, busLayout [] l.count, [], [.constant 1], Val.constant 0)]
  let mut totals := #[]
  let mut forms := Array.replicate Verifier.tables.length (Array.replicate 3 ({} : SymForm))
  for ((blocks, layout, knownForms, ws, shift), side) in sides.zipIdx do
    let fs ← liftM (layout.framework.mapM (eqAbove · point))
    let ts ← liftM (layout.tables.mapM (eqAbove · point))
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
      let row := Verifier.tables[block.owner]!.padding.map Val.constant
      let selected ← selector.mul pads[block.owner]!
      pad ← pad.add (← selected.mul (← (← form.evaluate row).add (.constant 1)))
    let ones ← (← sum (fs ++ ts)).add (.constant 1)
    totals := totals.push (← (← (← trees[side]!.add known).add ones).add pad)
  return ⟨claims, b ++ slots, value, point, forms, totals.toList⟩

def constraints (table : Table) (cols : List Val) : Build (List Val) := do
  if table.opcode != Verifier.opJump then return []
  let c := fun name => cols[Verifier.columnIndexByName table.columns name]!
  let (v,w,b) := (c "v_cond", c "w", c "b")
  return [← b.add (← v.mul w), ← v.mul (← b.add (.constant 1))]

abbrev TableEvaluations := List Val × List Val

def tableSumcheck (l : Layout) (bus : BusResult) (cp fp : List Val) (target : Val) : Walk (List TableEvaluations) := do
  let (challenges, claim) ← sumcheck target 4 (List.replicate (l.tableLogHeights.foldl max 0) none)
  let point := challenges.reverse
  let mut weights := Array.replicate Verifier.tables.length (Val.constant 1)
  for (x, k) in point.zipIdx do
    let eq ← (← (Val.constant 1).add bus.point[k]!).add x
    for (h, i) in l.tableLogHeights.zipIdx do
      weights := weights.set! i (← weights[i]!.mul (if h > k then eq else x))
  let rows ← (Verifier.tables.zip l.tableLogHeights).mapM fun (t,h) => do return (point.take h, ← nextScalars t.width)
  let mut terminal := Val.constant 0
  let mut cursor := 0
  for ((table, (_,xs)),i) in (Verifier.tables.zip rows).zipIdx do
    let cs ← constraints table xs
    let summand ← dot ((cp.drop cursor).take cs.length) cs
    let vs ← liftM (bus.forms[i]!.toList.mapM (·.evaluate xs))
    terminal ← terminal.add (← weights[i]!.mul (← summand.add (← dot fp vs)))
    cursor := cursor + cs.length
  terminal.assertEq claim
  return rows

end LeanPCS.Spec.VerifierCircuit
