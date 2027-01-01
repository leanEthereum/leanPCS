module

public import LeanPCS.Spec.VerifierCircuit.Transcript
public import LeanPCS.Spec.Verifier.Lib

@[expose] public section

namespace LeanPCS.Spec.VerifierCircuit

open Spec.Field

structure Shape where
  logMemory : Nat
  tableLogHeights : List Nat
  logInvRate : Nat
  deriving DecidableEq

def Shape.layout (s : Shape) (bytecode : List K) : Option Verifier.Layout := do
  guard (1 ≤ s.logInvRate ∧ s.logInvRate ≤ 4)
  let l ← Verifier.buildLayout bytecode s.logMemory (s.tableLogHeights.map (2 ^ ·))
  guard (l.tableLogHeights = s.tableLogHeights)
  discard <| Verifier.Whir.ladder l.stackLog s.logInvRate
  return l

def rowCount (count : Val) (height floor : Nat) : Build (List Val) := do
  let value ← count.value
  let bs ← booleans ((List.range (height + 1)).map value.c0.lane.toNat.testBit)
  let top := bs[height]!
  let low ← pack (bs.take height) 0
  count.assertEq (← low.add (← top.mul (.constant (ofK (K.ofBits (2 ^ height))))))
  (← top.mul low).assertEq (.constant 0)
  if height > floor then
    let next := bs[height - 1]!
    let below ← pack (bs.take (height - 1)) 0
    (← top.add next).assertEq (.constant 1)
    (← below.mul (← Val.free (← below.value)⁻¹)).assertEq next
  return bs

def readAnnounced (s : Shape) : Walk (List (List Val)) := do
  let vs ← Transcript.nextScalars (2 + Verifier.tables.length)
  vs[0]!.assertEq (.constant (ofK (K.ofBits s.logMemory)))
  vs.getLast!.assertEq (.constant (ofK (K.ofBits s.logInvRate)))
  ((vs.drop 1).zip (s.tableLogHeights.zip Verifier.tableLogFloors)).mapM fun (v,h,f) => liftM (rowCount v h f)

end LeanPCS.Spec.VerifierCircuit
