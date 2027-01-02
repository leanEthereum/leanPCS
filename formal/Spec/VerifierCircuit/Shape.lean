module

public import Spec.VerifierCircuit.Transcript
public import Spec.Verifier.Lib

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

structure Shape where
  logMemory : Nat
  tableLogHeights : List Nat
  logInvRate : Nat
  deriving DecidableEq

def Shape.layout (s : Shape) (bytecode : List K) : Option LeanVM.Protocol.Verifier.Layout := do
  guard (1 ≤ s.logInvRate ∧ s.logInvRate ≤ 4)
  let l ← LeanVM.Protocol.Verifier.buildLayout bytecode s.logMemory (s.tableLogHeights.map (2 ^ ·))
  guard (l.tableLogHeights = s.tableLogHeights)
  discard <| LeanVM.Parameters.Whir.ladder l.stackLog s.logInvRate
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
  let vs ← Transcript.nextScalars (2 + LeanVM.Protocol.Verifier.tables.length)
  vs[0]!.assertEq (.constant (ofK (K.ofBits s.logMemory)))
  vs.getLast!.assertEq (.constant (ofK (K.ofBits s.logInvRate)))
  ((vs.drop 1).zip (s.tableLogHeights.zip LeanVM.Protocol.Verifier.tableLogFloors)).mapM fun (v,h,f) => liftM (rowCount
      v h f)

end Spec.VerifierCircuit
