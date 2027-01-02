module

public import Spec.VerifierCircuit.Universal.Shape
public import Spec.VerifierCircuit.Universal.Multilinear
public import Spec.VerifierCircuit.Universal.Whir

/-! # The sizes of the class of a run

The announced sizes give the one-hots of the class in the range. The phases read the sizes that the stacking derives
from them.
-/

@[expose] public section

namespace Spec.VerifierCircuit.Universal

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The sizes of the class that the phases read: the one-hots of the announced sizes, the sizes that the stacking
derives from them, and the WHIR ladder as a selection by the stack log and the inverse rate. -/
structure Counts where
  memory : OneHot
  heights : List OneHot
  rate : OneHot
  stacking : Stacking
  ladder : Whir.Ladder

/-- `l` is the layout of the largest class of the range, the structure of the circuit. -/
def Counts.new (memory : OneHot) (heights : List OneHot) (rate : OneHot) (l : LeanVM.Protocol.Verifier.Layout) : Build
    Counts := do
  let stacking ← Stacking.new memory heights l
  let configs ← (List.range' stacking.stack.low (stacking.stack.high + 1 - stacking.stack.low)).mapM fun stackLog =>
    (List.range' rate.low (rate.high + 1 - rate.low)).mapM fun logInvRate => do
      return (⟨stackLog, ← liftM (LeanVM.Parameters.Whir.ladder stackLog logInvRate)⟩ : Whir.Config)
  let ladder ← Whir.Ladder.new stacking.stack rate stacking.lanes configs
  return ⟨memory, heights, rate, stacking, ladder⟩

/-- The announced sizes must give a class of the range that the stock verifier admits. Their one-hots and the row
counts' bits. Another class is rejected, and the hints are those of `low`. -/
def readAnnounced (l : LeanVM.Protocol.Verifier.Layout) (r : Range) : Walk (Counts × List (List Val)) := do
  let announced ← Transcript.nextScalars (2 + LeanVM.Protocol.Verifier.tables.length)
  let c ← match ← r.find announced l.bytecode with
    | some c => pure c
    | none => do Transcript.reject; pure r.low
  -- The memory log and the inverse rate are their one-hots' values.
  let size := fun (low high value : Nat) (announced : Val) => do
    let oneHot ← OneHot.new low high value
    let words := (List.range' low (high + 1 - low)).map fun word => Val.constant (ofK (K.ofBits word))
    announced.assertEq (← oneHot.select words)
    return oneHot
  let memory ← size r.low.logMemory r.high.logMemory c.logMemory announced[0]!
  let rate ← size r.low.logInvRate r.high.logInvRate c.logInvRate announced[1 + LeanVM.Protocol.Verifier.tables.length]!
  let heights ← (List.range LeanVM.Protocol.Verifier.tables.length).mapM fun t =>
    OneHot.new r.low.tableLogHeights[t]! r.high.tableLogHeights[t]! c.tableLogHeights[t]!
  let rows ← (((announced.drop 1).take LeanVM.Protocol.Verifier.tables.length).zip (heights.zip
      LeanVM.Protocol.Verifier.tableLogFloors)).mapM
    fun (count, height, floor) => rowCount count height floor
  return (← Counts.new memory heights rate l, rows)

end Spec.VerifierCircuit.Universal
