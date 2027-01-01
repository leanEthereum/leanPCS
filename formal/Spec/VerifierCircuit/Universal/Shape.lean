module

public import Spec.VerifierCircuit.Shape
public import Spec.VerifierCircuit.Universal.Transcript

/-! # The range of classes and the announced row counts

A range is a box of classes between two bounds. The circuit follows the layout of `high`, and a class of the range
switches its parts on and off.
-/

@[expose] public section

namespace Spec.VerifierCircuit.Universal

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The classes between two bounds whose stack log is at most a capacity: the memory log, each table log height and the
inverse rate of a class lie between those of `low` and `high`. -/
structure Range where
  low : Shape
  high : Shape
  capacity : Nat
  deriving DecidableEq

namespace Range

/-- The classes that the stock verifier admits with a stack log at most `capacity`. Each size lies between its floor
and the largest value whose stack, with the other sizes at their floors, fits the capacity, at each rate. -/
def ofCapacity (bytecode : List K) (capacity : Nat) : Option Range := do
  guard (LeanVM.Parameters.Whir.minLogStack ≤ capacity ∧ capacity ≤ LeanVM.Parameters.Whir.maxLogStack)
  let low : Shape := ⟨LeanVM.Parameters.minLogMem, LeanVM.Protocol.Verifier.tableLogFloors, 1⟩
  let fits := fun (c : Shape) => (c.layout bytecode).any (·.stackLog ≤ capacity)
  let largest := fun (start stop : Nat) (c : Nat → Shape) =>
    ((List.range' start (stop + 1 - start)).takeWhile fun value => fits (c value)).getLast?
  let logMemory ← largest LeanVM.Parameters.minLogMem LeanVM.Parameters.maxLogMem fun logMemory => { low with logMemory
      }
  let heights ← (List.range LeanVM.Protocol.Verifier.tables.length).mapM fun t =>
    largest LeanVM.Protocol.Verifier.tableLogFloors[t]! 30 fun height =>
      { low with tableLogHeights := low.tableLogHeights.set t height }
  return ⟨low, ⟨logMemory, heights, 4⟩, capacity⟩

/-- Whether `class` lies between the bounds. -/
def has (r : Range) (c : Shape) : Bool :=
  let between := fun (low value high : Nat) => low ≤ value && value ≤ high
  between r.low.logInvRate c.logInvRate r.high.logInvRate &&
    between r.low.logMemory c.logMemory r.high.logMemory &&
    ((r.low.tableLogHeights.zip c.tableLogHeights).zip r.high.tableLogHeights).all
      fun ((low, height), high) => between low height high

/-- The layout of `high`, the structure of the circuit, with the largest stack log of the range, when `low` is an
admitted class below `high` within the capacity. -/
def layout (r : Range) (bytecode : List K) : Option LeanVM.Protocol.Verifier.Layout := do
  guard (r.has r.low)
  let low ← r.low.layout bytecode
  guard (low.stackLog ≤ r.capacity ∧ r.capacity ≤ LeanVM.Parameters.Whir.maxLogStack)
  guard (r.high.logInvRate ≤ 4)
  let l ← LeanVM.Protocol.Verifier.buildLayout bytecode r.high.logMemory (r.high.tableLogHeights.map (2 ^ ·))
  return { l with stackLog := min l.stackLog r.capacity }

/-- The class that the announced memory log, row counts and inverse rate give, if the stock verifier admits it and it
lies in the range. -/
def find (r : Range) (announced : List Val) (bytecode : List K) : Build (Option Shape) := do
  let values ← announced.mapM Val.value
  let some words := values.mapM fun v => if v.c1 = 0 ∧ v.c2 = 0 then some v.c0.lane.toNat else none
    | return none
  let rows := (words.drop 1).take LeanVM.Protocol.Verifier.tables.length
  let c : Shape := ⟨words[0]!, rows.zipWith (fun rows floor => max (log2Ceil rows) floor)
      LeanVM.Protocol.Verifier.tableLogFloors,
    words[1 + LeanVM.Protocol.Verifier.tables.length]!⟩
  let admitted := (c.layout bytecode).any (·.stackLog ≤ r.capacity)
  return if r.has c && admitted then some c else none

end Range

/-- Constrains the row count to have the height of the one-hot `height` and returns its bits up to the largest height
`h`, `h + 1` of them. The count is at most `2^height` and exceeds `2^(height - 1)` when the height exceeds the
floor. -/
def rowCount (count : Val) (height : OneHot) (floor : Nat) : Build (List Val) := do
  let topHeight := height.high
  let value ← count.value
  let bits ← booleans ((List.range (topHeight + 1)).map value.c0.lane.toNat.testBit)
  for (bit, below) in (bits.drop 1).zip (← height.mask) do
    assertEqIf (← (Val.constant 1).add below) bit (.constant 0)
  let heights := List.range' height.low (topHeight + 1 - height.low)
  let each := fun (value : Nat → Val) => height.select (heights.map value)
  let x := fun (power : Nat) => Val.constant (ofK (K.ofBits (2 ^ power)))
  let xWhen := fun (power : Nat) (condition : Bool) => if condition then x power else Val.constant 0
  let top ← each (bits[·]!)
  let low ← (← pack (bits.take topHeight) 0).add (← top.mul (← each fun h => xWhen h (h < topHeight)))
  count.assertEq (← low.add (← top.mul (← each x)))
  (← top.mul low).assertEq (.constant 0)
  let above ← each fun h => .constant (if h > floor then 1 else 0)
  if above ≠ .constant 0 then
    let next ← each fun h => if h > floor then bits[h - 1]! else .constant 0
    let below ← (← pack (bits.take (topHeight - 1)) 0).add
      (← top.mul (← each fun h => xWhen h (h > floor && h + 2 ≤ topHeight)))
    let below ← below.add (← next.mul (← each fun h => xWhen (h - 1) (h > floor && h < topHeight)))
    assertEqIf above (← top.add next) (.constant 1)
    assertEqIf above (← below.mul (← Val.free (← below.value)⁻¹)) next
  return bits

end Spec.VerifierCircuit.Universal
