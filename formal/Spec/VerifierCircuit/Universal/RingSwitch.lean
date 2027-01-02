module

public import Spec.VerifierCircuit.RingSwitch
public import Spec.VerifierCircuit.Class

@[expose] public section

namespace Spec.VerifierCircuit.Universal

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The q_keccak window `[x[..h], x[h..h + slots]]` of the stack point `x` at the height `h` of the class, with the
step part zero padded to the largest height. -/
def window (x : List Val) (height : OneHot) (slots : Nat) : Build (List Val) := do
  let step ← ((← height.mask).zip x).mapM fun (active, coordinate) => active.mul coordinate
  let slot ← (List.range slots).mapM fun i =>
    height.select ((List.range' height.low (height.high + 1 - height.low)).map fun h => x[h + i]!)
  return step ++ slot

/-- The target and the weight of the claim on q_keccak from the 64 slices `s`. `point` is the step part at the
largest KECCAK height, zero past `height`, then the slot part. The weight reads the q_keccak window of a stack point
at the height of the class. -/
def ringSwitch (point s : List Val) (height : OneHot) : Walk (Val × Weight) := do
  let challenges ← Transcript.samples 16
  let (f, g) := challenges.splitAt 8
  let cs ← ringCoefficients f g
  return (← ringTarget s f g, fun x => do ringWeight point (← window x height (point.length - height.high)) cs)

end Spec.VerifierCircuit.Universal
