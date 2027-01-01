module

public import Spec.VerifierCircuit.Keccak
public import Spec.VerifierCircuit.Universal.Transcript

/-! # The Keccak reduction at a KECCAK height that is data

The step coordinates have the largest height. The rounds over the step coordinates past the height of the class are
switched units between the active rounds of each sumcheck. Their challenge is zero and their claim passes.
-/

@[expose] public section

namespace Spec.VerifierCircuit.Universal.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Transcript Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (keccakSegments keccakDepth keccakBits keccakLocalBits keccakAlong)

/-- The selectors of the rounds over the step coordinates from `start` at the largest height, then over `tail` more
coordinates. A step coordinate past the height is inactive. -/
def activeRounds (height : OneHot) (start tail : Nat) : Build (List Val) := do
  return (← height.mask).drop start ++ List.replicate tail (.constant 1)

/-- A claim on the states `step` layers below the committed outputs becomes one on the states a layer further down.
`height` is the one-hot of the KECCAK log height and `h` its largest value. -/
def verifyLayer (height : OneHot) (h step : Nat) (c : Claim) : Walk Claim := do
  let prod ← nextScalars LeanVM.Protocol.Verifier.productBits
  let mut projected := Val.constant 0
  for (v,k) in prod.zipIdx do
    let f ← sum ((c.mu.zip LeanVM.Protocol.Verifier.rmfeProject).filterMap fun (m,mask) => if mask.testBit k then some
        m else none)
    projected ← projected.add (← f.mul v)
  let seg ← eqKernel (c.point.drop (h-4))
  let lane ← c.weights.row (.constant 1 :: List.replicate 24 (.constant 0))
  let mut iota := Val.constant 0
  for (w,j) in (seg.take keccakSegments).zipIdx do
    let rc := keccakRC[keccakDepth*(j+1)-step-1]!
    let v ← sum (lane.zipIdx.filterMap fun (l,z) => if rc.toNat.testBit z then some l else none)
    iota ← iota.add (← w.mul v)
  (← projected.add (← iota.mul (← sum c.mu))).assertEq c.value
  let s ← layerPoint (← sample)
  let mu ← instanceWeights s
  let kappa ← sum mu
  let (pt, target) ← switchedSumcheck (← polyEval prod s) 3
    ((← activeRounds height 4 LeanVM.Protocol.Verifier.keccakSegmentBits).zip (c.point.map some))
  let (localPt, target) ← sumcheck target 4 (List.replicate keccakLocalBits none)
  let t ← nextScalars 3
  let zEq ← eqKernel (localPt.take 6)
  let laneEq ← eqKernel (localPt.drop 6)
  let w ← c.weights.atPoint localPt laneEq zEq
  (← w.mul (← (← kappa.mul t[0]!).add (← (← kappa.add t[1]!).mul t[2]!))).assertEq target
  let beta ← sample
  let combine := fun (a b c : Val) => do a.add (← beta.mul (← b.add (← beta.mul c)))
  let lanes ← liftM ((List.range 25).mapM fun l =>
    combine laneEq[l]! laneEq[keccakAlong (64*l) 4 / 64]! laneEq[keccakAlong (64*l) 3 / 64]!)
  return ⟨← combine t[0]! t[1]! t[2]!, mu, pt, .transposed lanes (localPt.take 6) zEq⟩

/-- The reduction takes a claim on the output of each segment at `inst` through the layers to one opening of the
committed states, and returns its point and its 64 slices. `height` is the one-hot of the KECCAK log height and `h` its
largest value. `inst` and the step part of the point have length `h` and are zero past the height. -/
def verifyKeccak (height : OneHot) (h : Nat) (inst out : List Val) (ov : Val) (inputs : List Val) (iv : Val) :
    Walk (List Val × List Val) := do
  guard (inst.length = h ∧ out.length = keccakBits ∧ inputs.length ≤ LeanVM.Protocol.Verifier.keccakInputWords ∧ 4 ≤ h ∧
    height.high = h)
  let segment ← samples LeanVM.Protocol.Verifier.keccakSegmentBits
  let committed ← nextScalar
  let seg ← eqKernel segment
  let first : Claim := ⟨← committed.add (← seg[keccakSegments-1]!.mul ov), ← eqKernel (inst.take 4),
    inst.drop 4 ++ segment, .dense out⟩
  let c ← (List.range keccakDepth).foldlM (fun c step => verifyLayer height h step c) first
  let gamma ← sample
  let value ← c.value.add (← gamma.mul (← committed.add (← gamma.mul iv)))
  let (pt, target) ← switchedSumcheck value 3
    ((← activeRounds height 0 LeanVM.Protocol.Verifier.qkeccakSlotBits).map fun sel => (sel, none))
  let slices ← nextScalars 64
  let (step, slot) := pt.splitAt h
  let slots ← eqKernel slot
  let onInputs ← (← multilinearEval c.mu (step.take 4)).mul (← eqEval (c.point.take (h-4)) (step.drop 4))
  let onInstance ← eqEval inst step
  let a ← slotRow h c 0 keccakSegments slots
  let b ← slotRow h first 1 (keccakSegments-1) slots
  let w ← weightsOf LeanVM.Protocol.Verifier.inputWordWindows inputs (64 * 2 ^ LeanVM.Protocol.Verifier.qkeccakSlotBits)
  let ws ← (Weights.dense w).row slots
  let weights ← (List.range 64).mapM fun z => do
    (← onInputs.mul a[z]!).add (← (← onInstance.mul gamma).mul (← b[z]!.add (← gamma.mul ws[z]!)))
  (← dot weights slices).assertEq target
  return (pt, slices)

end Spec.VerifierCircuit.Universal.KeccakGkr
