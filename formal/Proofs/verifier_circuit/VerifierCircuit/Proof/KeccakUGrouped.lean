module

public import VerifierCircuit.Proof.KeccakFirst
public import VerifierCircuit.Proof.KeccakUMask
import Batteries.Control.Lemmas

open LeanPCS

/-! # The Keccak reduction of a range in the groups of the present proof

The reduction at a height that is data has the text of the present reduction at the largest height, except the
sumchecks over the step coordinates: each is `switchedSumcheck` with the selectors of `activeRounds`. -/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanPCS.Spec.VerifierCircuit.Universal (switchedSumcheck)
open LeanPCS.Spec.VerifierCircuit.Universal.KeccakGkr (activeRounds)
open LeanPCS.Spec.Verifier (productBits keccakLocalBits keccakSegmentBits keccakDepth qkeccakSlotBits keccakBits
  keccakInputWords)

/-- The first sumcheck of a layer over the step coordinates at the largest height, then the rest of the layer. -/
def switchedRoundLayer (height : OneHot) (c : Claim) (mu : List Val) (k start : Val) : Walk Claim := do
  let sels ← activeRounds height 4 keccakSegmentBits
  let (pt,target) ← switchedSumcheck start 3 (sels.zip (c.point.map some))
  let (lp,target) ← sumcheck target 4 (List.replicate keccakLocalBits none)
  localLayerWalk c.weights mu pt lp k target

def groupedLayerU (height : OneHot) (n step : Nat) (c : Claim) : Walk Claim := do
  let prod ← Transcript.nextScalars productBits
  (← layerHead n step c prod).assertEq c.value
  let s ← layerPoint (← Transcript.sample)
  let mu ← instanceWeights s
  let k ← sum mu
  switchedRoundLayer height c mu k (← polyEval prod s)

private theorem asLoop {α : Type} (f : Val → α → Build Val) (xs : List α) (a : Val) :
    xs.foldlM f a = forIn xs a (fun x v => do return .yield (← f v x)) := (forIn_fold f xs a).symm

theorem verifyLayerU_grouped (height : OneHot) (n step : Nat) (c : Claim) :
    Universal.KeccakGkr.verifyLayer height n step c = groupedLayerU height n step c := by
  simp only [Universal.KeccakGkr.verifyLayer,groupedLayerU,switchedRoundLayer,layerHead,projectionCells,iotaCells,
    laneZero,projectedCoeffs,laneBits,iotaMask,asLoop,localLayerWalk,localCells,chiCells,layerOutput,nextLanes,
    walk_lift_map,layerCombine,lift_forIn,liftM_bind,liftM_pure,bind_assoc,pure_bind]
  rfl

/-- The last sumcheck over the step and slot coordinates at the largest height, then the opening of the slices. -/
def slotWalkU (height : OneHot) (n : Nat) (c first : Claim) (inst ins : List Val) (committed iv : Val) :
    Walk (List Val × List Val) := do
  let g ← Transcript.sample
  let value ← layerCombine g c.value committed iv
  let sels ← activeRounds height 0 qkeccakSlotBits
  let (pt,target) ← switchedSumcheck value 3 (sels.map fun sel => (sel,none))
  let slices ← Transcript.nextScalars 64
  (← sliceTerminal n c first inst ins g pt slices).assertEq target
  return (pt,slices)

def groupedKeccakU (height : OneHot) (n : Nat) (inst out : List Val) (ov : Val) (ins : List Val) (iv : Val) :
    Walk (List Val × List Val) := do
  guard (inst.length = n ∧ out.length = keccakBits ∧ ins.length ≤ keccakInputWords ∧ 4 ≤ n ∧ height.high = n)
  let segment ← Transcript.samples keccakSegmentBits
  let committed ← Transcript.nextScalar
  let first ← firstCells inst out segment ov committed
  let c ← (List.range keccakDepth).foldlM (fun c step => Universal.KeccakGkr.verifyLayer height n step c) first
  slotWalkU height n c first inst ins committed iv

theorem verifyKeccakU_grouped (height : OneHot) (n : Nat) (inst out : List Val) (ov : Val) (ins : List Val)
    (iv : Val) :
    Universal.KeccakGkr.verifyKeccak height n inst out ov ins iv = groupedKeccakU height n inst out ov ins iv := by
  simp only [Universal.KeccakGkr.verifyKeccak,groupedKeccakU,firstCells,slotWalkU,sliceTerminal,sliceProducts,
    sliceTerm,layerCombine,walk_lift_map,liftM_bind,liftM_pure,bind_assoc,pure_bind]

end VerifierCircuit.Proof
