module

public import Spec.VerifierCircuit.Shape
public import Spec.VerifierCircuit.Multilinear

@[expose] public section

namespace Spec.VerifierCircuit.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM LeanVM.Protocol LeanVM.Semantics
open Transcript
open LeanVM.Protocol.Verifier (keccakSegments keccakDepth keccakBits keccakLocalBits keccakAlong)

inductive Weights where
  | dense (ws : List Val)
  | transposed (lanes point z : List Val)

def shifts (lanes scale : List Val) : Build (List (Val × Nat)) := do
  let cols ← (List.range 5).mapM fun x => sum ((List.range 5).map fun y => scale[x + 5*y]!)
  let mut shifts := #[]
  for l in [:25] do
    let lane := lanes[keccakPi l]!
    let rho := keccakRho[l]!
    shifts := shifts.push (← lane.mul (← scale[l]!.add cols[(l+4)%5]!), rho)
    shifts := shifts.push (← lane.mul cols[(l+1)%5]!, rho + 1)
  return shifts.toList

def correlation (factors : List (Array Val)) (shift : Nat) : Build Val := do
  let mut carries := #[Val.constant 1, Val.constant 0]
  for (factor,j) in factors.zipIdx do
    let s := (shift / 2 ^ j) % 2
    let mut next := #[Val.constant 0, Val.constant 0]
    for c in [:2] do
      for k in [:2] do
        let j := (k + s + c) / 2
        next := next.set! j (← next[j]!.add (← carries[c]!.mul factor[2*k + (k ^^^ s ^^^ c)]!))
    carries := next
  carries[0]!.add carries[1]!

def Weights.row (w : Weights) (scale : List Val) : Build (List Val) := do
  match w with
  | .dense ws =>
    let ws := ws.toArray
    (List.range 64).mapM fun k => do
      (scale.take (ws.size / 64)).zipIdx.foldlM (fun acc (s,i) => do acc.add (← s.mul ws[64*i+k]!)) (.constant 0)
  | .transposed lanes _ z =>
    let terms ← shifts lanes scale
    (List.range 64).mapM fun k =>
      terms.foldlM (fun acc (c,s) => do acc.add (← c.mul z[(k+s)%64]!)) (.constant 0)

def Weights.atPoint (w : Weights) (localPt laneEq zEq : List Val) : Build Val := do
  match w with
  | .dense _ => dot zEq (← w.row laneEq)
  | .transposed lanes point _ =>
    let eq := fun (p : Val) (bit : Nat) => if bit = 1 then pure p else (Val.constant 1).add p
    let factors ← ((localPt.take 6).zip point).mapM fun (a,b) => do
      let terms ← (List.range 4).mapM fun i => do (← eq a (i/2)).mul (← eq b (i%2))
      return terms.toArray
    let mut cache := Array.replicate 64 (none : Option Val)
    let mut total := Val.constant 0
    for (c,s) in ← shifts lanes laneEq do
      let v ← match cache[s]! with
        | some v => pure v
        | none => correlation factors s
      cache := cache.set! s (some v)
      total ← total.add (← c.mul v)
    return total

structure Claim where
  value : Val
  mu : List Val
  point : List Val
  weights : Weights

def instanceWeights (s : Val) : Build (List Val) := do
  let ps ← powers s LeanVM.Protocol.Verifier.embedBits
  LeanVM.Protocol.Verifier.rmfeEmbed.mapM fun e => sum (ps.zipIdx.filterMap fun (p,b) => if e.testBit b then some p
      else none)

def layerPoint (t : Val) : Build Val := do
  (← (← (← t.mul t).add t).add (.constant LeanVM.Protocol.Verifier.keccakPointOffset)).mul (.constant
      LeanVM.Protocol.Verifier.yInv)

def verifyLayer (h step : Nat) (c : Claim) : Walk Claim := do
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
  let (pt, target) ← sumcheck (← polyEval prod s) 3 (c.point.map some)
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

def slotRow (h : Nat) (c : Claim) (first count : Nat) (slots : List Val) : Build (List Val) := do
  let seg ← eqKernel (c.point.drop (h-4))
  let scale ← (List.range 25).mapM fun l => (List.range count).foldlM (fun a j => do
    a.add (← seg[j]!.mul slots[25*(first+j)+l]!)) (.constant 0)
  c.weights.row scale

def weightsOf (windows : Nat → List LeanVM.Protocol.Verifier.Window) (ws : List Val) (len : Nat) : Build (List Val) :=
    do
  let mut weights := Array.replicate len (Val.constant 0)
  for (w,j) in ws.zipIdx do
    for win in windows j do
      for z in [:win.len] do
        let i := 64 * win.slot + win.fromBit + z
        weights := weights.set! i (← weights[i]!.add (← w.mul (.constant (eOfNat (2 ^ (win.toBit + z))))))
  return weights.toList

def outputWeights (ws : List Val) := weightsOf LeanVM.Protocol.Verifier.outputWordWindows ws keccakBits

def verifyKeccak (h : Nat) (inst out : List Val) (ov : Val) (inputs : List Val) (iv : Val) :
    Walk (List Val × List Val) := do
  let segment ← samples LeanVM.Protocol.Verifier.keccakSegmentBits
  let committed ← nextScalar
  let seg ← eqKernel segment
  let first : Claim := ⟨← committed.add (← seg[keccakSegments-1]!.mul ov), ← eqKernel (inst.take 4),
    inst.drop 4 ++ segment, .dense out⟩
  let c ← (List.range keccakDepth).foldlM (fun c step => verifyLayer h step c) first
  let gamma ← sample
  let value ← c.value.add (← gamma.mul (← committed.add (← gamma.mul iv)))
  let (pt, target) ← sumcheck value 3 (List.replicate (h + LeanVM.Protocol.Verifier.qkeccakSlotBits) none)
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

end Spec.VerifierCircuit.KeccakGkr
