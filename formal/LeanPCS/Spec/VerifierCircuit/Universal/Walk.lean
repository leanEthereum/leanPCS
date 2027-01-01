module

public import LeanPCS.Spec.VerifierCircuit.Walk
public import LeanPCS.Spec.VerifierCircuit.Universal.Counts
public import LeanPCS.Spec.VerifierCircuit.Universal.Bus
public import LeanPCS.Spec.VerifierCircuit.Universal.Keccak
public import LeanPCS.Spec.VerifierCircuit.Universal.RingSwitch
public import LeanPCS.Spec.VerifierCircuit.Universal.SerializePool

/-! # The walk of the circuit of a range

The walk records the checks of the stock verifier through the stacked claim for a class of the range. The layout of
`high`, with its stack log at most the capacity, is the structure of the circuit. `run` verifies the opening with the
WHIR of the range on one pool of hash units.
-/

@[expose] public section

namespace LeanPCS.Spec.VerifierCircuit.Universal

open Spec.Field Spec.Keccak Transcript
open Verifier (Layout)

/-- The OOD sample after the root contains a point `z` and the committed multilinear's value there. The samples past
the stack log are switched off and zero. -/
def readOod (stack : OneHot) : Walk StackClaim := do
  let z ← (← stack.mask).mapM fun sel => switched sel (Val.constant 0) sample
  return (eqEval z, ← nextScalar)

structure WalkResult where
  opening : Opening
  bytecodePoint : List Ext
  bytecodeValue : Ext

/-- Records the checks of the stock verifier through the stacked claim for a class of `r`. `l` is the layout of its
largest class. The point and value of the bytecode claim become public ports. -/
def walk (l : Layout) (r : Range) (input : Digest) : Walk WalkResult := do
  let (counts, rows) ← readAnnounced l r
  let placements ← Placements.new counts.stacking l
  let root ← nextDigest
  let ood ← readOod counts.stacking.stack
  let bus ← verifyBusBalance l counts placements rows
  let nc := (Verifier.tables.map (·.nConstraints)).sum
  let xi ← powers (← sample) (nc + 3)
  let (cp, fp) := xi.splitAt nc
  let ev ← tableSumcheck Verifier.tables counts bus.forms cp fp bus.point (← dot fp bus.totals)
  let mut claims := bus.claims ++ (Verifier.globalColumnBases.zip ev).flatMap fun (base, pt, vs) =>
    vs.zipIdx.map fun (v,k) => ⟨base + k, pt, v⟩
  let c ← sample
  let pt := c :: List.replicate ((l.placement Verifier.memory0).variableCount - 1) (.constant 0)
  let w := input.map Val.ofWord
  let z := Val.constant 0
  for ((a, b), col) in [(w[0],w[2]), (w[1],w[3]), (z,z)].zipIdx do
    claims := claims ++ [⟨col, pt, ← multilinearEval [a,b] [c]⟩]
  let (point, vs) := ev[Verifier.opKeccak]!
  let ((out, ov), ins, iv) ← keccakClaims ((vs.drop Verifier.keccakOut).take Verifier.keccakOutputWords)
    ((vs.drop Verifier.keccakInw).take Verifier.keccakInputWords)
  let some height := counts.heights[Verifier.opKeccak]? | failure
  let (kpt, slices) ← KeccakGkr.verifyKeccak height l.tableLogHeights[Verifier.opKeccak]! point out ov ins iv
  let (target, weight) ← ringSwitch kpt slices height
  claims := claims.filter (placements.commits ·.column)
  let (ood, oodValue) := ood
  let values := [target] ++ claims.map (·.value) ++ [oodValue]
  let expose := fun (v : Val) => do
    let limbs ← v.limbs
    for w in limbs do Word.expose w
    return limbs
  let bytecodePoint ← liftM (bus.bytecodePoint.mapM expose)
  let bytecodeValue ← expose bus.bytecodeValue
  guard (values.length ≤ Verifier.maxStackedClaims)
  let scales ← powers (← sample) values.length
  let target ← dot scales values
  let basis := fun x => do
    let shared ← placements.atStack x
    let first ← (← placements.above Verifier.qkeccak shared).mul (← weight x)
    dot scales ([first] ++ (← placements.onStack claims shared) ++ [← ood x])
  return ⟨⟨root, counts.ladder, target, basis⟩, bytecodePoint, bytecodeValue⟩

structure Recorded where
  circuit : Circuit
  encoding : PoolEncoding
  witness : Array UInt64
  consumed : Bool

def run (code : List K) (r : Range) (input : Vector UInt8 32) (proof : List UInt8) : Option Recorded := do
  let l ← r.layout code
  let ((result, pool, t), b) ← (do
    let ws ← publicWords input
    let t ← Transcript.new proof (Verifier.fiatShamirIv code) ws
    let (result,t) ← (walk l r ws).run t
    let ((_, pool),t) ← (Whir.verifyWhir Merkle.openings result.opening).run t
    pure (result, pool, t) : Build _).run {}
  let f := b.finishWithWires
  return ⟨f.circuit, ⟨⟨⟨f.wires, t.front, #[], result.bytecodePoint, result.bytecodeValue⟩, t.units⟩, pool⟩,
    f.witness, t.cursor.finish⟩

def build (code : List K) (r : Range) (input : Vector UInt8 32) (proof : List UInt8) :
    Option (Circuit × Array UInt64) := do
  let recorded ← run code r input proof
  guard recorded.consumed
  return (recorded.circuit, recorded.witness)

/-- The circuit of `r` alone, recorded with the hints of `low`. -/
def circuit (code : List K) (r : Range) : Option (Circuit × PoolEncoding) := do
  let recorded ← run code r (Vector.replicate 32 0) []
  return (recorded.circuit, recorded.encoding)

end LeanPCS.Spec.VerifierCircuit.Universal
