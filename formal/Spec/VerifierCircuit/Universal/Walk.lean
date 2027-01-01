module

public import Spec.VerifierCircuit.Walk
public import Spec.VerifierCircuit.Universal.Counts
public import Spec.VerifierCircuit.Universal.Bus
public import Spec.VerifierCircuit.Universal.Keccak
public import Spec.VerifierCircuit.Universal.RingSwitch
public import Spec.VerifierCircuit.Universal.SerializePool

/-! # The walk of the circuit of a range

The walk records the checks of the stock verifier through the stacked claim for a class of the range. The layout of
`high`, with its stack log at most the capacity, is the structure of the circuit. `run` verifies the opening with the
WHIR of the range on one pool of hash units.
-/

@[expose] public section

namespace Spec.VerifierCircuit.Universal

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Transcript
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout)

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
  let bus ← verifyBusBalance l counts placements rows input
  let fp ← powers (← sample) LeanVM.Protocol.Verifier.nTrees
  let ev ← tableSumcheck LeanVM.Protocol.Verifier.tables counts bus.forms fp bus.point (← dot fp bus.totals)
  let mut claims := bus.claims ++ (LeanVM.Protocol.Verifier.globalColumnBases.zip ev).flatMap fun (base, pt, vs) =>
    vs.zipIdx.map fun (v,k) => ⟨base + k, pt, v⟩
  let (point, vs) := ev[LeanVM.Protocol.Verifier.opKeccak]!
  let ((out, ov), ins, iv) ← keccakClaims ((vs.drop LeanVM.Protocol.Verifier.keccakOut).take
      LeanVM.Protocol.Verifier.keccakOutputWords)
    ((vs.drop LeanVM.Protocol.Verifier.keccakInw).take LeanVM.Protocol.Verifier.keccakInputWords)
  let some height := counts.heights[LeanVM.Protocol.Verifier.opKeccak]? | failure
  let (kpt, slices) ← KeccakGkr.verifyKeccak height l.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! point out ov
      ins iv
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
  guard (values.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims)
  let scales ← powers (← sample) values.length
  let target ← dot scales values
  let basis := fun x => do
    let shared ← placements.atStack x
    let first ← (← placements.above LeanVM.Protocol.Verifier.qkeccak shared).mul (← weight x)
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
    let t ← Transcript.new proof (LeanVM.Protocol.Verifier.fiatShamirIv code) ws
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

end Spec.VerifierCircuit.Universal
