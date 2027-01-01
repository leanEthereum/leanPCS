module

public import Spec.VerifierCircuit.Bus
public import Spec.VerifierCircuit.Keccak
public import Spec.VerifierCircuit.Serialize

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM LeanVM.Protocol LeanVM.Semantics
open Transcript
open LeanVM.Protocol.Verifier (Layout)

structure WalkResult where
  opening : Opening
  bytecodePoint : List Ext
  bytecodeValue : Ext

def readOod (vars : Nat) : Walk StackClaim := do
  let z ← samples vars
  return (eqEval z, ← nextScalar)

def keccakClaims (out input : List Val) : Walk ((List Val × Val) × List Val × Val) := do
  let ws ← powers (← sample) (LeanVM.Protocol.Verifier.keccakOutputWords + LeanVM.Protocol.Verifier.keccakInputWords)
  let (a, b) := ws.splitAt LeanVM.Protocol.Verifier.keccakOutputWords
  return ((← KeccakGkr.outputWeights a, ← dot a out), b, ← dot b input)

def walk (l : Layout) (s : Shape) (input : Digest) : Walk WalkResult := do
  let rows ← readAnnounced s
  let root ← nextDigest
  let ood ← readOod l.stackLog
  let bus ← verifyBusBalance l rows input
  let fp ← powers (← sample) LeanVM.Protocol.Verifier.nTrees
  let ev ← tableSumcheck l bus fp (← dot fp bus.totals)
  let claims := bus.claims ++ (LeanVM.Protocol.Verifier.globalColumnBases.zip ev).flatMap fun (base, pt, vs) =>
    vs.zipIdx.map fun (v,k) => ⟨base + k, pt, v⟩
  let (point, vs) := ev[LeanVM.Protocol.Verifier.opKeccak]!
  let ((out, ov), ins, iv) ← keccakClaims ((vs.drop LeanVM.Protocol.Verifier.keccakOut).take
      LeanVM.Protocol.Verifier.keccakOutputWords)
    ((vs.drop LeanVM.Protocol.Verifier.keccakInw).take LeanVM.Protocol.Verifier.keccakInputWords)
  let (kpt, slices) ← KeccakGkr.verifyKeccak l.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! point out ov ins iv
  let p := l.placement LeanVM.Protocol.Verifier.qkeccak
  let (target, weight) ← ringSwitch kpt slices
  let ring : StackClaim := (fun x => do (← eqAbove p x).mul (← weight (x.take p.variableCount)), target)
  let stack := ring :: claims.filterMap (·.onStack l) ++ [ood]
  let expose := fun (v : Val) => do
    let limbs ← v.limbs
    for w in limbs do Word.expose w
    return limbs
  let bytecodePoint ← liftM (bus.bytecodePoint.mapM expose)
  let bytecodeValue ← expose bus.bytecodeValue
  guard (stack.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims)
  let scales ← powers (← sample) stack.length
  let target ← dot scales (stack.map Prod.snd)
  let basis := fun x => do dot scales (← stack.mapM fun (f,_) => f x)
  let levels ← liftM (LeanVM.Parameters.Whir.ladder l.stackLog s.logInvRate)
  return ⟨⟨root, l.stackLog, levels, l.stackLanes, target, basis⟩, bytecodePoint, bytecodeValue⟩

structure Recorded where
  circuit : Circuit
  encoding : Encoding
  witness : Array UInt64
  consumed : Bool

def run (code : List K) (s : Shape) (input : Vector UInt8 32) (proof : List UInt8) : Option Recorded := do
  let l ← s.layout code
  let ((result, folds, t), b) ← (do
    let ws ← publicWords input
    let t ← Transcript.new proof (LeanVM.Protocol.Verifier.fiatShamirIv code) ws
    let (result,t) ← (walk l s ws).run t
    let (folds,t) ← (Whir.verifyWhir result.opening).run t
    pure (result, folds, t) : Build _).run {}
  let f := b.finishWithWires
  return ⟨f.circuit, ⟨f.wires, t.front, folds.openings, result.bytecodePoint, result.bytecodeValue⟩,
    f.witness, t.cursor.finish⟩

def build (code : List K) (s : Shape) (input : Vector UInt8 32) (proof : List UInt8) :
    Option (Circuit × Array UInt64) := do
  let recorded ← run code s input proof
  guard recorded.consumed
  return (recorded.circuit, recorded.witness)

def circuit (code : List K) (s : Shape) : Option (Circuit × Encoding) := do
  let recorded ← run code s (Vector.replicate 32 0) []
  return (recorded.circuit, recorded.encoding)

end Spec.VerifierCircuit
