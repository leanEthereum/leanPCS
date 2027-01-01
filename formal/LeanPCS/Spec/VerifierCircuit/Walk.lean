module

public import LeanPCS.Spec.VerifierCircuit.Bus
public import LeanPCS.Spec.VerifierCircuit.Keccak
public import LeanPCS.Spec.VerifierCircuit.Serialize

@[expose] public section

namespace LeanPCS.Spec.VerifierCircuit

open Field Keccak Transcript
open Verifier (Layout)

structure WalkResult where
  opening : Opening
  bytecodePoint : List Ext
  bytecodeValue : Ext

def readOod (vars : Nat) : Walk StackClaim := do
  let z ← samples vars
  return (eqEval z, ← nextScalar)

def keccakClaims (out input : List Val) : Walk ((List Val × Val) × List Val × Val) := do
  let ws ← eqKernel (← samples Verifier.keccakWordBits)
  let a := ws.take Verifier.keccakOutputWords
  let b := (ws.drop Verifier.keccakInputBase).take Verifier.keccakInputWords
  return ((← KeccakGkr.outputWeights a, ← dot a out), b, ← dot b input)

def walk (l : Layout) (s : Shape) (input : Digest) : Walk WalkResult := do
  let rows ← readAnnounced s
  let root ← nextDigest
  let ood ← readOod l.stackLog
  let bus ← verifyBusBalance l rows
  let nc := (Verifier.tables.map (·.nConstraints)).sum
  let xi ← powers (← sample) (nc + 3)
  let (cp, fp) := xi.splitAt nc
  let ev ← tableSumcheck l bus cp fp (← dot fp bus.totals)
  let mut claims := bus.claims ++ (Verifier.globalColumnBases.zip ev).flatMap fun (base, pt, vs) =>
    vs.zipIdx.map fun (v,k) => ⟨base + k, pt, v⟩
  let r ← sample
  let pt := r :: List.replicate ((l.placement Verifier.memory0).variableCount - 1) (.constant 0)
  let w := input.map Val.ofWord
  let z := Val.constant 0
  for ((a, b), col) in [(w[0],w[2]), (w[1],w[3]), (z,z)].zipIdx do
    claims := claims ++ [⟨col, pt, ← multilinearEval [a,b] [r]⟩]
  let (point, vs) := ev[Verifier.opKeccak]!
  let ((out, ov), ins, iv) ← keccakClaims ((vs.drop Verifier.keccakOut).take Verifier.keccakOutputWords)
    ((vs.drop Verifier.keccakInw).take Verifier.keccakInputWords)
  let (kpt, slices) ← KeccakGkr.verifyKeccak l.tableLogHeights[Verifier.opKeccak]! point out ov ins iv
  let p := l.placement Verifier.qkeccak
  let (target, weight) ← ringSwitch kpt slices
  let ring : StackClaim := (fun x => do (← eqAbove p x).mul (← weight (x.take p.variableCount)), target)
  let stack := ring :: claims.filterMap (·.onStack l) ++ [ood]
  let expose := fun (v : Val) => do
    let limbs ← v.limbs
    for w in limbs do Word.expose w
    return limbs
  let bytecodePoint ← liftM (bus.bytecodePoint.mapM expose)
  let bytecodeValue ← expose bus.bytecodeValue
  guard (stack.length ≤ Verifier.maxStackedClaims)
  let scales ← powers (← sample) stack.length
  let target ← dot scales (stack.map Prod.snd)
  let basis := fun x => do dot scales (← stack.mapM fun (f,_) => f x)
  let levels ← liftM (Verifier.Whir.ladder l.stackLog s.logInvRate)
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
    let t ← Transcript.new proof (Verifier.fiatShamirIv code) ws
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

end LeanPCS.Spec.VerifierCircuit
