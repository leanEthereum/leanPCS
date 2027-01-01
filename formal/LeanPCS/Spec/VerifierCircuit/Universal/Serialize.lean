module

public import LeanPCS.Spec.VerifierCircuit.Serialize

/-! # The proof bytes of a witness

A front word of a switched step is a proof byte only where the selector of each step that holds it reads one. The
paths of the openings give the back bytes as for one class.
-/

@[expose] public section

namespace LeanPCS.Spec.VerifierCircuit.Universal

open Spec.Field Spec.Keccak
open Verifier.Compile (Bytes)

/-- The wires of the witness, the front words, the switched steps over the front words and the openings. -/
structure Encoding extends VerifierCircuit.Encoding where
  /-- The front words `[start, stop)` of each switched step, and its selector. -/
  units : Array (Nat × Nat × Val)

/-- The value of `v` in the witness `w`. -/
def Encoding.value (e : Encoding) (w : Array UInt64) (v : Val) : Option E := do
  let limbs ← v.cells.mapM (·.mapM (e.read w))
  return limbs.elim 0 (fun ws => E.ofLimbs ⟨ws[0]⟩ ⟨ws[1]⟩ ⟨ws[2]⟩) + v.offset

/-- The front words of the switched steps whose selector reads one are tokens. The words of the other steps are not. -/
def Encoding.tokens (e : Encoding) (w : Array UInt64) : Option (List Token) := do
  let read := e.read w
  let off ← e.units.toList.filterMapM fun (start, stop, sel) => do
    return if (← e.value w sel) = 1 then none else some (start, stop)
  let words := e.front.toList.zipIdx.filter fun (_, j) => off.all fun (start, stop) => j < start ∨ stop ≤ j
  let front ← words.mapM (read ·.1)
  let back ← e.openings.toList.mapM fun o => do openingTokens (← o.pathsAt read)
  return ⟨.front, front.flatMap wordBytes⟩ :: back.flatten

def Encoding.serialize (e : Encoding) (w : Array UInt64) : Option (Bytes × Verifier.BytecodeClaim) := do
  return (serializeTokens (← e.tokens w), ← e.bytecodeClaim w)

end LeanPCS.Spec.VerifierCircuit.Universal
