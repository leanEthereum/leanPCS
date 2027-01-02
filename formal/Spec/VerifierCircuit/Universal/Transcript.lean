module

public import Spec.VerifierCircuit.Switch

@[expose] public section

namespace Spec.VerifierCircuit.Transcript

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Records a rejection. `Cursor.finish` reports it as a read past the bytes. -/
def reject : Walk Unit :=
  modify fun t => { t with cursor := { t.cursor with exhausted := true } }

/-- `nextScalar`, or `padding` in the same cells inside an inactive switched step. The cells join the front words, so
the serializer skips them by the selector of their unit. -/
def nextScalarOr (padding : E) : Walk Val := do
  let v ← if (← get).reads then next else do
    let ws ← (words padding).mapM fun limb => do
      let w ← Word.free limb
      modify fun t => { t with front := t.front.push w }
      return w
    pure (Val.fromLimbs ws)
  observe v
  return v

end Spec.VerifierCircuit.Transcript

namespace Spec.VerifierCircuit.Universal

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- `sumcheck` with a selector for each round. An inactive round gives the challenge zero and keeps the claim. -/
def switchedSumcheck (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) : Walk (List Val × Val) := do
  let mut claim := claim
  let mut point := #[]
  for (sel, eq) in rounds do
    let (challenge, next) ← Transcript.switched sel (Val.constant 0, claim) do
      let cs ← Transcript.sumcheckRoundPoly count claim eq
      let r ← Transcript.sample
      return (r, ← polyEval cs r)
    point := point.push challenge
    claim := next
  return (point.toList, claim)

end Spec.VerifierCircuit.Universal
