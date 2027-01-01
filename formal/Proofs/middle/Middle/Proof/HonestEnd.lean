module

public import Middle.Proof.HonestGameEnd
public import Middle.Proof.HonestFacts
public import Middle.Proof.RecordEq
public import Middle.Proof.HonestBad
public import Middle.Proof.HonestSpec

/-!
# M is complete

M's prover is the model prover at the generator's witness (`Honest.provesWith_of`), whose replays are the generator's
(`Honest.witnessReplays_of`). The honest run reads its claims (`Honest.coreFacts` with `Honest.frontFacts`), the
recorded reading gives the verifier's claims (`Record.recordComplete`), and the honest `α` is rarely a pole
(`badBound`), so `completeness_of_core` gives **`completeness`**.
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec Spec.Middle Middle.Statement Security Security.Middle
open LeanPCS.Spec.VerifierCircuit (Circuit)

/-- **M is complete** with the Spec prover and the generator's witness at the capacity `cap`. -/
theorem completeness {m : Protocol} {cap : Capacity} {c : Circuit} {bytecode : List UInt64}
    {shape : Bytes} (hm : IsMiddle m c bytecode shape) (hh : IsHonest m cap c bytecode shape) (hw : Replays m cap c)
    (hsizes : ∀ (root : Root) s, Setup.new c bytecode shape (LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape ∧ GameSizes s) : Completeness m :=
  completeness_of_core hm (Honest.provesWith_of hm hh) (Honest.witnessReplays_of hw) (fun r s h ↦ (hsizes r s h).1)
    (fun _ _ h ↦ Record.recordComplete (Record.fixed_length_of_new h))
    (Honest.coreFacts hm (fun r s h ↦ (hsizes r s h).1) (Honest.frontFacts hm))
    (badBound hm (fun r s h ↦ (hsizes r s h).1) (fun r s h ↦ (hsizes r s h).2)) (fun r s h ↦ (hsizes r s h).2)

end Middle.Proof

end
