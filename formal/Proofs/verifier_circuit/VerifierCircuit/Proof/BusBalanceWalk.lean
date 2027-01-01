module

public import VerifierCircuit.Proof.BusBalance
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout tables)

theorem stockBus_split (l : Layout) : Spec.Verifier.verifyBusBalance l =
    (do let v ← stockBusFront l; pure (stockBusBody l v)) := by
  have gp : Spec.Verifier.gpow 0 = 1 := by simp [Spec.Verifier.gpow]
  simp only [Spec.Verifier.verifyBusBalance,stockBusFront,stockBusBody,stock_bind_assoc,ret_bind,
    Spec.Verifier.fingerprints,fingerprintsValue,stockThree,stockGrid0,gp]

end VerifierCircuit.Proof
