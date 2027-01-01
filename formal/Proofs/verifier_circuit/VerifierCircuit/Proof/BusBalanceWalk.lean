module

public import VerifierCircuit.Proof.BusBalance
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables)

theorem stockBus_split (l : Layout) (input : LeanVM.Protocol.Digest256) :
    LeanVM.Protocol.Verifier.verifyBusBalance l input =
      (do let v ← stockBusFront l input; pure (stockBusBody l v)) := by
  have gp : LeanVM.Protocol.Verifier.gpow 0 = 1 := by simp [LeanVM.Protocol.Verifier.gpow]
  simp only [LeanVM.Protocol.Verifier.verifyBusBalance,stockBusFront,stockBusBody,stock_bind_assoc,ret_bind,
    LeanVM.Protocol.Verifier.fingerprints,fingerprintsValue,stockThree,stockGrid0,gp]

end VerifierCircuit.Proof
