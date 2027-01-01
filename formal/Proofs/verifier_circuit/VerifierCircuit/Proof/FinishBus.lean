module

public import VerifierCircuit.Proof.FinishAlgebra
public import VerifierCircuit.Proof.BusBalanceWalk
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout Table)

theorem samples_topology (n : Nat) : FixedWalk (Transcript.samples n) :=
  FixedWalk.mapList _ (fun _ => sample_topology)

theorem scalars_topology (n : Nat) : FixedWalk (Transcript.nextScalars n) :=
  FixedWalk.mapList _ (fun _ => scalar_topology)

end VerifierCircuit.Proof
