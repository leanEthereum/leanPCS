module

public import VerifierCircuit.Proof.FinishAlgebra
public import VerifierCircuit.Proof.BusBalanceWalk
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit Spec.Field
open LeanPCS.Spec.Verifier (Layout Table)

theorem samples_topology (n : Nat) : FixedWalk (Transcript.samples n) :=
  FixedWalk.mapList _ (fun _ => sample_topology)

theorem scalars_topology (n : Nat) : FixedWalk (Transcript.nextScalars n) :=
  FixedWalk.mapList _ (fun _ => scalar_topology)

end VerifierCircuit.Proof
