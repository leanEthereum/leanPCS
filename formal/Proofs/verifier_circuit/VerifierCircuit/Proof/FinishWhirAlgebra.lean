module

import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishAlgebra
public import Spec.VerifierCircuit.Whir

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit Spec.VerifierCircuit.Whir LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem coordinates_topology (mu : Nat) (qs : List Val) : FixedBuild (coordinates mu qs) := by
  unfold coordinates
  repeat with_reducible first
    | with_reducible apply mul_topology | with_reducible apply add_topology | exact Mirrors.pure rfl
    | apply Mirrors.forInEq | apply Mirrors.mapListEq | apply Mirrors.bindEq | intro x | split

theorem novelEval_topology (cs xs : List Val) : FixedBuild (novelEval cs xs) := by
  unfold novelEval
  exact (Mirrors.foldEq _ _ (fun w vs => foldPairs_topology (fun a b =>
      (mul_topology w b).bindEq (fun z => add_topology a z)) vs)).bindEq (fun _ => fixed_option _)

theorem glued_topology (g : Glued) (xs : List Val) : FixedBuild (g.atPoint xs) := by
  unfold Glued.atPoint
  repeat with_reducible first
    | with_reducible apply mul_topology | with_reducible apply add_topology | with_reducible apply eqEval_topology
    | exact Mirrors.pure rfl | apply Mirrors.forInEq | apply Mirrors.bindEq | intro x

end VerifierCircuit.Proof
