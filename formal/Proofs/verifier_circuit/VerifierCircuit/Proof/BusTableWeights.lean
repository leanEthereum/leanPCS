module

public import VerifierCircuit.Proof.BusPadding

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

def arrayValues (w : Word → UInt64) (a : Array Val) := a.toList.map (eval w)

theorem eval_array_get (w : Word → UInt64) (a : Array Val) (i : Nat) :
    eval w a[i]! = (arrayValues w a).getD i 0 := by
  simpa only [arrayValues,Array.getElem!_toList] using eval_getElem! w a.toList i

end VerifierCircuit.Proof
