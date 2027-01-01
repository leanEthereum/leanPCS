module

public import VerifierCircuit.Proof.FinishRows
import LeanPcs.Field
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit Spec.Field Spec.Keccak



/-- The recorded values satisfy the circuit for any completion beyond its allocated cells. -/
def Honest (s : Builder) := ∀ w, Agrees w s → Holds w s


end VerifierCircuit.Proof
