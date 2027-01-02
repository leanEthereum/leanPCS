module

public import VerifierCircuit.Proof.FinishRows
import LeanPcs.Field
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)



/-- The recorded values satisfy the circuit for any completion beyond its allocated cells. -/
def Honest (s : Builder) := ∀ w, Agrees w s → Holds w s


end VerifierCircuit.Proof
