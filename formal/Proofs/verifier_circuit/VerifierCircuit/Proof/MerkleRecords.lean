module

public import Spec.VerifierCircuit.Serialize
public import Mathlib.Data.List.Chain
public import VerifierCircuit.Proof.MerkleGadgets
import LeanPcs.Field
import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A number below `2 ^ 64` is the low limb of its field element. -/
theorem eOfNat_toNat {x : Nat} (hx : x < 2 ^ 64) : (eOfNat x).c0.lane.toNat = x := by
  simpa [eOfNat, ofK, K.ofBits, UInt64.toNat_ofNat'] using hx

end VerifierCircuit.Proof
