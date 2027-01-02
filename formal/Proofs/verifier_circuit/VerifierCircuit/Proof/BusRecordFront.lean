module

public import VerifierCircuit.Proof.WalkRecordNonzero
public import VerifierCircuit.Proof.BusRecordBody

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

end VerifierCircuit.Proof
