module

public import LeanPCS.Spec.Plain.Verifier
public import LeanPCS.Spec.Mldsa.Circuit.Index

/-!
# ML-DSA-87's PIOP contract's function

The plain PIOP contract for the circuit built for OpenSSL's key (`evm::v5z::contract_with(Variant::Plain, …)` at the
commitment `circuit::setup` returns, `crates/mldsa/circuit`): v5p's verifier at `2^22` rows (`Spec.Plain`) over
Keccak-f[1600], at the deployed index commitment (`Spec.Mldsa.Circuit.Data.indexCommitment`, generated), returning
`pcs_statement` of its three claims. As membership's `Spec.Membership.verifyFrame`.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa

/-- **The PIOP contract's function**: over Keccak-f[1600], at `Circuit.Data.indexCommitment`, the statement
`pcs_statement` of v5p's three claims, or `none`. -/
def verifyFrame (input : Bytes) : Option Bytes :=
  (Id.run (Spec.Plain.plainVerifyFrameWith Frame.keccakPermutation Circuit.Data.indexCommitment input)).map
    Frame.pcsStatement

end LeanPCS.Spec.Mldsa

end
