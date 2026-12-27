module

public import Security.Contracts
public import Spec.Plain.Circuit
public import Spec.Mldsa.Circuit.Deployed
public import Spec.Mldsa.Circuit.Index

/-!
# ML-DSA-87's deployed index commitment, decided

`deployedIndexCheck ()`: leanPCS's commitment with Keccak-f[1600] (`Security.Contracts.keccakCommitment`) of the index
words of the circuit for OpenSSL's key (`Spec.Plain.plainIndexWords (paddedSigma (deployed ()).1)`, `2^25` words, as
v5p's game's setup commits them) is the deployed constant `Spec.Mldsa.Circuit.Data.indexCommitment` (generated from the
Rust's `circuit::setup`). `Security.Mldsa.deployedIndexCheck_iff` reads it as `Plain.Model.IndexIsDeployed`, and
`lake exe mldsa-soundness-check` evaluates it. It is apart from `Security.Mldsa` so that the runner imports neither
`Security.Plain` nor `Security.Membership`, whose compiled constants are evaluated when a program importing them
starts.
-/

@[expose] public section

namespace Security.Mldsa

open Spec.Membership Spec.Mldsa.Circuit

/-- **The deployed index commitment decided** (`deployedIndexCheck_iff`: `Plain.Model.IndexIsDeployed` at the circuit
for OpenSSL's key), a function of `()` so that no program importing this module evaluates it when it starts. -/
def deployedIndexCheck (_ : Unit) : Bool :=
  decide (Security.Contracts.keccakCommitment Spec.Plain.plainIndexShape
    (Spec.Plain.plainIndexWords (paddedSigma (deployed ()).1)) = some Spec.Mldsa.Circuit.Data.indexCommitment)

end Security.Mldsa

end
