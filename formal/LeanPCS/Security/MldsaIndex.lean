module

public import LeanPCS.Security.Contracts
public import LeanPCS.Spec.Plain.Circuit
public import LeanPCS.Spec.Mldsa.Circuit.Deployed
public import LeanPCS.Spec.Mldsa.Circuit.Index

/-!
# ML-DSA-87's deployed index commitment, decided

`deployedIndexCheck ()`: leanPCS's commitment with Keccak-f[1600] (`Security.Contracts.keccakCommitment`) of the index
words of the circuit for OpenSSL's key (`Spec.Plain.plainIndexWords (deployedSigma ())`, `2^24` words, as v5p's game's
setup commits them) is the deployed constant `Spec.Mldsa.Circuit.Data.indexCommitment` (generated from the Rust's
`circuit::setup`). `Security.Mldsa.deployedIndexCheck_iff` reads it as `Security.Mldsa.IndexIsDeployed`, and
`lake exe mldsa-soundness-check` evaluates it, as `deployedIndexCheckOf σ` on the `σ` it computes once
(`deployedIndexCheck () = deployedIndexCheckOf (deployedSigma ())` by definition). It is apart from `Security.Mldsa` so
that the runner imports neither `Security.Plain` nor `Security.Membership`, whose compiled constants are evaluated when
a program importing them starts.
-/

@[expose] public section

namespace LeanPCS.Security.Mldsa

open Spec.Membership Spec.Mldsa.Circuit

/-- **The index commitment of a padded wiring `σ` is the deployed one**: leanPCS's commitment with Keccak-f[1600] of
`plainIndexWords σ` is `Spec.Mldsa.Circuit.Data.indexCommitment`. -/
def deployedIndexCheckOf (sigma : Array Nat) : Bool :=
  decide (Security.Contracts.keccakCommitment Spec.Plain.plainIndexShape (Spec.Plain.plainIndexWords sigma) =
    some Spec.Mldsa.Circuit.Data.indexCommitment)

/-- **The deployed index commitment decided** (`deployedIndexCheck_iff`: `IndexIsDeployed`), at the circuit for
OpenSSL's key; a function of `()` so that no program importing this module evaluates it when it starts. -/
def deployedIndexCheck (_ : Unit) : Bool := deployedIndexCheckOf (deployedSigma ())

end LeanPCS.Security.Mldsa

end
