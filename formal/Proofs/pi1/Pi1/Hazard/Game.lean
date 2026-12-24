-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.Defs

/-!
# The merge hazard's game

**`hazardExperiment`**: π1's setup committed over the random permutation, the adversary given its commitment (its
calls recorded), then, on a public input of 32 bytes (as π1's, and as π2 takes it), the verifier's prefix before its
merges (`relsWith`) over the random permutation, at the contract's IV, on the attempt's public input and stream (the
prefix hashes the public input into its seed: on longer ones its calls are not bounded). **`HitsHazard`**: the prefix completes and its `t` is a root of
`Z_bad` (`zbAt`).
-/

@[expose] public section

namespace Pi1.Hazard

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics Security.Pi1

/-- **The merge hazard's game**: the setup, the adversary given its commitment, then the verifier's prefix before its
merges over the random permutation on a 32-byte public input; `none` if the setup has no commitment or the public
input is not of 32 bytes. -/
def hazardExperiment (deployment : Deployment) (adversary : Adversary) :
    Rpm.Comp (Option (Except Error (RelsOut E) × KeccakChannel)) := do
  let (commitment, _) ← setup deployment
  match commitment with
  | none => return none
  | some commitment =>
    let (attempt, _) ← Security.Frame.recorded (adversary commitment)
    if attempt.publicInput.length = 32 then
      let iv ← contractIvWith Rpm.queryPermutation deployment.shape deployment.programIv commitment
      some <$> relsWith Rpm.queryPermutation deployment.shape iv attempt.publicInput attempt.stream
    else return none

/-- **The merge hazard is hit**: the prefix completes, and its `t` is a root of `Z_bad`. -/
def HitsHazard (deployment : Deployment) (o : Option (Except Error (RelsOut E) × KeccakChannel)) : Prop :=
  ∃ x out, o = some x ∧ x.1 = .ok out ∧ zbAt deployment.shape out = 0

end Pi1.Hazard

end
