-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.Defs

/-!
# The merge hazard's game

**`hazardExperiment`**: π1's setup committed over the random permutation, the adversary given its commitment (its
calls recorded), then the verifier's prefix before its merges (`relsWith`) over the random permutation, at the
contract's IV, on the attempt's public input (32 bytes) and stream. **`HitsHazard`**: the prefix completes and its `t`
is a root of `Z_bad` (`zbAt`).
-/

@[expose] public section

open Security

namespace Pi1.Hazard

open Spec Spec.Pi1 Spec.Field Spec.LeanIsa Security.Pi1

/-- **The merge hazard's game**: the setup, the adversary given its commitment, then the verifier's prefix before its
merges over the random permutation, on a 32-byte public input (π2's frames carry 32 bytes; the seed hashes the
public input, so the calls are bounded only on bounded inputs); `none` otherwise or if the setup has no commitment. -/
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
