module

public import LeanPCS.Security.Frame
public import LeanPCS.Spec.Pi2.Verifier

/-!
# π2's frame on a recorded verifier

The parts of π2's statements that do not depend on the inner proof that π2 verifies. `Security.Middle` states the
chain with them. They are the setups (the inner proof's fixed table and π2's `σ`), the statement that π2's contract
returns, the frame's message, π2's soundness bound, the `h40` inputs that a frame's statement compares, and π2's
completeness bound. In the random-permutation model (`LeanPCS/Security/Rpm.lean`) both setups are leanPCS commitments
over the permutation, and π2's transcript and each opening call it. The `h40` hashes that π2's circuit computes are
Keccak-f[1600] itself.
-/

@[expose] public section

namespace LeanPCS.Security.Recursion

open Spec

/-- **The setups**: the inner proof's fixed commitment, π2's commitment of `σ`, and the calls they made. -/
structure Setup where
  fixed : Spec.LeanPcs.Commitment
  pi2 : Spec.LeanPcs.Commitment
  log : Rpm.Log
  deriving Inhabited

/-- **The statement π2's contract returns** on a reduction (`Spec.Pi2.Instance.verifyFrameWith`'s), at
Keccak-f[1600]: `pcs_statement` of the inner claim hashes that the stream carries and of the claims that the instance
encodes. -/
def statementOf (inst : Spec.Pi2.Instance) (reduced : Spec.Pi2.Reduced) : Bytes :=
  Spec.Frame.statementOfHashes (reduced.hashes ++ (inst.claims reduced).map Spec.Frame.claimHash)

/-- The frame's message, the inner proof's public input. -/
def publicInputOf (data : Bytes) : Bytes := ((Spec.Frame.resolvedClaim data).map (·.msg)).getD []

/-- An adversary: given the setups, a frame and its openings, with coins, `π` and `π⁻¹`. -/
abbrev Adversary : Type := Setup → Rpm.Comp Frame.Attempt

/-- What a knowledge-soundness experiment outputs: the frame, the calls of the setups and the adversary, the verdict,
the setups (the default where a setup has no commitment). -/
structure Outcome where
  attempt : Frame.Attempt
  log : Rpm.Log
  accepted : Bool
  setup : Setup

/-- **π2's rounds a call**: the challenges of π2's Fiat–Shamir chain in their bad sets, the rounds summed, each over
the two words a commitment can be read as (the sole candidate of the word under its root, leanPCS's level `0` being
in the unique-decoding regime, in each of two readings of the word): `2^29 + 2^14` (the copy argument's `α` and `γ`,
`t`'s identity of degree at most `4N + 1`), and a leaf's start and the stream's answers: `(2^29 + 2^15) / 2^192`,
`2^-163.0`, in both folds. -/
def pi2RoundError : Spec.Pi2.Fold → Rat
  | .values => (2 ^ 29 + 2 ^ 15) / 2 ^ 192
  | .block => (2 ^ 29 + 2 ^ 15) / 2 ^ 192

/-- **π2's bound** at `Q` calls of `π`, `π⁻¹`: its rounds summed and `3 · 2^-160` for the openings (leanPCS's
extraction of π2's own three claims, the frame's last three, and of the setups' honest commitments) a call, charged on
the adversary's calls and `2^42` more (the setups' two commitments and π2's setup's honest opening, the verifier's,
the block's), and the collisions (the transcript's 40-byte states, leanPCS's digests):
`(Q + 2^42) (pi2RoundError fold + 3 / 2^160) + (Q + 2^42)² / 2^315`: 157.1 bits as `−log₂ sup min(1, ε)/T`,
`T = Q + 2^42`, in both folds (the linear terms alone, 158.36 bits). -/
def pi2Bound (fold : Spec.Pi2.Fold) (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 42) * (pi2RoundError fold + 3 / 2 ^ 160) + ((Q : Rat) + 2 ^ 42) ^ 2 / 2 ^ 315

/-- **An `h40` collision** at Keccak-f[1600]: a tag and two different inputs of one `h40` (each `h40` is one
SHAKE256-320 call, `Spec.Frame.h40_eq`). -/
def H40Collision (c : Bytes × Bytes × Bytes) : Prop :=
  c.2.1 ≠ c.2.2 ∧ Spec.Frame.h40 c.1 c.2.1 = Spec.Frame.h40 c.1 c.2.2

/-- **The `h40` inputs a frame's statement compares** (`statementOf` against the block's `pcs_statement`): the
statement's, of the declared claims' hashes and of those π2's contract hashes (the stream's inner claim hashes, then
its own claims'); then each declared claim against the claim π2's contract hashes at its place, π2's own claims the
last ones: those before them against the inner proof's hashed claims `innerClaims`, then π2's own. -/
def h40Inputs (inst : Spec.Pi2.Instance) (reduced : Spec.Pi2.Reduced) (declared innerClaims : List Bytes) :
    List (Bytes × Bytes × Bytes) :=
  let k := declared.length - (inst.claims reduced).length
  (Spec.Frame.statementTag, Spec.Frame.statementInput (declared.map Spec.Frame.claimHash),
      Spec.Frame.statementInput (reduced.hashes ++ (inst.claims reduced).map Spec.Frame.claimHash)) ::
    ((declared.take k).zip (innerClaims.take reduced.hashes.length) ++ (declared.drop k).zip (inst.claims reduced)).map
      fun (x, y) ↦ (Spec.Frame.claimTag, x, y)

/-- **π2's completeness bound** of a fold at `Q` calls of the adversary, the honest run's calls (the setups', the
provers' and the frame check's: at most `2^35`) added to the adversary's: `(Q + 2^35) / 2^160 + (Q + 2^35)² / 2^317`
for π2's run's degenerate challenges (a fresh answer in a bad set, or a collision of the permutation's answers, the
transcript's 40-byte states included), and leanPCS's completeness for π2's own openings:
`(Q + 2^35) / 2^160 + (Q + 2^35)² / 2^317 + ownClaims · Security.LeanPcs.completenessBound (Q + 2^35)`. -/
def completenessBound (fold : Spec.Pi2.Fold) (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 35) / 2 ^ 160 + ((Q : Rat) + 2 ^ 35) ^ 2 / 2 ^ 317 +
    (fold.ownClaims : Rat) * Security.LeanPcs.completenessBound (Q + 2 ^ 35)

end LeanPCS.Security.Recursion

end
