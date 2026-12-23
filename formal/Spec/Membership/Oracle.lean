module

public import Spec.Frame.Oracle
public import Spec.Membership.Prover
public import Spec.Membership.Data.Index

/-!
# Membership over a permutation

The verifier and the honest prover over a permutation `π` in any monad, as leanPCS's are (`LeanPcs.verifyWith`), for
the games of `Security.Membership`: every Keccak-256 call (the transcript, `h40`) and every SHAKE256-320 call (leanPCS's
trees) goes through `π`. With `π` Keccak-f[1600] in `Id` and the deployed index commitment they are `Verifier.lean`'s
and `Prover.lean`'s functions (`Security.Contracts.MembershipModelIsDeployed`).

STUB(WP-S2), added by WP-Sec: the Spec package of membership gives these names their bodies (and may define the pure
names through them, `verifyFrame input = (verifyFrameWith keccakPermutation Data.indexCommitment input).map
pcsStatement` in `Id`); the signatures are what the games need.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters LeanVM.Semantics

/-- The index commitment's shape: `σ_u`'s then `σ_v`'s coefficients at leanPCS's rate (`Index::commitment`).
STUB(WP-S2) -/
def indexShape : LeanPcs.Shape := ⟨24, Frame.logInvRate⟩

/-- The index's committed words (`Index::commitment`'s table). STUB(WP-S2) -/
opaque indexWords : Vector K (2 ^ indexShape.n)

/-- **The PIOP contract's function over `π`**, at the index commitment `index`: on `claim ‖ transcript`, the three
claims' bytes (`W`'s, the index's, `T`'s), whose `pcs_statement` the contract returns, or `none` where it reverts
(`v5z::verifier::verify_frame`). STUB(WP-S2) -/
opaque verifyFrameWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (index : LeanPcs.Commitment)
    (input : Bytes) : m (Option (List Bytes)) := pure none

/-- **The honest prover over `π`**, its coins drawn by `draw stream count` (`count` words of the ChaCha12 stream
`stream` when deployed, `Randomness::derive`): the frame's transcript and the three claims with their openings, or
`none` (`v5z::prover::prove`). It commits the index itself. STUB(WP-S2) -/
opaque proveWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (draw : UInt64 → Nat → m (List K))
    (statement : Statement) (witness : Witness) : m (Option Proof) := pure none

end Spec.Membership

end
