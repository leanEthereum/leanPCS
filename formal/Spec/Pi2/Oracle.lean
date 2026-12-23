module

public import Spec.Frame.Oracle
public import Spec.Pi1.Oracle
public import Spec.Pi2.Prover
public import Spec.Pi2.Contract
public import Spec.Pi2.Data.Setup
public import Spec.Recursion

/-!
# π2v10 over a permutation

π2's verifier and honest prover of each fold over a permutation `π` in any monad, for the games of
`Security.Recursion`. π2's own transcript, its commitments and openings go through `π`; what π2's circuit computes
(π1's Fiat–Shamir, the hashes `h40("leanPCS-claim", ·)` of π1's three claims) is Keccak-f[1600] itself, as the circuit
states it. With `π` Keccak-f[1600] in `Id` and the deployed constants the verifier is `Verifier.lean`'s `verifyFrame`.

STUB(WP-S4), added by WP-Sec: the Spec package of π2 gives these names their bodies; the signatures are what the games
need.
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Parameters LeanVM.Semantics

/-- The setup commitment's shape of a fold: `σ`'s coefficients alone (`stack_vars`). STUB(WP-S4) -/
opaque setupShape (fold : Fold) : LeanPcs.Shape := ⟨0, Frame.logInvRate⟩

/-- The setup's committed words of a fold: `σ`'s coefficients of the circuit compiled from π1's recorded graph at π1's
shape and setup commitment (`Setup::commit`). STUB(WP-S4) -/
opaque setupWords (fold : Fold) (pi1Shape : Pi1.Shape) (pi1Setup : LeanPcs.Commitment) :
    Vector K (2 ^ (setupShape fold).n) := Vector.replicate _ 0

/-- The shape of π2's witness commitment `W` of a fold (`stack_vars`). STUB(WP-S4) -/
opaque witnessShape (fold : Fold) : LeanPcs.Shape := ⟨0, Frame.logInvRate⟩

/-- `W`'s commitment as a frame's transcript names it (its root and out-of-domain answer), if the transcript is long
enough. STUB(WP-S4) -/
opaque witnessCommitment (fold : Fold) (transcript : Bytes) : Option LeanPcs.Commitment

/-- **π1's stream as π2's witness holds it**: decoded from `W`'s words at π1's shape (the cells the circuit's plan
gives π1's calldata, `circuit::plan`). STUB(WP-S4) -/
opaque pi1StreamOf (fold : Fold) (pi1Shape : Pi1.Shape) (words : Vector K (2 ^ (witnessShape fold).n)) : Bytes

/-- The program IV of the deployed aggregation program, which the deployed contracts' circuits bind. STUB(WP-S4) -/
opaque deployedProgramIv : Bytes

/-- The deployed setup commitment of a fold (`Data.setupD8t`, `Data.setupS32`). -/
def Fold.setup : Fold → LeanPcs.Commitment
  | .values => Data.setupD8t
  | .sumcheck => Data.setupS32

/-- **The PIOP contract's function of a fold over `π`**, at π1's shape, program IV and setup commitment and π2's setup
commitment: on `claim ‖ transcript`, the reduction (π1's three claim hashes, π2's own claims), whose
`Reduced.statement` the contract returns, or `none` where it reverts. STUB(WP-S4) -/
opaque verifyFrameWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (fold : Fold)
    (pi1Shape : Pi1.Shape) (programIv : Bytes)
    (pi1Setup pi2Setup : LeanPcs.Commitment) (input : Bytes) : m (Option Reduced) := pure none

/-- **The honest prover of a fold over `π`**, on π1's proof (the public input, the stream and π1's three claims): the
transcript and π2's own claims with their openings, or `none` (`pi2::prover::prove`). STUB(WP-S4) -/
opaque proveWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (fold : Fold) (pi1Shape : Pi1.Shape)
    (programIv : Bytes) (pi1Setup pi2Setup : LeanPcs.Commitment)
    (publicInput pi1Stream : Bytes) (pi1Claims : List Bytes) : m (Option Proof) := pure none

end Spec.Pi2

end
