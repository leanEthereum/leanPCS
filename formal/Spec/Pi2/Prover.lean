module

public import Spec.Pi2.Verifier
public import Spec.Schemes.LeanPcsProver

/-!
# π2v10: the honest prover

`crates/leanvm/rec/src/pi2/prover.rs`, for completeness.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Semantics

/-- **A proof**: the transcript (π1's claim hashes, then π2's stream), and each own claim's bytes with its opening. -/
structure Proof where
  transcript : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-- The honest prover of a fold at the deployment over `π` (`prover::prove`, `prover::open`), on π1's public input,
stream and claims: its Fiat–Shamir and its claims' hashes through `π`. STUB(WP-RC): a placeholder that proves
nothing; the transcription of `crates/leanvm/rec/src/pi2/prover.rs` (the witness by the compiler, `Q` by the linear
copy argument, the sumcheck's rounds, leanPCS's commitments and openings by `Spec.Schemes.LeanPcsProver`) is WP-RC's. -/
def proveWith {m : Type → Type} [Monad m] (_π : KeccakState → m KeccakState) (_fold : Fold)
    (_publicInput _pi1Stream : Bytes) (_pi1Claims : List Bytes) : m (Option Proof) :=
  pure none

/-- The honest prover at the deployed chain. STUB(WP-RC) -/
def prove (fold : Fold) (publicInput pi1Stream : Bytes) (pi1Claims : List Bytes) : Option Proof :=
  Id.run (proveWith (fun s ↦ pure (keccakF1600 s)) fold publicInput pi1Stream pi1Claims)

end Spec.Pi2

end
