module

public import Spec.Pi2.Contract
public import Spec.Schemes.LeanPcsProver

/-!
# π2v10: the honest prover

`crates/leanvm/rec/src/pi2/prover.rs` (`Setup`, `prove`, `open`) and `crates/leanvm/rec/src/circuit/plan.rs`: the
setup's committed words, the honest prover, and where π2's witness holds π1's stream. For completeness and for the
recursion's extractor.

What is marked `STUB(WP-…)` is a placeholder, which the named work package replaces by the transcription of the Rust,
keeping the name.
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Parameters LeanVM.Semantics

/-- **The setup's committed words** of a circuit (`Setup::new`): `σ`'s novel-basis coefficients (`B`), `2^m` words,
in its stack. STUB(WP-RC): the interpolation of `σ`'s points `ω_(σ(i))` is the honest prover's, not yet
transcribed. -/
opaque setupWords (c : Circuit) : Vector K (2 ^ c.setupShape.n) := Vector.replicate _ 0

/-- **π1's stream as π2's witness holds it**: decoded from `W`'s words (the cells the circuit's plan gives π1's
calldata bits, `circuit::plan`), for the recursion's extractor. STUB(WP-R): the plan's cell map is not yet
transcribed. -/
opaque pi1StreamOf (inst : Instance) (words : Vector K (2 ^ inst.circuit.witnessShape.n)) : Bytes

/-- **A proof**: the transcript (π1's claim hashes, then π2's stream), and each own claim's bytes with its opening. -/
structure Proof where
  transcript : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-- **The honest prover** of an instance over `π` (`prover::prove`, `prover::open`), on π1's public input, stream and
claims: its Fiat–Shamir and its claims' hashes through `π`. STUB(WP-RC): a placeholder that proves nothing; the
transcription of `crates/leanvm/rec/src/pi2/prover.rs` (the witness by the compiler, `Q` by the linear copy argument,
the sumcheck's rounds, leanPCS's commitments and openings by `Spec.Schemes.LeanPcsProver`) is WP-RC's. (WP0's
signature took the fold; the prover needs the instance, as the verifier.) -/
def proveWith {m : Type → Type} [Monad m] (_π : KeccakState → m KeccakState) (_inst : Instance)
    (_publicInput _pi1Stream : Bytes) (_pi1Claims : List Bytes) : m (Option Proof) :=
  pure none

/-- The honest prover of a fold at the deployment, at the deployed chain. STUB(WP-RC) -/
def prove (fold : Fold) (publicInput pi1Stream : Bytes) (pi1Claims : List Bytes) : Option Proof :=
  Id.run (proveWith keccakPerm (referenceInstance fold) publicInput pi1Stream pi1Claims)

end Spec.Pi2

end
