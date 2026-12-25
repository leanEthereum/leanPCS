/-
  LeanPcs.Protocol.Compile.Prover

  The honest prover's proof-of-work search over `Id`, and the check its nonce passes.
-/

module

public import LeanPcs.Protocol.Compile.Prog
public import Spec.Prover.Run
import LeanPcs.Protocol.KeccakHash
public import Mathlib.Data.Nat.Notation
public import LeanPcs.Protocol.OpenPruned
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The proof-of-work search

The proof of work is `grind` (`crates/prover/fiat_shamir_prover/src/lib.rs`): the smallest `u64`
nonce `n`, as the scalar with limbs `(n, 0, 0)` (`Spec.Prover.nonceOf`), which absorbed as a
nonce makes the low `bits` bits of the permutation's fourth lane zero. Here the search is bounded by a
`fuel`: nonces `0, …, fuel - 1` (`findNonce`), and the nonce it finds passes the check the verifier
makes (`powOk_of_findNonce`).
-/


open Spec.Verifier.Compile

namespace LeanPcs.Protocol.Compile

open _root_.Spec.Field Spec.Keccak Spec.LeanIsa LeanPcs.Protocol.KeccakHash
open Spec.Prover (nonceOf)

@[expose] public section

/-! ## The search -/

section Prover

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

/-- The proof of work of a nonce at the sponge `sp`: the nonce absorbed with tag `4` and
permuted, the permutation's fourth lane; and the sponge after it, with the waiting challenge
(`absorbNonce`, what `run` checks at a `grind` node). -/
def powStep (sp : Sponge) (n : E) : UInt64 × Sponge := Id.run (absorbNonce (m := Id) F sp n)

/-- A nonce passes the search: its proof of work passes `powOk`. -/
def nonceOk (bits : ℕ) (sp : Sponge) (n : E) : Bool := powOk bits (powStep F sp n).1

/-- The proof-of-work search (`grind`): the smallest `n < fuel` whose proof of work passes
`powOk`, if any. -/
def findNonce (bits : ℕ) (sp : Sponge) (fuel : ℕ) : Option E :=
  ((List.range fuel).find? fun n ↦ nonceOk F bits sp (nonceOf n)).map nonceOf

end Prover

section Simulation

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

/-- The proof-of-work search returns a nonce that passes the check `run` makes. -/
theorem powOk_of_findNonce {bits : ℕ} {sp : Sponge} {fuel : ℕ} {n : E}
    (hn : findNonce F bits sp fuel = some n) : powOk bits (powStep F sp n).1 = true := by
  unfold findNonce at hn
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hn
  have h := List.find?_some hm
  exact h

end Simulation

end
end LeanPcs.Protocol.Compile
