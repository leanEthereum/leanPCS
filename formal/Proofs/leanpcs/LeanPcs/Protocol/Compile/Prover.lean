/-
  LeanPcs.Protocol.Compile.Prover

  The honest prover's proof-of-work search over `Id`, and the check its nonce passes.
-/

module

public import LeanPcs.Protocol.Compile.Prog
public import Spec.Prover.Run
import LeanVM.Protocol.KeccakHash
public import Mathlib.Data.Nat.Notation
public import LeanPcs.Protocol.OpenWithHash
public import LeanPcs.Field
public import LeanVM.Facts.Lanes
public import LeanVM.Semantics.Lemmas
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import LeanVM.Protocol.OpenPruned
public import LeanVM.Facts.LanesOf
public import LeanVM.Protocol.Compile.Prover

/-!
# The proof-of-work search

The proof of work is `grind` (`crates/prover/fiat_shamir_prover/src/lib.rs`): the smallest `u64`
nonce `n`, as the scalar with limbs `(n, 0, 0)` (`LeanVM.Prover.nonceOf`), which absorbed as a
nonce makes the low `bits` bits of the permutation's fourth lane zero. Here the search is bounded by a
`fuel`: nonces `0, …, fuel - 1` (`findNonce`), and the nonce it finds passes the check the verifier
makes (`powOk_of_findNonce`).
-/

open LeanVM.Protocol.Compile

namespace LeanPcs.Protocol.Compile
open LeanVM.Protocol

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)

@[expose] public section

/-! ## The search -/

section Prover

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

/-- The proof-of-work search (`grind`): the smallest `n < fuel` whose proof of work passes
`powOk`, if any. -/
def findNonce (bits : ℕ) (sp : Sponge) (fuel : ℕ) : Option E :=
  ((List.range fuel).find? fun n ↦ nonceOk F bits sp (LeanVM.Prover.nonceOf n)).map LeanVM.Prover.nonceOf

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
