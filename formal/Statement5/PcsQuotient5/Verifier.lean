-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Transcribed from `crates/membership/quotient/src/v5z/verifier.rs` (`verify`, `Openings`, `verify_openings`). The
-- opening check is `formal/Statement`'s (`PcsQuotient.pcsOpeningWith`, the EIP's PCS claim on leanerVM's WHIR
-- verifier, branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0).
import PcsQuotient5.Reduction
import PcsQuotient.Verifier

/-!
# v5c's verifier

**The proof** (`Proof5`): the reduction's proof (`V5zCore.ReductionProof5`) and three plain WHIR openings, one a
claim (`PcsQuotient.Openings`): the witness claim on `W`, the wiring claim on the index, the copy claim on `T`, in the
order of `Claims::on`. **The verifier** (`verifyWith5`): the reduction (`reduceWith5`), then each opening against its
commitment (`PcsQuotient.checkAllWith`), stopping at the first that fails. `W` and `T` are opened exactly once each
(`V5Z.md` §2: the zero-knowledge theorems cover one opening a commitment).
-/

namespace PcsQuotient5

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash PcsQuotient

/-- **A v5z proof**: the reduction's proof and the three openings. -/
structure Proof5 where
  reduction : V5zCore.ReductionProof5
  openings : Openings

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **The verifier** over the permutation `F`, on a circuit of `2^logRows` rows committed as `index`: the claims of
the reduction, then the three openings in the Rust's order. -/
def verifyWith5 (logRows : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) : m Bool := do
  match ← reduceWith5 F logRows index stmt proof.reduction with
  | none => return false
  | some r => checkAllWith F (r.checks index proof.openings)

end With

/-- **The deployed verifier**, over Keccak-f[1600]. -/
def verify5 (logRows : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) : Bool :=
  Id.run (verifyWith5 (m := Id) (fun s ↦ pure (keccakF1600 s)) logRows index stmt proof)

end PcsQuotient5
