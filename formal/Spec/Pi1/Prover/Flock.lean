module

public import Spec.Pi1.Prover.Trace
public import Spec.Pi1.Prover.Writer

/-!
# π1-rec4's prover: Flock on the Keccak-f block

`crates/leanvm/univariate/src/prover/{trace,flock}.rs` (`Trace::keccak_flock`, `flock::prove`) and
`crates/leanvm/flock` (leanVM `42422001`'s Flock prover: `keccak::generate_witness_z_and_lincheck`, the zerocheck with
a univariate skip of 3 and `EqPoint::Squares`, the lincheck's 11 rounds, the 64 slices): `q_flock`'s words (the
Keccak-f blocks of the placed `SHA3` rows) and the prover's messages, as `Spec.Pi1.verifyWalked` reads them.

STUB(WP-π1c fork F): `qflockOf` and `flockProve` are placeholders.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics

/-- **`q_flock`'s words** (`Trace::keccak_flock`'s `z`): one Keccak-f block a placed `SHA3` row, `2^11` words a
block, its input port the row's input lanes with `END_BIT` added to lane 16. STUB. -/
def qflockOf (_trace : Trace) : Array K := #[]

/-- **Flock's prover** (`flock::prove`) at `logN = 17 + h_SHA3` variables, over `π`, from the zerocheck's first eq
coordinate `eqFirst` (drawn before), on `q_flock`'s words: the zerocheck, the lincheck, the slices, written as
`verifyWalked` reads them; the slices' point and values, or `none`. STUB. -/
def flockProve {m : Type → Type} [Monad m] (_π : KeccakState → m KeccakState) (_logN : Nat) (_eqFirst : E)
    (_z : Array K) : WriterM m (Option (List E × List E)) :=
  pure none

end Spec.Pi1

end
