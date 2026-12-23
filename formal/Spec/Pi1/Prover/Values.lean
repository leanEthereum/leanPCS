module

public import Spec.Pi1.Prover.Quotients

/-!
# π1-rec4's prover: the values at `t`

`crates/leanvm/univariate/src/prover/prove.rs` step 7: each table's sent columns and the fingerprints the verifier
cannot compute, the memory's final count, address and pull fingerprint, the bytecode's final count and pull
fingerprint, the heap's and the constraint quotient's values, at `t`'s digits, from the stacks.

STUB(WP-π1c fork Q): `valuesAt` is a placeholder.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics

/-- **The values at `t`**, in the verifier's order, from `C1`'s, the setup's and `C2`'s words, the bus's `α` and `β`.
STUB. -/
def valuesAt (_trace : Trace) (_c1 _setup : Array K) (_c2 : C2Data) (_alphas : List E) (_beta _t : E) : List E := []

end Spec.Pi1

end
