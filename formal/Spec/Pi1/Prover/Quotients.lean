module

public import Spec.Pi1.Prover.Columns

/-!
# π1-rec4's prover: the heap, the quotients and `C2`'s stack

`crates/leanvm/univariate/src/prover/{bus,fingerprint,prints,quotients,poly}.rs` and `prove.rs` steps 4–6: the bus's
leaves and product heap (its root the state boundary's ratio), the tree quotient, the tables' and the memory's and
the bytecode's leaf quotients, the constraint quotient (`Q_W`), each chunked (`chunks`), and `C2`'s words in basis `B`
at their blocks of `c2_columns`' layout.

STUB(WP-π1c fork Q): `c2Of` is a placeholder.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics

/-- **What `C2` is made of**: the constraint quotient's chunks, each leaf block's chunks (`c2_columns`' arguments),
and the stack's words (`2^vars`, its layout `StackLayout.new (c2Columns h constraintChunks leafChunks)`). -/
structure C2Data where
  constraintChunks : List Nat
  leafChunks : List (Nat × List Nat)
  words : Array K
  deriving Inhabited

/-- `C2`'s stack layout. -/
def C2Data.layout (shape : Shape) (c2 : C2Data) : StackLayout :=
  StackLayout.new (c2Columns shape.heap.h c2.constraintChunks c2.leafChunks)

/-- **`C2`'s commitment's shape**. -/
def c2Shape (shape : Shape) (c2 : C2Data) : LeanPcs.Shape := ⟨(c2.layout shape).vars, Frame.logInvRate⟩

/-- **`C2`** of a placed trace, `q_flock`'s words, the bus's `α` (`c, c², c⁴, c⁸`), `β` and the constraints' `γ`; or
`none` when the bus does not balance or a quotient's degree is not below the verifier's count. STUB. -/
def c2Of (_trace : Trace) (_z : Array K) (_alphas : List E) (_beta _gamma : E) : Option C2Data := none

end Spec.Pi1

end
