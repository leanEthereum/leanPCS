module

public import Spec.Pi1.Prover.Trace

/-!
# π1-rec4's prover: `C1`'s stack

`crates/leanvm/univariate/src/prover/{columns,stack}.rs` (`c1_polys`, `Stack::filled`) and `prove.rs` step 1: every
column of `C1` in basis `B` at its block of `c1_columns`' layout (`q_flock` as its words, the tables' columns, the
counters' inverses, the memory's four columns, the bytecode's final counts), zero elsewhere.

STUB(WP-π1c fork T): `c1Words` is a placeholder.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics

/-- **`C1`'s commitment's shape** at a shape: its stack's variables, at leanPCS's rate. -/
def c1Shape (shape : Shape) : LeanPcs.Shape := ⟨(StackLayout.new (c1Columns shape)).vars, Frame.logInvRate⟩

/-- **`C1`'s words** of a placed trace and `q_flock`'s words. STUB. -/
def c1Words (trace : Trace) (_z : Array K) : Vector K (2 ^ (c1Shape trace.shape).n) := Vector.replicate _ 0

end Spec.Pi1

end
