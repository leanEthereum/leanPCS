module

public import Spec.Pi1.Prover.Trace

/-!
# π1-rec4's prover: `C1`'s stack

`crates/leanvm/univariate/src/prover/{columns,stack}.rs` (`c1_polys`, `Column::novel_only`, `Stack::filled`) and
`prove.rs` step 1: `C1`'s words, each column at its block of `c1_columns`' layout (`StackLayout.new`), zero elsewhere:

* `q_flock` as its words (`Fill::Raw`);
* every table's columns, each table's counters' inverse column (`z_T(i)⁻¹`, `z_T(i)` the product of row `i`'s
  counters, `0` at `0`), the memory's four columns and the bytecode's final counts, each in basis `B` (`Fill::Sums`
  of its novel coefficients: `bCoefficients`).
-/

@[expose] public section

namespace Spec.Pi1.Prover

open LeanVM.Parameters LeanVM.Semantics Spec.KeccakVm

/-- **`C1`'s commitment's shape** at a shape: its stack's variables, at leanPCS's rate. -/
def c1Shape (shape : Shape) : LeanPcs.Shape := ⟨(StackLayout.new (c1Columns shape)).vars, Frame.logInvRate⟩

/-- **Table `t`'s counters' inverse column** (`c1_polys`): row `i`'s counters' product, inverted (`0` stays `0`). -/
def inverseColumn (trace : Trace) (t : Nat) : Array K :=
  let columns := trace.tables.getD t #[]
  let counters := (tables.getD t default).countColumns
  Array.ofFn (n := 2 ^ trace.shape.heights.getD t 0) fun i ↦
    (counters.foldl (fun acc c ↦ acc * (columns.getD c #[]).getD i.val 0) 1)⁻¹

/-- **A `C1` column's words** at its block of `2^vars` words: `q_flock`'s words as they are, every other column's `B`
coefficients. -/
def c1ColumnWords (trace : Trace) (z : Array K) (column : Column) (vars : Nat) : Array K :=
  match column with
  | .qflock => z
  | .table t c => bCoefficients vars ((trace.tables.getD t #[]).getD c #[])
  | .inverse t => bCoefficients vars (inverseColumn trace t)
  | .memory k => bCoefficients vars (trace.memory.getD k #[])
  | .bytecodeFinal => bCoefficients vars trace.bytecodeFinal
  | _ => #[]

/-- **A stack's words** (`Stack::filled`): each block's words at its offset, zero elsewhere. -/
def fillStack (n : Nat) (blocks : List (Nat × Array K)) : Vector K (2 ^ n) :=
  let words := blocks.foldl (fun (a : Array K) (offset, block) ↦
    block.zipIdx.foldl (fun a (x, j) ↦ a.set! (offset + j) x) a) (Array.replicate (2 ^ n) 0)
  Vector.ofFn fun i ↦ words.getD i.val 0

/-- **`C1`'s words** of a placed trace and `q_flock`'s words. -/
def c1Words (trace : Trace) (z : Array K) : Vector K (2 ^ (c1Shape trace.shape).n) :=
  let layout := StackLayout.new (c1Columns trace.shape)
  fillStack layout.vars (layout.blocks.map fun (column, _, vars, offset) ↦
    (offset, (c1ColumnWords trace z column vars).extract 0 (2 ^ vars)))

end Spec.Pi1.Prover

end
