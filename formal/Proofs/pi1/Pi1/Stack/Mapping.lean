-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Ported from b928045d:formal/legacy/UniStatement/UniStatement/Mapping.lean (`mleK`, `basisValue`, `c1Block`, `rowPosition`)
-- and b928045d:formal/legacy/UniKeccak/UniKeccak/Mapping.lean (`kvColumn`, `kvStack`), onto `Spec.Pi1`'s `C1` layout
-- (`StackLayout.new (c1Columns shape)`) and `KeccakVmProofs`' instance (`KeccakVm.KeccakIsa`); `column_kvStack` follows
-- `KeccakArith.column_stackOf`. The basis-B encoding is `crates/leanvm/univariate`'s (`docs/leanvm/univariate/SPEC.md`
-- §2).
module

public import Spec.Pi1.Verifier
public import KeccakVmProofs

/-!
# `C1`'s words as the Keccak VM's stack

The verifier's `C1` holds the tables' columns as **coefficients** in the basis `B` (SPEC.md §2) on its own stack
(`c1Layout`: `StackLayout.new (c1Columns shape)`); the Keccak VM's relation (`KeccakVm.KvHolds`) is about one stack of
values in `KeccakVm.keccakIsaInstance`'s layout. The map:

* `basisValue c r x`: the value at `ω_x` of the column whose `2^r` basis-`B` coefficients are `c`, the
  `K`-multilinear extension of `c` at the digits `w_l(ω_x) = ω_(x >> l)` (`f(t) = ĉ(w_0(t), …, w_(r−1)(t))`);
* `rowPosition count r x`: where the Keccak VM's row `x` of a table of `count` executed rows sits in `C1`: the executed
  rows at the fixed cosets of the count's set bits (`activePositions`), the padding rows at the other rows in order;
* `kvColumn`: each column of the Keccak VM's instance read off `C1` (memory limbs and final counts, the bytecode's final
  counts in basis `B`; `QFLOCK` as values, block `x` at `C1`'s block `rowPosition x`; the tables' columns in basis
  `B`, row `x` at `C1`'s row `rowPosition x`); `kvStack` stacks them as `KeccakIsa.layout` places them;
* **`column_kvStack`**: every column of `kvStack`, read back through the instance, is `kvColumn`'s.
-/

@[expose] public section

namespace Pi1.Stack

open LeanVM.Parameters
open KeccakVm.KeccakIsa (Col blocks stackOrder kappa keccakIsaμ blockOf size_blockOf blocks_fits)
open Lv42.Protocol.LeanIsa (Sizes)

/-! ## The basis-B encoding -/

/-- The `K`-multilinear extension of a table at a point of `K`, low coordinate first. -/
def mleK (table : Array K) (pt : List K) : K :=
  (pt.foldl (fun (cur : Array K) r ↦ Array.ofFn (n := cur.size / 2) fun i ↦
    let a := cur.getD (2 * i.val) 0
    let b := cur.getD (2 * i.val + 1) 0
    a + r * (a + b)) table).getD 0 0

/-- **The value at `ω_x`** of the column of `2^r` basis-`B` coefficients `c`: `ĉ(ω_x, ω_(x>>1), …)`. -/
def basisValue (c : Array K) (r x : ℕ) : K := mleK c ((List.range r).map fun l ↦ Spec.Pi1.point (x >>> l))

/-- **`C1`'s layout** at a shape (`stack_layouts`' `C1`). -/
def c1Layout (shape : Spec.Pi1.Shape) : Spec.Pi1.StackLayout := Spec.Pi1.StackLayout.new (Spec.Pi1.c1Columns shape)

/-- Column `column`'s block of a stack (its limb `0`): `2^vars` words from its offset. -/
def c1Block (layout : Spec.Pi1.StackLayout) (stack : ℕ → K) (column : Spec.Pi1.Column) : Array K :=
  match layout.limbs column with
  | (_, vars, offset) :: _ => Array.ofFn (n := 2 ^ vars) fun i ↦ stack (offset + i.val)
  | [] => #[]

/-- **Where the Keccak VM's row `x` of a table sits in `C1`**: its executed rows are its first `count` (`x < count`),
`C1`'s are at the fixed cosets of the count's set bits (`activePositions`, in order); its padding rows `x ≥ count` are
`C1`'s other rows, in increasing order (the cosets of the unset bits below `r`, highest first, then the last row
`2^r − 1`). A bijection of `[0, 2^r)` for `count ≤ 2^r`; the identity for a full table. -/
def rowPosition (count r x : ℕ) : ℕ := Id.run do
  if count = 2 ^ r then return x
  let active := decide (x < count)
  let mut y := if active then x else x - count
  for i in [0:r] do
    let b := r - 1 - i
    if count.testBit b == active then
      if y < 2 ^ b then return 2 ^ r - 2 ^ (b + 1) + y
      y := y - 2 ^ b
  return 2 ^ r - 1

/-- **The sizes of a proof**, as the Keccak VM's: the shape's memory (at least two cells) and the proof's row
counts. -/
def sizesOf (shape : Spec.Pi1.Shape) (counts : List ℕ) : Sizes :=
  ⟨max shape.logMemory 1, by omega, fun j ↦ counts.getD j.val 0⟩

/-- A stack of words read as a function, zero past its end. -/
def stackOf {n : ℕ} (words : Vector K (2 ^ n)) (i : ℕ) : K := if h : i < 2 ^ n then words[i] else 0

/-! ## The Keccak VM's columns, read off `C1` -/

variable (prog : KeccakVm.Program) (s : Sizes) (shape : Spec.Pi1.Shape) (stack : ℕ → K)

/-- **The Keccak VM's column `c`, read off a `C1` stack**, as `KeccakIsa.layout` reads it (`Vector K (2 ^ kappa c)`):
the memory's four columns and the bytecode's final counts in basis `B`; `QFLOCK`'s cell `w + 2^11 x` at `q_flock`'s
word `w + 2^11 · rowPosition x` (its blocks sit with `SHA3`'s rows); a table's row `x` at `C1`'s row `rowPosition x`
(its `s.rows` executed rows at their fixed cosets, the shape's height), read in basis `B`. -/
def kvColumn : (c : Col) → Vector K (2 ^ kappa prog s c)
  | ⟨⟨0, _⟩, i⟩ =>
    let coeffs := c1Block (c1Layout shape) stack (.memory i.val)
    Vector.ofFn fun x ↦ basisValue coeffs s.logMem x.val
  | ⟨⟨1, _⟩, _⟩ =>
    let coeffs := c1Block (c1Layout shape) stack .bytecodeFinal
    Vector.ofFn fun x ↦ basisValue coeffs prog.logSize x.val
  | ⟨⟨2, _⟩, _⟩ =>
    let values := c1Block (c1Layout shape) stack .qflock
    let hB := shape.heights.getD 5 0
    Vector.ofFn fun x ↦
      values.getD (x.val % 2 ^ KeccakVm.kWords + 2 ^ KeccakVm.kWords *
        rowPosition (s.rows 5) hB (x.val / 2 ^ KeccakVm.kWords)) 0
  | ⟨⟨j + 3, h⟩, i⟩ =>
    let coeffs := c1Block (c1Layout shape) stack (.table j i.val)
    let height := shape.heights.getD j 0
    Vector.ofFn fun x ↦ basisValue coeffs height (rowPosition (s.rows ⟨j, by omega⟩) height x.val)

/-- **The Keccak VM's stack a `C1` stack carries**: every column of `keccakIsaInstance` (`stackOrder`, largest first),
each read off `C1` (`kvColumn`), stacked as `KeccakIsa.layout` places it (`Blocks.stackColumn`). -/
def kvStack : LeanVM.Protocol.Column (keccakIsaμ prog s) :=
  (blocks prog s).stackColumn (fun b ↦ kvColumn prog s shape stack (stackOrder prog s)[b]) (keccakIsaμ prog s)

/-! ## Reading the stack back -/

theorem stackColumn_get (t : (blocks prog s).Tables K) (b : Fin (blocks prog s).n)
    (x : Fin (2 ^ (blocks prog s).size b)) :
    ((blocks prog s).stackColumn t (keccakIsaμ prog s)).values[x.val + (blocks prog s).offset b]'(by
      have := (blocks prog s).offset_add_pow_le_total b
      have := blocks_fits prog s
      have := x.isLt
      omega) = (t b)[x] := by
  rw [← (blocks prog s).unstack_getElem (blocks_fits prog s) _ b x.isLt]
  exact congrArg (·[x]) ((blocks prog s).unstack_stackAt t (blocks_fits prog s) 0 b)

theorem kvColumn_congr {c c' : Col} (h : c' = c) (x : Fin (2 ^ kappa prog s c')) :
    (kvColumn prog s shape stack c')[x] =
      (kvColumn prog s shape stack c)[(Fin.cast (by rw [h]) x : Fin (2 ^ kappa prog s c))] := by
  subst h
  rfl

/-- **A column of `C1`'s Keccak VM stack is `kvColumn`'s.** -/
theorem column_kvStack (c : Col) (x : Fin (2 ^ kappa prog s c)) :
    ((KeccakVm.keccakIsaInstance prog s).column (kvStack prog s shape stack) c).values.get x =
      (kvColumn prog s shape stack c)[x.val] := by
  refine (KeccakArith.column_committed prog s _ c x).trans ?_
  have hsz := size_blockOf prog s c
  have hx : x.val < 2 ^ (blocks prog s).size (blockOf c) := by rw [hsz]; exact x.isLt
  refine (stackColumn_get prog s _ (blockOf c) ⟨x.val, hx⟩).trans ?_
  exact kvColumn_congr prog s shape stack (List.getElem_idxOf _) _

end Pi1.Stack

end

/-- info: 'Pi1.Stack.column_kvStack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Stack.column_kvStack
