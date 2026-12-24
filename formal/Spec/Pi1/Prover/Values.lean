module

public import Spec.Pi1.Prover.Quotients

/-!
# π1-rec4's prover: the values at `t`

`crates/leanvm/univariate/src/prover/prove.rs` step 7 and `prover/poly.rs` (`eval_k`, `eval_limbs`): at `t`'s digits
`w_k = S^k(t)`, each table's sent columns and the fingerprints the verifier cannot compute (`reads_unsent`), the
memory's final count, address and pull fingerprint, the bytecode's final count and pull fingerprint, the heap's and
the constraint quotient's values; each a stack's block's multilinear (its `B` coefficients) at the digits, in the
verifier's order (`Spec.Pi1.reduce`, `tablePart`).
-/

@[expose] public section

namespace Spec.Pi1.Prover

open LeanVM.Parameters LeanVM.Semantics Spec.KeccakVm

/-- **`eval_k(b, w)`**: the multilinear of `2^r` `B` coefficients at `w_0 … w_(r−1)`, least significant variable
first. -/
def mleB (b : Array K) (w : List E) : E :=
  let r := log2Ceil b.size
  ((w.take r).foldl (fun (cur : Array E) x ↦ Array.ofFn (n := cur.size / 2) fun j ↦
    let (lo, hi) := (cur.getD (2 * j.val) 0, cur.getD (2 * j.val + 1) 0)
    lo + x * (lo + hi)) (b.map ofK)).getD 0 0

/-- A `K` column's block of a stack's words (`Stack::k`). -/
def stackK (layout : StackLayout) (words : Array K) (column : Column) : Array K :=
  match (layout.limbs column).head? with
  | some (_, vars, offset) => words.extract offset (offset + 2 ^ vars)
  | none => #[]

/-- **`eval_limbs`**: an `E` column's value, `Σ_l y^l eval_k(limb l)`. -/
def mleLimbs (layout : StackLayout) (words : Array K) (column : Column) (w : List E) : E :=
  let limb := fun l ↦ match (layout.limbs column).find? (·.1 == l) with
    | some (_, vars, offset) => mleB (words.extract offset (offset + 2 ^ vars)) w
    | none => 0
  limb 0 + ⟨0, 1, 0⟩ * limb 1 + ⟨0, 0, 1⟩ * limb 2

/-- **`reads_unsent(tuple, sent)`**: a monomial of nonzero coefficient reads a column not sent. -/
def readsUnsent (tuple : List Form) (sent : Array Bool) : Bool :=
  tuple.any fun f ↦ f.terms.any fun (m, c) ↦ c != 0 && m.any fun i ↦ !sent.getD i false

/-- **The values at `t`**, in the verifier's order, from `C1`'s, the setup's and `C2`'s words, the bus's `α` and `β`
(`prove.rs` step 7). -/
def valuesAt (trace : Trace) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta t : E) : List E :=
  let shape := trace.shape
  let weights := eqTableE alphas
  let h := shape.heap.h
  let rW := shape.constraintVars
  let w := (List.range (max h (rW + 4) + 2)).foldl (fun (acc : Array E) _ ↦
    acc.push (match acc.back? with | some x => x * x + x | none => t)) #[]
  let w := w.toList
  let c1Layout := StackLayout.new (c1Columns shape)
  let setupLayout := StackLayout.new (setupColumns shape)
  let c2Layout := c2.layout shape
  let tableValues := KeccakVm.tables.flatMap fun table ↦
    let at_ := (Array.range table.width).map fun c ↦ mleB (stackK c1Layout c1 (.table table.opcode c)) w
    let sentCols := sentColumns table
    let sent : Array Bool := Array.ofFn (n := table.width) fun c ↦ sentCols.contains c.val
    let fp := fun tuple ↦ fingerprintAt tuple weights beta fun c ↦ at_.getD c 0
    sentCols.map (at_.getD · 0) ++ (table.flushes.pull.zip table.flushes.push).flatMap fun (pulled, pushed) ↦
      (if readsUnsent pulled sent then [fp pulled] else []) ++
        (if readsUnsent (flushDifference pushed pulled) sent then [fp pushed] else [])
  let memAt := (List.range 4).map fun k ↦ mleB (stackK c1Layout c1 (.memory k)) w
  let addressAt := mleB (stackK setupLayout setup .address) w
  let memoryPull := memoryPrint weights beta addressAt (memAt.getD 3 0) (memAt.take 3)
  let finalAt := mleB (stackK c1Layout c1 .bytecodeFinal) w
  let tuple := stackK setupLayout setup .bytecodeTuple
  let lb := shape.logBytecode
  let slotAt := fun s ↦ mleB (Array.ofFn (n := 2 ^ lb) fun k ↦ tuple.getD (s + 16 * k.val) 0) w
  let bytecodePull := (List.range 16).foldl (fun acc s ↦
    if s = 2 then acc else acc + weights.getD s 0 * slotAt s) (beta + weights.getD 2 0 * finalAt)
  let heapAt := mleLimbs c2Layout c2.words .heap w
  let (constraintAt, _) := c2.constraintChunks.zipIdx.foldl (fun (sum, factor) (e, c) ↦
    (sum + factor * mleLimbs c2Layout c2.words (.constraintQuotient c) w, factor * w.getD e 0)) ((0 : E), (1 : E))
  tableValues ++ [memAt.getD 3 0, addressAt, memoryPull, finalAt, bytecodePull, heapAt, constraintAt]

end Spec.Pi1.Prover

end
