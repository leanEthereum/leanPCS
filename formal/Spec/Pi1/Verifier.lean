module

public import Spec.Pi1.Flock
public import Spec.Pi1.Tables
public import Spec.KeccakVm.Tables
public import Spec.Frame.Frame

/-!
# π1-rec4: the verifier

`crates/leanvm/univariate/src/verifier.rs` (`reduce`, `reduce_combined`, `batch`, `weight_at` at `KECCAK_REC4`: a
univariate skip of 3, the Fiat–Shamir shape `FsShape::Rec4`) and `contract.rs` (`NAME`, `contract_iv`,
`expected_claims`): the stream reduced to one leanPCS claim on each of `C1`, `C2` and the setup `F`.

The steps, in the Rust's order: the six row counts (their range checked by bits); `C1`'s commitment, then one wide
draw (`α`'s `c`, `β`, `γ`, Flock's first eq coordinate); Flock on the Keccak-f block (`verifyWalked`); `C2`'s
commitment, then one wide draw (`t`, the ring switch's map's `f_0 … f_3`); the values at `t` with the relations
they take part in (each table's sent values and fingerprints, the memory, the bytecode); the constraint quotient's
identity; `C2`'s heap (tree, root, leaves) and quotients; one wide draw (`ρ`, the batch's `λ`, `f_4`, `f_5`); the
ring switch's claim; the relations combined by `ρ` into one claim a commitment (`combine`); the paired batching
sumcheck with narrow challenges, the stacks' values at its point and its terminal (`batch`).

Generic over the scalar (`Channel S M`, `Scalar.lean`): on `E` it is the verifier (`reduceWith`, `reduceWithK4`,
`verifyWith`), on the recorder the recorded graph (`Record.lean`).
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics Spec.KeccakVm

/-! ## The shape -/

/-- `Shape::heights`: each table's `⌈log₂ rows⌉`. -/
def Shape.heights (s : Shape) : List Nat := s.tableRows.map log2Ceil

/-- `Shape::constraint_vars`: the largest table or the memory. -/
def Shape.constraintVars (s : Shape) : Nat := s.heights.foldl max s.logMemory

/-- `Shape::heap`. -/
def Shape.heap (s : Shape) : HeapLayout := HeapLayout.new s.logMemory s.logBytecode s.heights

/-- `Shape::validate`: the memory at least two cells, every height below 32, `SHA3`'s at least 7, six tables. -/
def Shape.validate (s : Shape) : Bool :=
  s.tableRows.length == nTables && 1 ≤ s.logMemory && s.heights.all (· ≤ 31) && 7 ≤ s.heights.getD opSha3 0

/-- `Shape::least_rows(r)`: `2^(r−1) + 1`, `0` at height `0`. -/
def leastRows (r : Nat) : Nat := if r = 0 then 0 else 2 ^ (r - 1) + 1

/-- `degree(plus, minus)`: `plus − minus`, saturating. -/
def degree (plus minus : Nat) : Nat := plus - minus

/-! ## The tables' parts -/

/-- `factor_columns(opcode)`: the columns whose values are sent besides the counters. -/
def factorColumns (opcode : Nat) : List String :=
  if opcode = opMul then ["fp", "pc", "va_0", "va_1", "va_2"]
  else if opcode = opDeref then ["fp", "pc", "ptr", "f_pc", "f_fp"]
  else if opcode = opJump then ["fp", "b", "v_cond"]
  else ["fp", "pc"]

/-- `sent_columns(table)`: the counters, then the factors. -/
def sentColumns (t : KeccakVm.Table) : List Nat := t.countColumns ++ (factorColumns t.opcode).map (colIndex t.columns)

/-- `flush_difference(pushed, pulled)`: form by form, `pushed + pulled`. -/
def flushDifference (pushed pulled : List Form) : List Form :=
  (pushed.zip pulled).map fun (a, b) ↦ a.addScaled b 1

/-- `tuple_degree(tuple)`: the largest monomial of a nonzero coefficient, at least one. -/
def tupleDegree (tuple : List Form) : Nat :=
  max 1 (tuple.foldl (fun d f ↦ f.terms.foldl (fun d (m, c) ↦ if c ≠ 0 then max d m.length else d) d) 0)

/-- `table_leaf_count(table, r)`: the coefficients of a table block's leaf quotient. -/
def tableLeafCount (t : KeccakVm.Table) (r : Nat) : Nat :=
  let n := 2 ^ r
  let pull := 1 + (t.flushes.pull.map tupleDegree).sum
  let push := (t.flushes.push.map tupleDegree).sum
  degree (max pull push * (n - 1) + (n - leastRows r)) n + 1

/-- `constraint_count(shape)`: the constraint quotient's coefficients. -/
def constraintCount (s : Shape) : Nat :=
  let heights := s.heights
  let most := tables.foldl (fun most t ↦
    let r := heights.getD t.opcode 0
    let n := 2 ^ r
    let most := if t.opcode = opJump then max most (degree n 2) else most
    let most := max most (degree ((n - 1) * (1 + t.countColumns.length)) n)
    if t.opcode = opSha3 then max most (degree (r * (n / 2)) n) else most) 0
  max most (degree (2 ^ s.logMemory) 3) + 1

/-- `chunks(count)`: `Σ_k 2^(e_k)`, at most three powers of two, covering `count` coefficients. -/
def chunks (count : Nat) : List Nat :=
  let rec go : Nat → List Nat → Nat → List Nat
    | 0, sizes, _ => sizes
    | fuel + 1, sizes, left =>
      if left = 0 then sizes
      else
        let top := Nat.log2 left
        if sizes.length = 2 ∧ left ≠ 2 ^ top then sizes ++ [top + 1]
        else go fuel (sizes ++ [top]) (left - 2 ^ top)
  go 64 [] count

/-- `QFLOCK_ROW_BITS`: `2^11` words of `q_flock` a `SHA3` row. -/
def qflockRowBits : Nat := 11

/-- `KECCAK_R1CS_LOG_SIZE`. -/
def keccakR1csLogSize : Nat := 17

/-- The univariate skip of `KECCAK_REC4`. -/
def skip : Nat := 3

/-- `RING_TWIST`: the twist of the term that stands for the whole ring-switch weight. -/
def ringTwist : Nat := 255

/-- **What the reduction leaves** (`Reduced`): `C1`'s and `C2`'s roots (each as its two scalars) and out-of-domain
answers, one claim a commitment (its point and value), the relations combined, each stack's variables. -/
structure Reduced (S : Type) where
  roots : (S × S) × (S × S)
  oods : S × S
  openings : List (Commitment × List S × S)
  relations : Nat
  stackVars : List (Commitment × Nat)
  deriving Inhabited

/-- `c1_columns(shape)`: `q_flock`, the tables' columns and inverses, the memory, the bytecode's final counts. -/
def c1Columns (s : Shape) : List (Column × Nat × Bool) :=
  let heights := s.heights
  [(.qflock, heights.getD opSha3 0 + qflockRowBits, false)] ++
    tables.flatMap (fun t ↦
      let h := heights.getD t.opcode 0
      (List.range t.width).map (fun c ↦ (Column.table t.opcode c, h, false)) ++ [(.inverse t.opcode, h, false)]) ++
    (List.range 4).map (fun k ↦ (Column.memory k, s.logMemory, false)) ++ [(.bytecodeFinal, s.logBytecode, false)]

/-- `setup_columns(shape)`: the bytecode's tuples and the memory's addresses. -/
def setupColumns (s : Shape) : List (Column × Nat × Bool) :=
  [(.bytecodeTuple, s.logBytecode + 4, false), (.address, s.logMemory, false)]

/-- `c2_columns(h, constraint_chunks, leaf_chunks)`: the heap, the tree quotient, the constraint quotient's chunks,
each block's leaf quotient's chunks. -/
def c2Columns (h : Nat) (constraintChunks : List Nat) (leafChunks : List (Nat × List Nat)) :
    List (Column × Nat × Bool) :=
  [(.heap, h, true), (.treeQuotient 0, h, true), (.treeQuotient 1, 0, true)] ++
    constraintChunks.zipIdx.map (fun (e, c) ↦ (Column.constraintQuotient c, e, true)) ++
    leafChunks.flatMap fun (block, sizes) ↦ sizes.zipIdx.map fun (e, chunk) ↦ (Column.leafQuotient block chunk, e, true)

/-- `stack_layouts(shape, c2_columns)`: `C1`'s, `C2`'s and the setup's layouts. -/
def stackLayouts (s : Shape) (c2 : List (Column × Nat × Bool)) : List (Commitment × StackLayout) :=
  [(.c1, StackLayout.new (c1Columns s)), (.c2, StackLayout.new c2), (.setup, StackLayout.new (setupColumns s))]

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Channel

/-- `relations.equal(column, point, value)`: one term of coefficient `S::one()`. -/
def equalRelation (column : Column) (point : List S) (value : S) : M (Relation S) := do
  pure ⟨[term column point (← one)], value⟩

/-- `linearise(tuple, weights, sent)`: `Σ_s weights[s] · tuple[s]` split into what the sent values give and the
terms in the other columns (merged by column, in first-seen order). -/
def linearise (tuple : List Form) (weights : List S) (sent : Array (Option S)) : M (S × List (Nat × S)) := do
  let addTerm := fun (terms : Array (Nat × S)) (column : Nat) (coefficient : S) ↦ do
    match terms.findIdx? (·.1 == column) with
    | some i => pure (terms.set! i (column, ← add terms[i]!.2 coefficient))
    | none => pure (terms.push (column, coefficient))
  let start ← zero
  let (known, terms) ← (tuple.zip weights).foldlM (fun acc (form, weight) ↦
    form.terms.foldlM (fun (known, terms) (monomial, coefficient) ↦ do
      if coefficient = 0 then return (known, terms)
      let c ← mul weight (← const coefficient)
      match monomial with
      | [] => pure (← add known c, terms)
      | [i] => match sent[i]?.join with
        | some value => pure (← add known (← mul c value), terms)
        | none => pure (known, ← addTerm terms i c)
      | [i, j] => match sent[i]?.join, sent[j]?.join with
        | some a, some b => pure (← add known (← mul (← mul c a) b), terms)
        | some a, none => pure (known, ← addTerm terms j (← mul c a))
        | none, some b => pure (known, ← addTerm terms i (← mul c b))
        | none, none => pure (known, terms)
      | _ => pure (known, terms)) acc) (start, (#[] : Array (Nat × S)))
  pure (known, terms.toList)

/-- One table's part: its pull and push leaf products and its sent values. -/
structure TablePart (S : Type) where
  pull : S
  push : S
  sent : Array (Option S)
  deriving Inhabited

/-- **`table_part`**: the table's sent values (each bound by a relation at `t`), then each flush's pull and push
fingerprints, computed where the sent values give them, else read and bound. -/
def tablePart (t : KeccakVm.Table) (logHeight : Nat) (weights : List S) (beta : S) (point : List S) :
    M (TablePart S × List (Relation S)) := do
  let at_ := fun c ↦ Column.table t.opcode c
  let pt := point.take logHeight
  let (sent, rels) ← (sentColumns t).foldlM (fun (sent, rels) c ↦ do
    let value ← nextScalar
    pure (sent.set! c (some value), rels.push (← equalRelation (at_ c) pt value)))
    ((Array.replicate t.width (none : Option S)), (#[] : Array (Relation S)))
  let boundTerms := fun (terms : List (Nat × S)) ↦ terms.map fun (c, coefficient) ↦ term (at_ c) pt coefficient
  let (pull, push, rels) ← (t.flushes.pull.zip t.flushes.push).foldlM (fun (pull, push, rels) (pulled, pushed) ↦ do
    let (known, terms) ← linearise pulled weights sent
    let (dPull, rels) ← if terms.isEmpty then pure (← add beta known, rels)
      else do
        let value ← nextScalar
        pure (value, rels.push ⟨boundTerms terms, ← add (← add value beta) known⟩)
    let (knownDifference, differenceTerms) ← linearise (flushDifference pushed pulled) weights sent
    let (dPush, rels) ← if differenceTerms.isEmpty then pure (← add dPull knownDifference, rels)
      else do
        let (known, terms) ← linearise pushed weights sent
        let value ← nextScalar
        pure (value, rels.push ⟨boundTerms terms, ← add (← add value beta) known⟩)
    pure (← mul pull dPull, ← mul push dPush, rels)) (← one, ← one, rels)
  pure (⟨pull, push, sent⟩, rels.toList)

/-- `quotient_terms(column, sizes, w, scale)`: `Q = Q_0 + w_(e_0) (Q_1 + w_(e_1) Q_2 …)` scaled by `scale`, its terms
(a product past the last chunk too). -/
def quotientTerms (column : Nat → Column) (sizes : List Nat) (w : List S) (scale : S) : M (List (Term S)) := do
  let (out, _) ← sizes.zipIdx.foldlM (fun (out, factor) (e, chunk) ↦ do
    pure (out.push (term (column chunk) (w.take e) factor), ← mul factor w[e]!)) ((#[] : Array (Term S)), scale)
  pure out.toList

/-- The column a part of `weight_at` sums: `Σ_limb basis_limb · selector_limb`, memoized by column. -/
def weightPart (layout : StackLayout) (basis : List S) (parts : List (Column × Nat × S)) (cache : EqCache S)
    (column : Column) : M ((Nat × S) × List (Column × Nat × S) × EqCache S) := do
  match parts.find? (·.1 == column) with
  | some (_, vars, sum) => pure ((vars, sum), parts, cache)
  | none =>
    let limbs := layout.limbs column
    let vars := (limbs.head?.map (·.2.1)).getD 0
    let (sum, cache) ← limbs.foldlM (fun (sum, cache) (limb, _, offset) ↦ do
      let (selector, cache) ← cache.selector vars offset 64
      let v ← if limb = 0 then pure selector else mul basis[limb]! selector
      pure (← add sum v, cache)) (← zero, cache)
    pure ((vars, sum), parts ++ [(column, vars, sum)], cache)

/-- **`weight_at(claim, layout, r, base_id, ring_map)`**: a combined claim's weight at the stack point `r`: each
term's eq weight on its column's blocks, terms on one row (point, length, twist) summed first; the ring-switch term
by `ringWeight`; `q_flock`'s slot terms by their slot bits and their point's eq on the instance coordinates. -/
def weightAt (claim : Combined S) (layout : StackLayout) (r : List S) (baseId : Nat) (ringMap : List S) : M S := do
  let cache ← EqCache.new r
  let basis ← limbBasis
  let qflockVars := ((layout.limbs .qflock).head?.map (·.2.1)).getD 0
  let (rows, slots, slotBitsOf, parts, cache) ← claim.terms.foldlM
    (fun (rows, slots, slotBitsOf, parts, cache) (column, p, twist, coefficient) ↦ do
      match column with
      | .qflockSlot j =>
        let slotBits := qflockVars - (claim.points.getD p []).length
        let bits ← (List.range slotBits).foldlM (fun acc b ↦ do
          mul acc (if j.testBit b then r[b]! else cache.onePlusR[b]!)) (← one)
        let c ← mul coefficient bits
        let slotBitsOf := if slotBitsOf.any (·.1 == p) then slotBitsOf else slotBitsOf ++ [(p, slotBits)]
        let slots ← match slots.findIdx? (·.1 == p) with
          | some i => do pure (slots.set! i (p, ← add slots[i]!.2 c))
          | none => pure (slots.push (p, c))
        pure (rows, slots, slotBitsOf, parts, cache)
      | _ =>
        let ((vars, sum), parts, cache) ← weightPart layout basis parts cache column
        let c ← mul coefficient sum
        let rows ← match rows.findIdx? (·.1 == (p, vars, twist)) with
          | some i => do pure (rows.set! i ((p, vars, twist), ← add rows[i]!.2 c))
          | none => pure (rows.push ((p, vars, twist), c))
        pure (rows, slots, slotBitsOf, parts, cache))
    ((#[] : Array ((Nat × Nat × Nat) × S)), (#[] : Array (Nat × S)), ([] : List (Nat × Nat)),
      ([] : List (Column × Nat × S)), cache)
  let total ← zero
  let (total, cache) ← rows.foldlM (fun (total, cache) ((p, len, twist), sum) ↦ do
    let point := claim.points.getD p []
    let (row, cache) ← if twist = ringTwist then do
        pure (← ringWeight (point.take len) (cache.onePlusR.take len) ringMap, cache)
      else cache.row (baseId + p) point len twist
    pure (← add total (← mul row sum), cache)) (total, cache)
  let (total, _, _) ← slots.foldlM (fun (total, parts, cache) (p, sum) ↦ do
    let point := claim.points.getD p []
    let ((_, qflock), parts, cache) ← weightPart layout basis parts cache .qflock
    let slotBits := ((slotBitsOf.find? (·.1 == p)).map (·.2)).getD 0
    let (inst, cache) ← cache.rowFrom (baseId + 1000 + p) point slotBits
    pure (← add total (← mul (← mul sum inst) qflock), parts, cache)) (total, parts, cache)
  pure total

/-- **`batch`** at π1-rec4 (`λ` drawn with `ρ`): `Σ_k λ^k claim_k` by the paired sumcheck over the longest stack
(narrow challenges, degree 2), the stacks' values at its point, and its terminal `Σ_k λ^k W_k(r) ext_k(r) C_k(r)`
required equal to the last claim. -/
def batch (combined : List (Commitment × Combined S)) (layouts : List (Commitment × StackLayout))
    (ringMap : List S) (lambda : S) : M (List (Commitment × List S × S)) := do
  let vars := layouts.foldl (fun m (_, l) ↦ max m l.vars) 0
  let target ← zero
  let scale ← one
  let (target, _) ← combined.foldlM (fun (target, scale) (_, claim) ↦ do
    pure (← add target (← mul scale claim.value), ← mul scale lambda)) (target, scale)
  let (r, _, last) ← sumcheckPairsDrawn target 2 vars true
  let values ← nextScalars combined.length
  let sum ← zero
  let scale ← one
  let (sum, _, openings) ← (combined.zip values).zipIdx.foldlM
    (fun (sum, scale, openings) (((commitment, claim), value), k) ↦ do
      let layout := ((layouts.find? (·.1 == commitment)).map (·.2)).getD default
      let weight ← weightAt claim layout r (10000 * k) ringMap
      let extension ← (List.range' layout.vars (vars - layout.vars)).foldlM (fun acc j ↦ do
        mul acc (← add (← one) r[j]!)) (← one)
      let sum ← add sum (← mul (← mul (← mul scale weight) extension) value)
      pure (sum, ← mul scale lambda, openings.push (commitment, r.take layout.vars, value)))
    (sum, scale, (#[] : Array (Commitment × List S × S)))
  requireZero (← add sum last)
  pure openings.toList

/-- The constraint quotient's identity (step 5 of `reduce_combined`): the counters nonzero on every row (by their
inverse column), `JUMP`'s two constraints, `SHA3`'s lane copies equal to `q_flock`'s port words, and the public
input's lines, each lifted to the largest domain and weighted by the powers of `γ`. -/
def constraintRelation (shape : Shape) (parts : List (TablePart S)) (publicWords : List S) (gamma t : S)
    (w : List S) (constraintValue : S) : M (Relation S) := do
  let heights := shape.heights
  let rW := shape.constraintVars
  let lm := shape.logMemory
  let o ← one
  let next := fun (power : S) ↦ do pure (power, ← mul power gamma)
  let known ← zero
  let power ← one
  let (known, terms, power) ← (tables.zip parts).foldlM (fun (known, terms, power) (table, part) ↦ do
    let r := heights.getD table.opcode 0
    let lift ← vanishingRatio w r rW
    let at_ := fun c ↦ Column.table table.opcode c
    let sentOf := fun name ↦ (part.sent.getD (colIndex table.columns name) none).getD default
    let (known, terms, power) ← if table.opcode = opJump then do
        let (cond, flag) := (sentOf "v_cond", sentOf "b")
        let (current, power) ← next power
        let g1 ← mul current lift
        let known ← add known (← mul g1 flag)
        let terms := terms.push (term (at_ (colIndex table.columns "w")) (w.take r) (← mul g1 cond))
        let (current, power) ← next power
        let g2 ← mul current lift
        let known ← add known (← mul (← mul g2 cond) (← add flag o))
        pure (known, terms, power)
      else pure (known, terms, power)
    let counters ← table.countColumns.foldlM (fun acc c ↦ mul acc ((part.sent.getD c none).getD default)) o
    let (current, power) ← next power
    let g ← mul current lift
    let terms := terms.push (term (.inverse table.opcode) (w.take r) (← mul g counters))
    let known ← add known g
    if table.opcode = opSha3 then
      let y ← coordinatesAt t (coordinateFunctionals r)
      table.columns.zipIdx.foldlM (fun (known, terms, power) (name, column) ↦ do
        match keccakSlot name with
        | none => pure (known, terms, power)
        | some slot =>
          let (current, power) ← next power
          let g ← mul current lift
          let terms := (terms.push (term (at_ column) (w.take r) g)).push (term (.qflockSlot slot) y g)
          let offset := keccakSlotOffset name
          let known ← if offset ≠ 0 then do add known (← mul g (← const (eK offset))) else pure known
          pure (known, terms, power)) (known, terms, power)
    else pure (known, terms, power)) (known, (#[] : Array (Term S)), power)
  -- The public input: the memory's limbs at cells 0 and 1 are the public lines.
  let z1 ← zero
  let z2 ← zero
  let lines := [(publicWords[0]!, publicWords[2]!), (publicWords[1]!, publicWords[3]!), (z1, z2)]
  let lift ← vanishingRatio w 1 rW
  let (known, terms, _) ← lines.zipIdx.foldlM (fun (known, terms, power) ((low, high), k) ↦ do
    let (current, power) ← next power
    let g ← mul current lift
    let terms := terms.push (term (.memory k) (w.take lm) g)
    pure (← add known (← mul g (← add low (← mul t (← add low high)))), terms, power)) (known, terms, power)
  pure ⟨terms.toList, ← add (← mul constraintValue w[rW]!) known⟩

/-- **The verifier at π1-rec4** (`reduce` at `KECCAK_REC4`): `publicWords` the public input's four 64-bit words. -/
def reduce (shape : Shape) (publicWords : List S) : M (Reduced S) := do
  if !shape.validate then reject .invalidShape
  let heights := shape.heights
  let heap := shape.heap
  let rW := shape.constraintVars
  let h := heap.h
  -- 0. The row counts: six 32-bit integers, each at most its height's `2^r`.
  let countBits ← heights.mapM fun r ↦ do
    let count ← nextInteger 4
    requireZero (← bits count (r + 1) 32)
    requireZero (← mul (← bits count r 1) (← bits count 0 r))
    (List.range (r + 1)).mapM fun b ↦ bits count b 1
  -- 1. `C1`'s commitment, then one wide draw: `α`'s `c`, `β`, `γ`, Flock's first eq coordinate.
  let root1 ← nextRoot
  let ood1 ← nextScalar
  let bus ← sampleWide 4
  let (c, beta, gamma, eqFirst) := (bus[0]!, bus[1]!, bus[2]!, bus[3]!)
  let alphas ← squares c 4
  let weights := (← eqKernel alphas).toList
  -- 2. Flock on the Keccak-f block, its ring switch drawn later.
  let (flockPoint, flockSlices) ← verifyWalked (keccakR1csLogSize + heights.getD opSha3 0) skip eqFirst
  -- 3. `C2`'s commitment, then one wide draw: `t`, the map's `f_0 … f_3`.
  let root2 ← nextRoot
  let ood2 ← nextScalar
  let pointDraw ← sampleWide 5
  let t := pointDraw[0]!
  let w ← digits t (max h (rW + 4) + 2)
  let active ← (countBits.zip heights).mapM fun (bs, r) ↦ activeVanishingFromBits w bs r
  -- 4. The values at `t`, with the relations they take part in.
  let (parts, relations) ← tables.foldlM (fun (parts, relations) table ↦ do
    let (part, rels) ← tablePart table (heights.getD table.opcode 0) weights beta w
    pure (parts.push part, relations ++ rels.toArray)) ((#[] : Array (TablePart S)), (#[] : Array (Relation S)))
  let o ← one
  let lm := shape.logMemory
  let memoryFinalCount ← nextScalar
  let address ← nextScalar
  let memoryPull ← nextScalar
  let relations := relations.push (← equalRelation (.memory 3) (w.take lm) memoryFinalCount)
  let relations := relations.push (← equalRelation .address (w.take lm) address)
  let memoryTerms := (List.range 3).map fun k ↦ term (.memory k) (w.take lm) weights[3 + k]!
  let memoryValue ← add (← add (← add (← add memoryPull beta) (← mul weights[0]! (← const sepMem)))
    (← mul weights[1]! address)) (← mul weights[2]! memoryFinalCount)
  let relations := relations.push ⟨memoryTerms, memoryValue⟩
  let memoryPush ← add memoryPull (← mul weights[2]! (← add o memoryFinalCount))
  let lb := shape.logBytecode
  let bytecodeFinalCount ← nextScalar
  let bytecodePull ← nextScalar
  let relations := relations.push (← equalRelation .bytecodeFinal (w.take lb) bytecodeFinalCount)
  let tupleValue ← add (← add bytecodePull beta) (← mul weights[2]! bytecodeFinalCount)
  let relations := relations.push (← equalRelation .bytecodeTuple (alphas ++ w.take lb) tupleValue)
  let bytecodePush ← add bytecodePull (← mul weights[2]! (← add o bytecodeFinalCount))
  let heapValue ← nextScalar
  let constraintValue ← nextScalar
  -- 5. The constraint quotient's identity.
  let relations := relations.push
    (← constraintRelation shape parts.toList publicWords gamma t w constraintValue)
  let constraintChunks := chunks (constraintCount shape)
  -- 6. `C2`: the heap's tree, root and leaves, and the constraint quotient.
  let atT := w.take h
  let relations := relations.push (← equalRelation .heap atT heapValue)
  let atS := (w.drop 1).take h
  let atNext := atT.set 0 (← add atT[0]! o)
  let treeTerms := [term .heap atS w[1]!, term .heap atNext (← mul w[1]! heapValue),
    term (.treeQuotient 0) atT w[h]!, term (.treeQuotient 1) [] (← mul w[h]! w[h]!)]
  let relations := relations.push ⟨treeTerms, ← zero⟩
  let atOne ← (List.range h).mapM fun l ↦ if l = 0 then pure o else zero
  let sepS ← const sepState
  let init ← add (← add (← add beta (← mul weights[0]! sepS)) weights[1]!) weights[2]!
  let last ← const (gpow (2 ^ lb - 1))
  let sepS' ← const sepState
  let fin ← add (← add (← add beta (← mul weights[0]! sepS')) (← mul weights[1]! last)) weights[2]!
  let relations := relations.push ⟨[term .heap atOne init], fin⟩
  let (relations, leafChunks) ← heap.blocks.zipIdx.foldlM (fun (relations, leafChunks) (block, index) ↦ do
    let mixed ← (List.range h).mapM fun l ↦ do
      let constant ← const (pointE (block.position >>> l))
      if l < block.r then add w[l]! constant else pure constant
    let n := 2 ^ block.r
    let wr := w[block.r]!
    match block.leaves with
    | .unused => pure (relations.push ⟨[term .heap mixed o], o⟩, leafChunks)
    | leaves =>
      let (pull, push, count, scale) ← match leaves with
        | .memory => pure (memoryPull, memoryPush, degree (2 * (n - 1)) n + 1, wr)
        | .bytecode => pure (bytecodePull, bytecodePush, degree (2 * (n - 1)) n + 1, wr)
        | .table tIdx => do
          let part := parts[tIdx]!
          let z := active[tIdx]!
          let sq ← mul z z
          let pull ← add (← mul part.pull wr) sq
          let push ← add (← mul part.push wr) sq
          let table := tables.getD tIdx default
          pure (pull, push, tableLeafCount table block.r, ← mul wr z)
        | .unused => pure (o, o, 0, o)
      let sizes := chunks count
      let quotient ← quotientTerms (fun chunk ↦ .leafQuotient index chunk) sizes w scale
      pure (relations.push ⟨term .heap mixed pull :: quotient, push⟩, leafChunks.push (index, sizes)))
    (relations, (#[] : Array (Nat × List Nat)))
  let relations := relations.push ⟨← quotientTerms .constraintQuotient constraintChunks w o, constraintValue⟩
  -- 8. One wide draw after the values at `t`: `ρ`, the batch's `λ`, the map's `f_4`, `f_5`; the ring switch's
  -- target at the whole map.
  let late ← sampleWide 4
  let (rho, lambda) := (late[0]!, late[1]!)
  let ringMap := pointDraw.drop 1 ++ [late[2]!, late[3]!]
  let target ← Tower.target flockSlices ringMap
  -- 7. Flock's claim on `q_flock`: the ring switch's weight, one term.
  let relations := relations.push ⟨[⟨.qflock, flockPoint, ringTwist, ← one⟩], target⟩
  -- 8. One claim a commitment, then the batch.
  let combined ← commitments.filterMapM fun commitment ↦ do
    pure ((← combine relations.toList commitment rho).map (commitment, ·))
  let layouts := stackLayouts shape (c2Columns h constraintChunks leafChunks.toList)
  let openings ← batch combined layouts ringMap lambda
  pure ⟨(root1, root2), (ood1, ood2), openings, relations.size, layouts.map fun (c, l) ↦ (c, l.vars)⟩

end Generic

/-! ## The verifier on the stream -/

/-- The contract's 16-byte name (`contract::NAME`). -/
def name : Bytes := ascii "leanVM-univar-v1"

/-- The tag the contract's IV starts with. -/
def ivTag : Bytes := ascii "leanVM-univar-iv"

/-- `shape_bytes(shape)`: `log_memory`, `log_bytecode`, the six heights. -/
def shapeBytes (s : Shape) : Bytes := ([s.logMemory, s.logBytecode] ++ s.heights).map Nat.toUInt8

/-- `variant_bytes(KECCAK_REC4)`: `"keccak-vm"`, the skip, the Fiat–Shamir shape's code (`Rec4 = 4`). -/
def variantBytes : Bytes := ascii "keccak-vm" ++ [skip.toUInt8, 4]

/-- The public input's four 64-bit words, big-endian, each in limb `0` (`statement_words`). -/
def publicWords (publicInput : Bytes) : List E :=
  (List.range 4).map fun k ↦ eK (beWord ((publicInput.drop (8 * k)).take 8))

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **`contract_iv(shape, KECCAK_REC4, program_iv, setup)`**, over `π`: the Keccak-256 of the tag, the program's IV,
the setup commitment (`F`'s root and out-of-domain answer as a claim encodes them), the shape and the variant. -/
def contractIvWith (shape : Shape) (programIv : Bytes) (setup : LeanPcs.Commitment) : m Bytes :=
  keccak256BytesWith π (ivTag ++ programIv ++ setup.bytes ++ shapeBytes shape ++ variantBytes)

/-- **The verifier on the stream**, over `π` (`rust_verifier_with`): the seed of the contract's IV and the public
input, the reduction, nothing of the stream left. The reduction or its error, and the channel (whose `zeros` are
the values required zero). -/
def reduceWith (shape : Shape) (iv publicInput stream : Bytes) : m (Except Error (Reduced E) × KeccakChannel) := do
  let channel ← KeccakChannel.initWith π name iv publicInput stream
  let run : ChannelM m (Reduced E) := do
    let reduced ← reduce shape (publicWords publicInput)
    if (← get).cursor ≠ (← get).stream.size then throw Error.streamNotConsumed
    pure reduced
  (run.run π).run.run channel

/-- What the verifier accepts: the reduction when no error stopped it and every value it requires zero is. -/
def accepted (outcome : Except Error (Reduced E) × KeccakChannel) : Option (Reduced E) :=
  match outcome.1 with
  | .ok reduced => if outcome.2.zeros.all (· == 0) then some reduced else none
  | .error _ => none

end With

/-- **π1-rec4's verifier down to its claims**, over Keccak-f[1600]: `iv` the contract's IV (`contractIv`); `none` if
it rejects. -/
def reduceWithK4 (shape : Shape) (iv publicInput stream : Bytes) : Option (Reduced E) :=
  accepted (Id.run (reduceWith (fun s ↦ pure (keccakF1600 s)) shape iv publicInput stream))

/-- `contract_iv` over Keccak-f[1600]. -/
def contractIv (shape : Shape) (programIv : Bytes) (setup : LeanPcs.Commitment) : Bytes :=
  Id.run (contractIvWith (fun s ↦ pure (keccakF1600 s)) shape programIv setup)

/-- A leanPCS claim's bytes on a root, an out-of-domain answer, a point and a value (`LeanPcs.claimBytes`). -/
def claimOf (root : Bytes) (ood : E) (point : List E) (value : E) : Bytes :=
  LeanPcs.claimBytes ⟨point.length, 1⟩ ⟨LeanPcs.digestOfBytes root, ood⟩ ⟨⟨point.toArray, rfl⟩, value⟩

/-- **The three claims' bytes** (`contract::expected_claims`): `C1`'s and `C2`'s on their roots as the stream holds
them and their out-of-domain answers, the setup's on the commitment the contract binds; each at the batch's point
cut to its stack's variables. -/
def claims (setup : LeanPcs.Commitment) (reduced : Reduced E) : List Bytes :=
  reduced.openings.map fun (commitment, point, value) ↦
    match commitment with
    | .c1 => claimOf (rootBytes reduced.roots.1.1 reduced.roots.1.2) reduced.oods.1 point value
    | .c2 => claimOf (rootBytes reduced.roots.2.1 reduced.roots.2.2) reduced.oods.2 point value
    | .setup => claimOf (LeanPcs.digestBytes setup.root) setup.oodValue point value

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **π1-rec4's verifier**, over `π`: the contract's IV of the program's IV and the setup commitment, the reduction;
the three claims' bytes (`C1`, `C2`, `F`) if it accepts, `none` otherwise. -/
def verifyWith (shape : Shape) (setup : LeanPcs.Commitment) (programIv publicInput stream : Bytes) :
    m (Option (List Bytes)) := do
  let iv ← contractIvWith π shape programIv setup
  pure ((accepted (← reduceWith π shape iv publicInput stream)).map (claims setup))

end With

/-- π1-rec4's verifier over Keccak-f[1600]. -/
def verify (shape : Shape) (setup : LeanPcs.Commitment) (programIv publicInput stream : Bytes) :
    Option (List Bytes) :=
  Id.run (verifyWith (fun s ↦ pure (keccakF1600 s)) shape setup programIv publicInput stream)

end Spec.Pi1

end
