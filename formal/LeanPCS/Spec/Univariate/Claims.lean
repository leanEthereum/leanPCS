module

public import LeanPCS.Spec.Cantor
public import LeanPCS.Spec.Univariate.Shape

/-!
# π1: commitments, columns, claims, the heap and the stacks

* `crates/leanvm/univariate/src/claims.rs`: the three commitments, their columns, a relation `Σ terms = value` on
  one commitment, and the relations on a commitment combined by the powers of `ρ` into one weighted claim, terms on
  the same column, point and twist merged, a point that is a prefix of a longer one merged into it (`combine`).
* `heap.rs`: the product heap's blocks (`HeapLayout`).
* `stacks.rs`: where every column sits in its commitment's stack (`StackLayout`), and the shared eq products of the
  batch's weights (`EqCache`).

The repository's Rust files that this text names are those of commit `9c933c59a`.
-/

@[expose] public section

namespace LeanPCS.Spec.Pi1

/-- π1's commitments (`claims::Commitment`). -/
inductive Commitment where
  | c1
  | c2
  | setup
  deriving Inhabited, DecidableEq, Repr

/-- `COMMITMENTS`, in order. -/
def commitments : List Commitment := [.c1, .c2, .setup]

/-- **A column** of a commitment's stack (`claims::Column`). -/
inductive Column where
  /-- `C1`: a table's column, by opcode and index. -/
  | table (table column : Nat)
  /-- `C1`: a table's counter-inverse column. -/
  | inverse (table : Nat)
  /-- `C1`: the memory's limbs `0, 1, 2` and its final counts `3`. -/
  | memory (k : Nat)
  /-- `C1`: the bytecode's final counts. -/
  | bytecodeFinal
  /-- `C1`: `q_flock`'s word `j` of every `SHA3` row's block. -/
  | qflockSlot (j : Nat)
  /-- `C1`: `q_flock`, whole. -/
  | qflock
  /-- `C2`: the product heap. -/
  | heap
  /-- `C2`: the tree quotient's chunk. -/
  | treeQuotient (c : Nat)
  /-- `C2`: a heap block's leaf quotient's chunk. -/
  | leafQuotient (block chunk : Nat)
  /-- `C2`: the constraint quotient's chunk. -/
  | constraintQuotient (c : Nat)
  /-- Setup: the bytecode's 16 tuple slots. -/
  | bytecodeTuple
  /-- Setup: the memory's addresses `g^i`. -/
  | address
  deriving Inhabited, DecidableEq, Repr

/-- `Column::commitment`. -/
def Column.commitment : Column → Commitment
  | .table .. | .inverse _ | .memory _ | .bytecodeFinal | .qflockSlot _ | .qflock => .c1
  | .heap | .treeQuotient _ | .leafQuotient .. | .constraintQuotient _ => .c2
  | .bytecodeTuple | .address => .setup

/-- `Column::id`: the column's id in its layout. -/
def Column.id : Column → Nat
  | .table t c => t * 256 + c
  | .inverse t => 0x1000 + t
  | .memory k => 0x1100 + k
  | .bytecodeFinal => 0x1200
  | .qflockSlot j => 0x1300 + j
  | .qflock => 0x1400
  | .heap => 0x2000
  | .treeQuotient c => 0x2100 + c
  | .leafQuotient b c => 0x2200 + b * 16 + c
  | .constraintQuotient c => 0x2300 + c
  | .bytecodeTuple => 0x3000
  | .address => 0x3100

/-- **A term** `coefficient · column(point)`, Frobenius-twisted `twist` times (`claims::Term`). -/
structure Term (S : Type) where
  column : Column
  point : List S
  twist : Nat
  coefficient : S
  deriving Inhabited

/-- `term(column, point, coefficient)`: untwisted. -/
def term {S : Type} (column : Column) (point : List S) (coefficient : S) : Term S := ⟨column, point, 0, coefficient⟩

/-- **A relation** `Σ terms = value` on one commitment (`claims::Relation`). -/
structure Relation (S : Type) where
  terms : List (Term S)
  value : S
  deriving Inhabited

/-- The commitment a relation is on: its first term's. -/
def Relation.commitment {S : Type} (r : Relation S) : Commitment :=
  (r.terms.head?.map (·.column.commitment)).getD .c1

/-- **One weighted claim** (`claims::Combined`): its points, its terms (column, point index, twist, coefficient), its
value, how many relations it combines. -/
structure Combined (S : Type) where
  points : List (List S)
  terms : List (Column × Nat × Nat × S)
  value : S
  relations : Nat
  deriving Inhabited

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Channel

/-- Two points are equal (`Vec`'s `PartialEq`, by `Channel.same`). -/
def samePoint (p q : List (S)) : Bool :=
  p.length == q.length && (p.zip q).all fun (x, y) ↦ same (M := M) x y

/-- `existing += coefficient` at the term `(column, p, twist)`, or a new term. -/
def mergeTerm (terms : Array (Column × Nat × Nat × S)) (column : Column) (p twist : Nat) (coefficient : S) :
    M (Array (Column × Nat × Nat × S)) := do
  match terms.findIdx? fun (c, q, k, _) ↦ c == column && q == p && k == twist with
  | some i =>
    let (c, q, k, existing) := terms[i]!
    pure (terms.set! i (c, q, k, ← add existing coefficient))
  | none => pure (terms.push (column, p, twist, coefficient))

/-- **`Relations::combine(commitment, ρ)`**: the relations on `commitment`, combined with the powers of `ρ`; `none`
if there is none. -/
def combine (relations : List (Relation S)) (commitment : Commitment) (rho : S) : M (Option (Combined S)) := do
  let mine := relations.filter (·.commitment == commitment)
  if mine.isEmpty then return none
  let value ← zero
  let scale ← one
  let (points, terms, value, _) ← mine.foldlM (fun (points, terms, value, scale) relation ↦ do
    let value ← add value (← mul scale relation.value)
    let (points, terms) ← relation.terms.foldlM (fun (points, terms) t ↦ do
      let (points, p) := match points.findIdx? (samePoint (M := M) · t.point) with
        | some p => (points, p)
        | none => (points.push t.point, points.size)
      let coefficient ← mul scale t.coefficient
      pure (points, ← mergeTerm terms t.column p t.twist coefficient)) (points, terms)
    pure (points, terms, value, ← mul scale rho))
    ((#[] : Array (List S)), (#[] : Array (Column × Nat × Nat × S)), value, scale)
  -- A point that is a prefix of a longer one is that one (the longest, the first among them).
  let n := points.size
  let isPrefix := fun (q p : Nat) ↦
    let (pq, pp) := (points[q]!, points[p]!)
    pq.length ≥ pp.length && samePoint (M := M) (pq.take pp.length) pp
  let longest : Array Nat := (Array.range n).map fun p ↦
    let candidates := (List.range n).filter fun q ↦ isPrefix q p
    let top := candidates.foldl (fun m q ↦ max m points[q]!.length) 0
    (candidates.find? fun q ↦ points[q]!.length == top).getD p
  let kept := (List.range n).filter fun p ↦ longest[p]! == p
  let renumber := fun p ↦ kept.idxOf longest[p]!
  let merged ← terms.foldlM (fun merged (column, p, twist, coefficient) ↦
    mergeTerm merged column (renumber p) twist coefficient) #[]
  pure (some ⟨kept.map (points[·]!), merged.toList, value, mine.length⟩)

end Generic

/-! ## The heap (`heap.rs`) -/

/-- What a heap block's leaves are (`Leaves`). -/
inductive Leaves where
  | memory
  | bytecode
  | table (t : Nat)
  | unused
  deriving Inhabited, DecidableEq, Repr

/-- `leaves_order`: the order of blocks of one size. -/
def Leaves.order : Leaves → Nat
  | .memory => 0
  | .bytecode => 1
  | .table t => 2 + t
  | .unused => 99

/-- **A heap block** (`Block`): its leaves, `2^r` of them, its first leaf's position. -/
structure Block where
  leaves : Leaves
  r : Nat
  position : Nat
  deriving Inhabited

/-- **The heap's layout** (`HeapLayout`): `2^h` positions, the blocks. -/
structure HeapLayout where
  h : Nat
  blocks : List Block
  deriving Inhabited

/-- The unused blocks covering `[offset, base)`, each the largest aligned one that fits. -/
def unusedBlocks (base : Nat) : Nat → Nat → List Block
  | 0, _ => []
  | fuel + 1, offset =>
    if offset < base then
      let r0 := min (trailingZeros offset) 63
      let r := ((List.range (r0 + 1)).reverse.find? fun r ↦ offset + 2 ^ r ≤ base).getD 0
      ⟨.unused, r, base + offset⟩ :: unusedBlocks base fuel (offset + 2 ^ r)
    else []

/-- **`HeapLayout::new`**: the memory's, the bytecode's and each table's blocks, largest first (ties by
`leaves_order`), then unused blocks to the next power of two. -/
def HeapLayout.new (logMemory logBytecode : Nat) (heights : List Nat) : HeapLayout :=
  let used : List (Leaves × Nat) :=
    [(.memory, logMemory), (.bytecode, logBytecode)] ++ (heights.zipIdx.map fun (r, t) ↦ (.table t, r))
  let used := used.mergeSort fun a b ↦ a.2 > b.2 || (a.2 == b.2 && a.1.order ≤ b.1.order)
  let total := used.foldl (fun acc (_, r) ↦ acc + 2 ^ r) 0
  let d := log2Ceil total
  let base := 2 ^ d
  let (blocks, offset) := used.foldl (fun (blocks, offset) (leaves, r) ↦
    (blocks ++ [⟨leaves, r, base + offset⟩], offset + 2 ^ r)) (([] : List Block), 0)
  ⟨d + 1, blocks ++ unusedBlocks base (base + 1) offset⟩

/-! ## The stacks (`stacks.rs`) -/

/-- leanPCS's fewest variables (`lean_pcs::MIN_VARIABLES`). -/
def minVariables : Nat := 16

/-- **A stack's layout** (`StackLayout`): its variables, and each column's blocks (column, limb, variables,
offset). -/
structure StackLayout where
  vars : Nat
  blocks : List (Column × Nat × Nat × Nat)
  deriving Inhabited

/-- **`StackLayout::new(columns)`**: each column (three limbs if `E`-valued) an aligned block, largest first (a stable
sort), at least `2^16` words. -/
def StackLayout.new (columns : List (Column × Nat × Bool)) : StackLayout :=
  let pieces := columns.flatMap fun (column, vars, eValued) ↦
    (List.range (if eValued then 3 else 1)).map fun limb ↦ (column, limb, vars)
  let pieces := pieces.mergeSort fun a b ↦ a.2.2 ≥ b.2.2
  let (blocks, offset) := pieces.foldl (fun (blocks, offset) (column, limb, vars) ↦
    (blocks ++ [(column, limb, vars, offset)], offset + 2 ^ vars)) (([] : List (Column × Nat × Nat × Nat)), 0)
  ⟨max (log2Ceil (max offset 2)) minVariables, blocks⟩

/-- `StackLayout::limbs(column)`: its blocks (limb, variables, offset). -/
def StackLayout.limbs (layout : StackLayout) (column : Column) : List (Nat × Nat × Nat) :=
  (layout.blocks.filter fun (c, _) ↦ c == column).map fun (_, limb, vars, offset) ↦ (limb, vars, offset)

/-- **`EqCache`**: the batch point `r`, `1 + r`, and the eq products made so far, by key. -/
structure EqCache (S : Type) where
  r : List S
  onePlusR : List S
  rows : List ((Nat × Nat × Nat) × S)
  selectors : List ((Nat × Nat) × S)
  twisted : List ((Nat × Nat) × List S)

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Channel

/-- `EqCache::new(r)`: `1 + r_k` for each coordinate. -/
def EqCache.new (r : List S) : M (EqCache S) := do
  pure ⟨r, ← r.mapM fun x ↦ do add (← one) x, [], [], []⟩

/-- `twisted_point(id, point, twist)`: the point's coordinates squared `twist` times, from the previous twist's. -/
def EqCache.twistedPoint (c : EqCache S) (id : Nat) (point : List S) : Nat → M (List S × EqCache S)
  | 0 => pure (point, c)
  | twist + 1 => do
    match c.twisted.lookup (id, twist + 1) with
    | some v => pure (v, c)
    | none =>
      let (previous, c) ← c.twistedPoint id point twist
      let v ← previous.mapM square
      pure (v, { c with twisted := c.twisted ++ [((id, twist + 1), v)] })

/-- `row(id, point, len, twist)`: `Π_(k<len) (1 + p_k^(2^twist) + r_k)` for the point numbered `id`. -/
def EqCache.row (c : EqCache S) (id : Nat) (point : List S) (len twist : Nat) : M (S × EqCache S) := do
  match c.rows.lookup (id, len, twist) with
  | some v => pure (v, c)
  | none =>
    let (coordinates, c) ← c.twistedPoint id point twist
    let product ← (List.range len).foldlM (fun product k ↦ do
      mul product (← add c.onePlusR[k]! coordinates[k]!)) (← one)
    pure (product, { c with rows := c.rows ++ [((id, len, twist), product)] })

/-- `row_from(id, point, from)`: `Π_k (1 + p_k + r_(from + k))` over the whole point (keyed `usize::MAX − from`). -/
def EqCache.rowFrom (c : EqCache S) (id : Nat) (point : List S) («from» : Nat) : M (S × EqCache S) := do
  let key := (id, 2 ^ 64 - 1 - «from», 0)
  match c.rows.lookup key with
  | some v => pure (v, c)
  | none =>
    let product ← (point.zip (c.onePlusR.drop «from»)).foldlM (fun acc (p, a) ↦ do mul acc (← add a p)) (← one)
    pure (product, { c with rows := c.rows ++ [(key, product)] })

/-- `selector(from, offset)`: `Π_(k ≥ from) eq(bit_k(offset), r_k)` over the stack's variables. -/
def EqCache.selector (c : EqCache S) («from» offset : Nat) : Nat → M (S × EqCache S)
  | 0 => do pure (← one, c)
  | fuel + 1 => do
    if «from» ≥ c.r.length then return (← one, c)
    match c.selectors.lookup («from», offset >>> «from») with
    | some v => pure (v, c)
    | none =>
      let (rest, c) ← c.selector («from» + 1) offset fuel
      let r := c.r[«from»]!
      let factor ← if offset.testBit «from» then pure r else do add (← one) r
      let v ← mul factor rest
      pure (v, { c with selectors := c.selectors ++ [((«from», offset >>> «from»), v)] })

/-- `limb_basis()`: `(1, y, y²)` as constants. -/
def limbBasis : M (List S) := [eNew 1 0 0, eNew 0 1 0, eNew 0 0 1].mapM const

end Generic

end LeanPCS.Spec.Pi1

end
