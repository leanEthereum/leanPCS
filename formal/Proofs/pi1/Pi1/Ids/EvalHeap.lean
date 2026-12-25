-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Basic
public import Pi1.Ids.EvalCore
import Base.Facts

@[expose] public section

/-!
# `C2`'s relations at `t`: the tree, the root, the quotients, the heap blocks

* **A column's variables** (`colV`): its entry's in its commitment's columns; every limb has them (`limbs_colV`), so a
  column is read at a point of at least its variables as its claim (`evAt_col`).
* **The relations at `t`** (`relsAt_eq`): `mainRelsE`'s (`mOf`), then `heapRelationsE`'s: the heap's value, the
  tree, the root, each block's leaf relation (`blockRelE`), the constraint quotient's (`heapRelationsE_mems`).
* **A quotient's terms** (`qTermsR`) read `scale · Q(t)`, `Q` the quotient's polynomial (`qTerms_eval`).
* Where the relations hold (`Hold`): the tree's and the root's identities at `t` (`treeP_eval`, `rootP_eval`), each
  block's relation at `t` (`block_eval`), the constraint quotient's value (`cq_eval`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Finset Polynomial

/-! ## A column's variables -/

/-- A heap block's leaf quotient's chunk sizes (`leafChunkOf`'s). -/
def blockSizes (blk : Block) : List ℕ := ((leafChunkOf (blk, 0)).map (·.2)).getD []

theorem leafChunkOf_eq (blk : Block) (i : ℕ) :
    leafChunkOf (blk, i) = (leafChunkOf (blk, 0)).map fun x ↦ (i, x.2) := by
  obtain ⟨lv, r, pos⟩ := blk
  cases lv <;> rfl

/-- **A column's variables** at a shape: its entry's in its commitment's columns. -/
def colV (S : Shape) : Column → ℕ
  | .table o _ => S.heights.getD o 0
  | .inverse o => S.heights.getD o 0
  | .memory _ => S.logMemory
  | .bytecodeFinal => S.logBytecode
  | .qflockSlot _ => 0
  | .qflock => S.heights.getD opSha3 0 + qflockRowBits
  | .heap => S.heap.h
  | .treeQuotient c => if c = 0 then S.heap.h else 0
  | .leafQuotient b c => (blockSizes (S.heap.blocks.getD b default)).getD c 0
  | .constraintQuotient c => (chunks (constraintCount S)).getD c 0
  | .bytecodeTuple => S.logBytecode + 4
  | .address => S.logMemory

/-- A commitment's columns. -/
def columnsOf (S : Shape) : Commitment → List (Column × ℕ × Bool)
  | .c1 => c1Columns S
  | .c2 => c2Columns S.heap.h (chunks (constraintCount S)) (leafChunksOf S)
  | .setup => setupColumns S

theorem layoutOf_eq (S : Shape) (c : Commitment) : layoutOf S c = StackLayout.new (columnsOf S c) := by
  cases c <;> rfl

theorem getD_of_mem_zipIdx {α : Type} {l : List α} {x : α} {i : ℕ} (d : α) (h : (x, i) ∈ l.zipIdx) :
    l.getD i d = x := by
  have := List.mem_zipIdx_iff_getElem?.mp h
  rw [List.getD_eq_getElem?_getD, this]
  rfl

theorem mem_leafChunksOf {S : Shape} {b : ℕ} {sizes : List ℕ} (h : (b, sizes) ∈ leafChunksOf S) :
    sizes = blockSizes (S.heap.blocks.getD b default) := by
  rw [leafChunksOf_code, Pi1.Sound.Code.leafChunksOf_eq] at h
  obtain ⟨⟨blk, i⟩, hm, he⟩ := List.mem_filterMap.mp h
  rw [leafChunkOf_eq] at he
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp he
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨rfl, rfl⟩ := hxe
  rw [getD_of_mem_zipIdx default hm, blockSizes, hx]
  rfl

/-- **Every column's entry has its variables.** -/
theorem colV_spec (S : Shape) (c : Commitment) : ∀ e ∈ columnsOf S c, e.2.1 = colV S e.1 := by
  intro e he
  cases c
  · simp only [columnsOf, c1Columns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.mem_range, List.not_mem_nil, or_false] at he
    rcases he with ((rfl | ⟨t, -, (⟨k, -, rfl⟩ | rfl)⟩) | ⟨k, -, rfl⟩) | rfl <;> rfl
  · simp only [columnsOf, c2Columns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at he
    rcases he with ((rfl | rfl | rfl) | ⟨⟨ex, cx⟩, hx, rfl⟩) | ⟨⟨b, sizes⟩, hb, ⟨ex, cx⟩, hx, rfl⟩
    · rfl
    · rfl
    · rfl
    · exact (getD_of_mem_zipIdx 0 hx).symm
    · show ex = (blockSizes (S.heap.blocks.getD b default)).getD cx 0
      rw [← mem_leafChunksOf hb]
      exact (getD_of_mem_zipIdx 0 hx).symm
  · simp only [columnsOf, setupColumns, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

/-- **Every limb of a column has its variables.** -/
theorem limbs_colV (S : Shape) (c : Commitment) (col : Column) :
    ∀ x ∈ (layoutOf S c).limbs col, x.2.1 = colV S col := by
  intro x hx
  rw [layoutOf_eq] at hx
  obtain ⟨-, -, -, e, he, h1, h2⟩ := new_blocks _ _ (mem_limbs hx)
  rw [← h2, colV_spec S c e he, h1]

section Ev

variable (D : Dep) (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (c2 : Stk) (t : E) (vals : List E)

/-- **A column's reading at a point of its commitment's relations, of at least its variables**, is its claim at a
point of polynomials agreeing with the point at `t`. -/
theorem evAt_col (hV : batchV D.shape ≤ 64) (col : Column) (hcol : ∀ j, col ≠ .qflockSlot j) (p : List E)
    (hp : IsPt D s ch fd t vals col.commitment p) (hlen : colV D.shape col ≤ p.length) (P : ℕ → Polynomial E)
    (hP : ∀ l < colV D.shape col, (P l).eval t = p.getD l 0) :
    evAt D s c1 ch fd c2 t vals col p =
      (colPoly (layoutOf D.shape col.commitment) (stackFor D c1 c2 col.commitment) col P).eval t := by
  have h1 := limbs_colV D.shape col.commitment col
  have hlv := lv_of_vars h1
  exact evAt_row D s c1 ch fd c2 t vals hV col hcol p hp (limbs_lv h1) (hlv.trans hlen) P
    fun l hl ↦ hP l (lt_of_lt_of_le hl hlv)

end Ev

/-! ## The digits -/

theorem successorsTakeE_eq (first : E) (next : E → E) (count : ℕ) :
    successorsTakeE first next count = (List.range count).map fun k ↦ next^[k] first := by
  have key : ∀ m, (List.range m).foldl (fun (acc : Array E × E) _ ↦ (acc.1.push acc.2, next acc.2))
      ((#[] : Array E), first) = (((List.range m).map fun k ↦ next^[k] first).toArray, next^[m] first) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, List.map_append,
        Function.iterate_succ_apply']
      simp
  unfold successorsTakeE
  split_ifs with h
  · subst h; rfl
  · rw [key]

theorem digitsAt_length (S : Shape) (t : E) : (digitsAt S t).length = digitCount S := by
  simp [digitsAt, digitsE, successorsTakeE_eq, digitCount]

theorem digitsAt_getD (S : Shape) (t : E) {l : ℕ} (hl : l < digitCount S) : (digitsAt S t).getD l 0 = (digitP l).eval t :=
  digitsE_getD t _ l hl

theorem digitsAt_bang (S : Shape) (t : E) {l : ℕ} (hl : l < digitCount S) : (digitsAt S t)[l]! = (digitP l).eval t := by
  rw [list_getElem!_eq_getD, digitsAt_getD S t hl]

/-- Below `k`, `w.take k` reads as `w`. -/
theorem take_getD (w : List E) {k l : ℕ} (hl : l < k) : (w.take k).getD l 0 = w.getD l 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hl]

theorem wtake_getD (S : Shape) (t : E) {k l : ℕ} (hk : k ≤ digitCount S) (hl : l < k) :
    ((digitsAt S t).take k).getD l 0 = (digitP l).eval t := by
  rw [take_getD _ hl, digitsAt_getD S t (by omega)]

theorem wtake_length (S : Shape) (t : E) {k : ℕ} (hk : k ≤ digitCount S) : ((digitsAt S t).take k).length = k := by
  rw [List.length_take, digitsAt_length]; omega

/-! ## The relations at `t` -/

/-- **`mainRelsE`** at round `0`'s challenges, `t` and the values. -/
def mOf (D : Dep) (s : St4) (ch : List E) (t : E) (vals : List E) : MainRels :=
  mainRelsE D.shape (publicWords s.1) (squaresE (ch.getD 0 0) 4) (weightsOf (ch.getD 0 0)) (ch.getD 1 0)
    (ch.getD 2 0) t (digitsAt D.shape t) vals

/-- The active-row vanishing values `Z_act` of the tables at `t`. -/
def activeOf (D : Dep) (s : St4) (t : E) : List E :=
  ((countBitsE D.shape.heights s.2).zip D.shape.heights).map fun (bs, r) ↦
    activeVanishingFromBitsE (digitsAt D.shape t) bs r

theorem relsAt_eq (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) :
    relsAt D s ch fd t vals = ((heapRelationsE D.shape (activeOf D s t) (weightsOf (ch.getD 0 0)) (ch.getD 1 0)
      (digitsAt D.shape t) (mOf D s ch t vals) (mOf D s ch t vals).relations).1.push (ringRel D fd)).toList := rfl

/-- A heap block's mixed point `o_b + w`. -/
def mixedOf (h : ℕ) (w : List E) (block : Block) : List E :=
  (List.range h).map fun l ↦
    if l < block.r then w[l]! + pointE (block.position >>> l) else pointE (block.position >>> l)

/-- **A heap block's leaf relation** (`heapBlockStepE`'s). -/
def blockRelE (h : ℕ) (active w : List E) (m : MainRels) (bi : Block × ℕ) : Relation E :=
  let n := 2 ^ bi.1.r
  let wr := w[bi.1.r]!
  let quot := fun (count : ℕ) (scale : E) ↦
    quotientTermsE (fun chunk ↦ .leafQuotient bi.2 chunk) (chunks count) w scale
  match bi.1.leaves with
  | .unused => ⟨[term .heap (mixedOf h w bi.1) 1], 1⟩
  | .memory => ⟨term .heap (mixedOf h w bi.1) m.memoryPull :: quot (degree (2 * (n - 1)) n + 1) wr, m.memoryPush⟩
  | .bytecode =>
    ⟨term .heap (mixedOf h w bi.1) m.bytecodePull :: quot (degree (2 * (n - 1)) n + 1) wr, m.bytecodePush⟩
  | .table tIdx =>
    let part := m.parts.toArray[tIdx]!
    let z := active[tIdx]!
    ⟨term .heap (mixedOf h w bi.1) (part.pull * wr + z * z) ::
      quot (tableLeafCount (tables.getD tIdx default) bi.1.r) (wr * z), part.push * wr + z * z⟩

theorem heapBlockStepE_fst (h : ℕ) (active w : List E) (m : MainRels)
    (acc : Array (Relation E) × Array (ℕ × List ℕ)) (bi : Block × ℕ) :
    (heapBlockStepE h active w m acc bi).1 = acc.1.push (blockRelE h active w m bi) := by
  obtain ⟨⟨lv, r, pos⟩, i⟩ := bi
  cases lv <;> rfl

theorem heapFold_mems (h : ℕ) (active w : List E) (m : MainRels) :
    ∀ (l : List (Block × ℕ)) (acc : Array (Relation E) × Array (ℕ × List ℕ)),
      (∀ r ∈ acc.1, r ∈ (l.foldl (heapBlockStepE h active w m) acc).1) ∧
        ∀ bi ∈ l, blockRelE h active w m bi ∈ (l.foldl (heapBlockStepE h active w m) acc).1
  | [], _ => ⟨fun _ h ↦ h, by simp⟩
  | bi :: l, acc => by
    obtain ⟨h1, h2⟩ := heapFold_mems h active w m l (heapBlockStepE h active w m acc bi)
    rw [heapBlockStepE_fst] at h1
    simp only [List.foldl_cons]
    refine ⟨fun r hr ↦ h1 r (Array.mem_push.mpr (Or.inl hr)), fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1 _ (Array.mem_push.mpr (Or.inr rfl))
    · exact h2 x hx

/-- The heap's value relation. -/
def heapValRel (S : Shape) (w : List E) (m : MainRels) : Relation E := ⟨[term .heap (w.take S.heap.h) 1], m.heapValue⟩

/-- The tree's relation. -/
def treeRel (S : Shape) (w : List E) (m : MainRels) : Relation E :=
  ⟨[term .heap ((w.drop 1).take S.heap.h) w[1]!,
    term .heap ((w.take S.heap.h).set 0 ((w.take S.heap.h)[0]! + 1)) (w[1]! * m.heapValue),
    term (.treeQuotient 0) (w.take S.heap.h) w[S.heap.h]!, term (.treeQuotient 1) [] (w[S.heap.h]! * w[S.heap.h]!)], 0⟩

/-- The root's relation. -/
def rootRel (S : Shape) (weights : List E) (beta : E) : Relation E :=
  ⟨[term .heap ((List.range S.heap.h).map fun l ↦ if l = 0 then (1 : E) else 0)
    (beta + weights[0]! * sepState + weights[1]! + weights[2]!)],
    beta + weights[0]! * sepState + weights[1]! * gpow (2 ^ S.logBytecode - 1) + weights[2]!⟩

/-- The constraint quotient's relation. -/
def cqRel (S : Shape) (w : List E) (m : MainRels) : Relation E :=
  ⟨quotientTermsE .constraintQuotient (chunks (constraintCount S)) w 1, m.constraintValue⟩

/-- **`C2`'s relations** are in `heapRelationsE`'s. -/
theorem heapRelationsE_mems (S : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (rels : Array (Relation E)) :
    (∀ r ∈ rels, r ∈ (heapRelationsE S active weights beta w m rels).1) ∧
      heapValRel S w m ∈ (heapRelationsE S active weights beta w m rels).1 ∧
      treeRel S w m ∈ (heapRelationsE S active weights beta w m rels).1 ∧
      rootRel S weights beta ∈ (heapRelationsE S active weights beta w m rels).1 ∧
      cqRel S w m ∈ (heapRelationsE S active weights beta w m rels).1 ∧
      ∀ bi ∈ S.heap.blocks.zipIdx, blockRelE S.heap.h active w m bi ∈ (heapRelationsE S active weights beta w m rels).1 := by
  unfold heapRelationsE
  dsimp only
  obtain ⟨h1, h2⟩ := heapFold_mems S.heap.h active w m S.heap.blocks.zipIdx
    ((((rels.push (heapValRel S w m)).push (treeRel S w m)).push (rootRel S weights beta)), #[])
  refine ⟨fun r hr ↦ Array.mem_push.mpr (Or.inl (h1 r (by simp [hr]))), Array.mem_push.mpr (Or.inl (h1 _ (by simp))),
    Array.mem_push.mpr (Or.inl (h1 _ (by simp))), Array.mem_push.mpr (Or.inl (h1 _ (by simp))),
    Array.mem_push.mpr (Or.inr rfl), fun bi hbi ↦ Array.mem_push.mpr (Or.inl (h2 bi hbi))⟩

section Rels

variable (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E)

/-- **A relation of `heapRelationsE`'s is one at `t`.** -/
theorem mem_relsAt_of_heap {r : Relation E}
    (h : r ∈ (heapRelationsE D.shape (activeOf D s t) (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (digitsAt D.shape t)
      (mOf D s ch t vals) (mOf D s ch t vals).relations).1) : r ∈ relsAt D s ch fd t vals := by
  rw [relsAt_eq, Array.toList_push]
  exact List.mem_append_left _ (Array.mem_toList_iff.mpr h)

variable {D s ch fd t vals} in
/-- **`mainRelsE`'s relations are at `t`.** -/
theorem mem_relsAt_of_main {r : Relation E} (h : r ∈ (mOf D s ch t vals).relations) : r ∈ relsAt D s ch fd t vals :=
  mem_relsAt_of_heap D s ch fd t vals ((heapRelationsE_mems _ _ _ _ _ _ _).1 r h)

end Rels

/-! ## The relations holding -/

/-- **The relations at `t` hold** (untwisted, on one commitment) under `evAt`, the batch over at most `64`
variables. -/
structure Hold (D : Dep) (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (c2 : Stk) (t : E) (vals : List E) :
    Prop where
  hV : batchV D.shape ≤ 64
  hold : ∀ r ∈ relsAt D s ch fd t vals, (∀ tm ∈ r.terms, tm.twist = 0 ∧ tm.column.commitment = r.commitment) →
    RelHolds (evAt D s c1 ch fd c2 t vals) r

theorem commitment_of {r : Relation E} {c : Commitment} (h : ∀ tm ∈ r.terms, tm.column.commitment = c) :
    ∀ tm ∈ r.terms, tm.column.commitment = r.commitment := by
  intro tm htm
  unfold Relation.commitment
  rcases hr : r.terms with _ | ⟨tm0, rest⟩
  · rw [hr] at htm; simp at htm
  · rw [h tm htm]
    simp only [List.head?_cons, Option.map_some, Option.getD_some]
    exact (h tm0 (by rw [hr]; exact List.mem_cons_self)).symm

theorem Hold.of {D : Dep} {s : St4} {c1 : Stk} {ch : List E} {fd : Done} {c2 : Stk} {t : E} {vals : List E}
    (H : Hold D s c1 ch fd c2 t vals) {r : Relation E} (hr : r ∈ relsAt D s ch fd t vals) (c : Commitment)
    (h : ∀ tm ∈ r.terms, tm.twist = 0 ∧ tm.column.commitment = c) : RelHolds (evAt D s c1 ch fd c2 t vals) r :=
  H.hold r hr fun tm htm ↦ ⟨(h tm htm).1, commitment_of (fun tm htm ↦ (h tm htm).2) tm htm⟩

theorem isPt_of {D : Dep} {s : St4} {ch : List E} {fd : Done} {t : E} {vals : List E} {r : Relation E}
    (hr : r ∈ relsAt D s ch fd t vals) {c : Commitment} (h : ∀ tm ∈ r.terms, tm.column.commitment = c)
    {tm : Term E} (htm : tm ∈ r.terms) : IsPt D s ch fd t vals c tm.point :=
  ⟨r, hr, (commitment_of h tm htm).symm.trans (h tm htm), tm, htm, rfl⟩

/-! ## A quotient's terms -/

/-- **`quotient_terms`' terms**, chunk `k` on: `scale · Π_{c'<c} w_{e_c'}` times chunk `c` at `w_{<e_c}`. -/
def qTermsR (column : ℕ → Column) (w : List E) : List ℕ → ℕ → E → List (Term E)
  | [], _, _ => []
  | e :: rest, k, sc => term (column k) (w.take e) sc :: qTermsR column w rest (k + 1) (sc * w[e]!)

theorem qFold_eq (column : ℕ → Column) (w : List E) :
    ∀ (sizes : List ℕ) (k : ℕ) (arr : Array (Term E)) (sc : E),
      ((sizes.zipIdx k).foldl (fun (acc : Array (Term E) × E) (ec : ℕ × ℕ) ↦
        (acc.1.push (term (column ec.2) (w.take ec.1) acc.2), acc.2 * w[ec.1]!)) (arr, sc)).1 =
        arr ++ (qTermsR column w sizes k sc).toArray
  | [], _, arr, _ => by simp [qTermsR]
  | e :: rest, k, arr, sc => by
    rw [List.zipIdx_cons, List.foldl_cons, qFold_eq column w rest (k + 1)]
    simp [qTermsR]

theorem quotientTermsE_eq (column : ℕ → Column) (sizes : List ℕ) (w : List E) (scale : E) :
    quotientTermsE column sizes w scale = qTermsR column w sizes 0 scale := by
  unfold quotientTermsE
  rw [qFold_eq column w sizes 0 #[] scale]
  simp

theorem mem_qTermsR (column : ℕ → Column) (w : List E) :
    ∀ (sizes : List ℕ) (k : ℕ) (sc : E), ∀ tm ∈ qTermsR column w sizes k sc,
      ∃ i < sizes.length, tm.column = column (k + i) ∧ tm.point = w.take (sizes.getD i 0) ∧ tm.twist = 0
  | [], _, _, tm, h => by simp [qTermsR] at h
  | e :: rest, k, sc, tm, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl, rfl, rfl⟩
    · obtain ⟨i, hi, h1, h2, h3⟩ := mem_qTermsR column w rest (k + 1) _ tm h
      exact ⟨i + 1, by simp; omega, by rw [h1]; congr 1; omega, by simpa using h2, h3⟩

theorem quotP_cons (S : Shape) (c2 : Stk) (column : ℕ → Column) (e : ℕ) (rest : List ℕ) :
    quotP S c2 column (e :: rest) =
      c2P S c2 (column 0) digitP + digitP e * quotP S c2 (fun c ↦ column (c + 1)) rest := by
  unfold quotP
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
    List.range_zero, List.map_nil, List.prod_nil, mul_one, ← List.sum_map_mul_left]
  refine congrArg (fun z ↦ c2P S c2 (column 0) digitP + z) ?_
  refine congrArg List.sum (List.map_congr_left fun c _ ↦ ?_)
  show c2P S c2 (column (c + 1)) digitP *
      ((List.range (c + 1)).map fun c' ↦ digitP ((e :: rest).getD c' 0)).prod =
    digitP e * (c2P S c2 (column (c + 1)) digitP * ((List.range c).map fun c' ↦ digitP (rest.getD c' 0)).prod)
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  have h : ((fun c' ↦ digitP ((e :: rest).getD c' 0)) ∘ Nat.succ) = fun c' ↦ digitP (rest.getD c' 0) :=
    funext fun c' ↦ by simp
  rw [h, List.getD_cons_zero]
  ring

/-- **A quotient's terms read `scale · Q(t)`**, where each chunk reads its claim at the digits. -/
theorem qTerms_eval (S : Shape) (c2 : Stk) (ev : Column → List E → E) (w : List E) (t : E) (column : ℕ → Column) :
    ∀ (sizes : List ℕ) (k : ℕ) (sc : E),
      (∀ i < sizes.length, ev (column (k + i)) (w.take (sizes.getD i 0)) =
        (c2P S c2 (column (k + i)) digitP).eval t) →
      (∀ i < sizes.length, w[sizes.getD i 0]! = (digitP (sizes.getD i 0)).eval t) →
      ((qTermsR column w sizes k sc).map fun tm ↦ tm.coefficient * ev tm.column tm.point).sum =
        sc * (quotP S c2 (fun c ↦ column (k + c)) sizes).eval t
  | [], _, _, _, _ => by simp [qTermsR, quotP]
  | e :: rest, k, sc, hev, hw => by
    simp only [qTermsR, List.map_cons, List.sum_cons, term]
    rw [qTerms_eval S c2 ev w t column rest (k + 1) (sc * w[e]!)
      (fun i hi ↦ by simpa [show k + 1 + i = k + (i + 1) by omega] using hev (i + 1) (by simp; omega))
      (fun i hi ↦ by simpa using hw (i + 1) (by simp; omega)), quotP_cons]
    have h0 := hev 0 (by simp)
    have hw0 := hw 0 (by simp)
    simp only [List.getD_cons_zero, add_zero] at h0 hw0
    rw [h0, hw0, Polynomial.eval_add, Polynomial.eval_mul]
    have e1 : (fun c ↦ column (k + 1 + c)) = fun c ↦ (fun c ↦ column (k + c)) (c + 1) :=
      funext fun c ↦ by congr 1; omega
    rw [e1]
    ring_nf

theorem qTermsR_get (column : ℕ → Column) (w : List E) :
    ∀ (sizes : List ℕ) (k : ℕ) (sc : E), ∀ i < sizes.length,
      ∃ tm ∈ qTermsR column w sizes k sc, tm.column = column (k + i) ∧ tm.point = w.take (sizes.getD i 0)
  | [], _, _, i, hi => absurd hi (by simp)
  | e :: rest, k, sc, 0, _ => ⟨_, List.mem_cons_self, rfl, rfl⟩
  | e :: rest, k, sc, i + 1, hi => by
    obtain ⟨tm, htm, h1, h2⟩ := qTermsR_get column w rest (k + 1) (sc * w[e]!) i (by simp at hi; omega)
    exact ⟨tm, List.mem_cons_of_mem _ htm, by rw [h1]; congr 1; omega, by simpa using h2⟩

/-! ## A block's pull, push, quotient and scale -/

/-- **A heap block's pull, push, leaf-quotient count and scale** (`heapBlockStepE`'s). -/
def blockPPCS (active w : List E) (m : MainRels) (blk : Block) : E × E × ℕ × E :=
  let n := 2 ^ blk.r
  let wr := w[blk.r]!
  match blk.leaves with
  | .unused => (1, 1, 0, 1)
  | .memory => (m.memoryPull, m.memoryPush, degree (2 * (n - 1)) n + 1, wr)
  | .bytecode => (m.bytecodePull, m.bytecodePush, degree (2 * (n - 1)) n + 1, wr)
  | .table tIdx =>
    let part := m.parts.toArray[tIdx]!
    let z := active[tIdx]!
    (part.pull * wr + z * z, part.push * wr + z * z, tableLeafCount (tables.getD tIdx default) blk.r, wr * z)

theorem chunks_zero : chunks 0 = [] := rfl

theorem blockRelE_eq (h : ℕ) (active w : List E) (m : MainRels) (bi : Block × ℕ) :
    blockRelE h active w m bi = ⟨term .heap (mixedOf h w bi.1) (blockPPCS active w m bi.1).1 ::
      qTermsR (fun chunk ↦ .leafQuotient bi.2 chunk) w (chunks (blockPPCS active w m bi.1).2.2.1) 0
        (blockPPCS active w m bi.1).2.2.2, (blockPPCS active w m bi.1).2.1⟩ := by
  obtain ⟨⟨lv, r, pos⟩, i⟩ := bi
  cases lv <;> simp [blockRelE, blockPPCS, quotientTermsE_eq, chunks_zero, qTermsR]

theorem blockSizes_eq (active w : List E) (m : MainRels) (blk : Block) :
    blockSizes blk = chunks (blockPPCS active w m blk).2.2.1 := by
  obtain ⟨lv, r, pos⟩ := blk
  cases lv <;> rfl

/-! ## `C2`'s identities at `t` -/

/-- **The heap's shape facts** the identities read: the blocks' heights and every chunk inside the digits. -/
structure HeapOK (S : Shape) : Prop where
  blocks_r : ∀ b ∈ S.heap.blocks, b.r ≤ S.heap.h
  sizes : ∀ b ∈ S.heap.blocks, ∀ e ∈ blockSizes b, e < digitCount S
  cq : ∀ e ∈ chunks (constraintCount S), e < digitCount S

theorem h_lt_digitCount (S : Shape) : S.heap.h < digitCount S := by unfold digitCount; omega

section Ids

variable {D : Dep} {s : St4} {c1 : Stk} {ch : List E} {fd : Done} {c2 : Stk} {t : E} {vals : List E}
  (H : Hold D s c1 ch fd c2 t vals)
include H

theorem ev_c2 (col : Column) (hc : col.commitment = .c2) (hcol : ∀ j, col ≠ .qflockSlot j) (p : List E)
    (hp : IsPt D s ch fd t vals .c2 p) (P : ℕ → Polynomial E) (hlen : colV D.shape col ≤ p.length)
    (hP : ∀ l < colV D.shape col, (P l).eval t = p.getD l 0) :
    evAt D s c1 ch fd c2 t vals col p = (c2P D.shape c2 col P).eval t := by
  have := evAt_col D s c1 ch fd c2 t vals H.hV col hcol p (hc ▸ hp) hlen P hP
  rw [hc] at this
  exact this

/-- `C2`'s heap at the digits `w_{<h}`. -/
theorem ev_heapAt (p : List E) (hp : IsPt D s ch fd t vals .c2 p) (P : ℕ → Polynomial E) (hlen : D.shape.heap.h ≤ p.length)
    (hP : ∀ l < D.shape.heap.h, (P l).eval t = p.getD l 0) :
    evAt D s c1 ch fd c2 t vals .heap p = (c2P D.shape c2 .heap P).eval t :=
  ev_c2 H .heap rfl (fun _ h ↦ by cases h) p hp P hlen hP

omit H in
theorem heap_mems :
    let R := (heapRelationsE D.shape (activeOf D s t) (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (digitsAt D.shape t)
      (mOf D s ch t vals) (mOf D s ch t vals).relations).1
    heapValRel D.shape (digitsAt D.shape t) (mOf D s ch t vals) ∈ R ∧ treeRel D.shape (digitsAt D.shape t) (mOf D s ch t vals) ∈ R ∧
      rootRel D.shape (weightsOf (ch.getD 0 0)) (ch.getD 1 0) ∈ R ∧ cqRel D.shape (digitsAt D.shape t) (mOf D s ch t vals) ∈ R :=
  let h := heapRelationsE_mems D.shape (activeOf D s t) (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (digitsAt D.shape t)
    (mOf D s ch t vals) (mOf D s ch t vals).relations
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **The heap's value** is the heap's claim at the digits. -/
theorem heapValue_eval : (mOf D s ch t vals).heapValue = (c2P D.shape c2 .heap digitP).eval t := by
  have hr := mem_relsAt_of_heap D s ch fd t vals (heap_mems (D := D) (s := s) (ch := ch) (t := t) (vals := vals)).1
  have hc : ∀ tm ∈ (heapValRel D.shape (digitsAt D.shape t) (mOf D s ch t vals)).terms, tm.column.commitment = .c2 := by
    simp [heapValRel, term, Column.commitment]
  have hh := H.of hr .c2 (by simp [heapValRel, term, Column.commitment])
  simp only [RelHolds, heapValRel, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_mul] at hh
  rw [← hh]
  exact ev_heapAt H ((digitsAt D.shape t).take D.shape.heap.h) (isPt_of hr hc (List.mem_singleton_self _))
    digitP (by rw [wtake_length _ _ (h_lt_digitCount _).le]) fun l hl ↦ by rw [wtake_getD _ _ (h_lt_digitCount _).le hl]

/-- **The tree's identity at `t`.** -/
theorem treeP_eval : (treeP D.shape c2).eval t = 0 := by
  have hr := mem_relsAt_of_heap D s ch fd t vals (heap_mems (D := D) (s := s) (ch := ch) (t := t) (vals := vals)).2.1
  have hc : ∀ tm ∈ (treeRel D.shape (digitsAt D.shape t) (mOf D s ch t vals)).terms, tm.column.commitment = .c2 := by
    simp [treeRel, term, Column.commitment]
  have hh := H.of hr .c2 fun tm htm ↦ ⟨by
    simp only [treeRel, term, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl | rfl | rfl <;> rfl, hc tm htm⟩
  have hv := heapValue_eval H
  have hh0 := h_lt_digitCount D.shape
  have hw1 : (digitsAt D.shape t)[1]! = (digitP 1).eval t := digitsAt_bang _ t (by unfold digitCount; omega)
  have hwh := digitsAt_bang D.shape t hh0
  have eS := ev_heapAt H (((digitsAt D.shape t).drop 1).take D.shape.heap.h)
    (isPt_of hr hc (tm := term .heap (((digitsAt D.shape t).drop 1).take D.shape.heap.h) (digitsAt D.shape t)[1]!)
      (by simp [treeRel])) (fun l ↦ digitP (l + 1)) (by
        simp only [List.drop_one, List.length_take, List.length_tail, digitsAt_length, le_inf_iff, Std.le_refl, true_and]
        unfold digitCount; omega) fun l hl ↦ by
    rw [take_getD _ hl, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      digitsAt_getD D.shape t (by omega), add_comm]
  have eN := ev_heapAt H (((digitsAt D.shape t).take D.shape.heap.h).set 0 (((digitsAt D.shape t).take D.shape.heap.h)[0]! + 1))
    (isPt_of hr hc (tm := term .heap (((digitsAt D.shape t).take D.shape.heap.h).set 0
      (((digitsAt D.shape t).take D.shape.heap.h)[0]! + 1)) ((digitsAt D.shape t)[1]! * (mOf D s ch t vals).heapValue))
      (by simp [treeRel])) (fun l ↦ if l = 0 then digitP 0 + 1 else digitP l)
    (by simp only [List.length_set]; rw [wtake_length _ _ hh0.le]) fun l hl ↦ by
      have hl' : l < ((digitsAt D.shape t).take D.shape.heap.h).length := by rw [wtake_length _ _ hh0.le]; exact hl
      rw [List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases h0 : l = 0
      · subst h0
        simp only [↓reduceIte, hl', Option.getD_some, Polynomial.eval_add, Polynomial.eval_one]
        rw [list_getElem!_eq_getD, wtake_getD _ _ hh0.le hl]
      · rw [ite_eq_right (Ne.symm h0), ← List.getD_eq_getElem?_getD, wtake_getD _ _ hh0.le hl]
        simp [h0]
  have eQ0 := ev_c2 H (.treeQuotient 0) rfl (fun _ h ↦ by cases h) ((digitsAt D.shape t).take D.shape.heap.h)
    (isPt_of hr hc (tm := term (.treeQuotient 0) ((digitsAt D.shape t).take D.shape.heap.h) (digitsAt D.shape t)[D.shape.heap.h]!)
      (by simp [treeRel])) digitP
    (by simp only [colV, ↓reduceIte]; rw [wtake_length _ _ hh0.le]) fun l hl ↦ by
      rw [wtake_getD _ _ hh0.le (by simpa [colV] using hl)]
  have eQ1 := ev_c2 H (.treeQuotient 1) rfl (fun _ h ↦ by cases h) []
    (isPt_of hr hc (tm := term (.treeQuotient 1) [] ((digitsAt D.shape t)[D.shape.heap.h]! * (digitsAt D.shape t)[D.shape.heap.h]!))
      (by simp [treeRel])) digitP (by simp [colV]) fun l hl ↦ by simp [colV] at hl
  simp only [RelHolds, treeRel, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hh
  rw [eS, eN, eQ0, eQ1, hv, hw1, hwh] at hh
  simp only [treeP, Polynomial.eval_add, Polynomial.eval_mul]
  linear_combination hh

/-- **The root's identity at `t`.** -/
theorem rootP_eval : (rootP D.shape c2 (weightsOf (ch.getD 0 0)) (ch.getD 1 0)).eval t = 0 := by
  have hr := mem_relsAt_of_heap D s ch fd t vals (heap_mems (D := D) (s := s) (ch := ch) (t := t) (vals := vals)).2.2.1
  have hc : ∀ tm ∈ (rootRel D.shape (weightsOf (ch.getD 0 0)) (ch.getD 1 0)).terms, tm.column.commitment = .c2 := by
    simp [rootRel, term, Column.commitment]
  have hh := H.of hr .c2 fun tm htm ↦ ⟨by
    simp only [rootRel, term, List.mem_singleton] at htm
    rw [htm], hc tm htm⟩
  have e := ev_heapAt H ((List.range D.shape.heap.h).map fun l ↦ if l = 0 then (1 : E) else 0)
    (isPt_of hr hc (List.mem_singleton_self _)) (fun l ↦ if l = 0 then 1 else 0)
    (by simp) fun l hl ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
      by_cases h0 : l = 0 <;> simp [h0]
  simp only [RelHolds, rootRel, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hh
  rw [e] at hh
  simp only [list_getElem!_eq_getD] at hh
  simp only [rootP, rootInit, rootFin, Polynomial.eval_add, Polynomial.eval_mul, eval_C]
  rw [hh]
  exact CharTwo.add_self_eq_zero _

/-- **The constraint quotient's value** is its polynomial at `t`. -/
theorem cq_eval (hS : HeapOK D.shape) :
    (mOf D s ch t vals).constraintValue =
      (quotP D.shape c2 Column.constraintQuotient (chunks (constraintCount D.shape))).eval t := by
  have hr := mem_relsAt_of_heap D s ch fd t vals (heap_mems (D := D) (s := s) (ch := ch) (t := t) (vals := vals)).2.2.2
  have hc : ∀ tm ∈ (cqRel D.shape (digitsAt D.shape t) (mOf D s ch t vals)).terms, tm.column.commitment = .c2 := by
    intro tm htm
    simp only [cqRel, quotientTermsE_eq] at htm
    obtain ⟨i, -, h1, -, -⟩ := mem_qTermsR _ _ _ _ _ tm htm
    rw [h1]; rfl
  have hh := H.of hr .c2 fun tm htm ↦ ⟨by
    simp only [cqRel, quotientTermsE_eq] at htm
    obtain ⟨i, -, -, -, h3⟩ := mem_qTermsR _ _ _ _ _ tm htm
    exact h3, hc tm htm⟩
  simp only [RelHolds, cqRel, quotientTermsE_eq] at hh
  rw [← hh, qTerms_eval D.shape c2 _ (digitsAt D.shape t) t _ _ 0 1 (fun i hi ↦ ?_) (fun i hi ↦ ?_), one_mul]
  · simp only [zero_add]
  · have he := hS.cq _ (Base.getD_mem' hi)
    obtain ⟨tm, htm, -, h2⟩ := qTermsR_get Column.constraintQuotient (digitsAt D.shape t) _ 0 1 i hi
    have hp : IsPt D s ch fd t vals .c2 ((digitsAt D.shape t).take ((chunks (constraintCount D.shape)).getD i 0)) :=
      h2 ▸ isPt_of hr hc (by simp only [cqRel, quotientTermsE_eq]; exact htm)
    refine ev_c2 H _ rfl (fun _ h ↦ by cases h) _ hp digitP (by simp only [colV, zero_add]; rw [wtake_length _ _ he.le])
      fun l hl ↦ ?_
    rw [wtake_getD _ _ he.le (by simpa [colV] using hl)]
  · exact digitsAt_bang _ _ (hS.cq _ (Base.getD_mem' hi))

/-- **A heap block's leaf relation at `t`**: `R(o_b + t) · pull + scale · Q_b(t) = push`. -/
theorem block_eval (hS : HeapOK D.shape) (bi : Block × ℕ) (hbi : bi ∈ D.shape.heap.blocks.zipIdx) :
    (blockPPCS (activeOf D s t) (digitsAt D.shape t) (mOf D s ch t vals) bi.1).1 *
        (c2P D.shape c2 .heap (mixP bi.1)).eval t +
      (blockPPCS (activeOf D s t) (digitsAt D.shape t) (mOf D s ch t vals) bi.1).2.2.2 *
        (quotP D.shape c2 (Column.leafQuotient bi.2)
          (chunks (blockPPCS (activeOf D s t) (digitsAt D.shape t) (mOf D s ch t vals) bi.1).2.2.1)).eval t =
      (blockPPCS (activeOf D s t) (digitsAt D.shape t) (mOf D s ch t vals) bi.1).2.1 := by
  generalize hX : blockPPCS (activeOf D s t) (digitsAt D.shape t) (mOf D s ch t vals) bi.1 = X
  have hmem := (heapRelationsE_mems D.shape (activeOf D s t) (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (digitsAt D.shape t)
    (mOf D s ch t vals) (mOf D s ch t vals).relations).2.2.2.2.2 bi hbi
  have hr := mem_relsAt_of_heap D s ch fd t vals hmem
  rw [blockRelE_eq, hX] at hr
  have hblk : D.shape.heap.blocks.getD bi.2 default = bi.1 := getD_of_mem_zipIdx default hbi
  have hbm : bi.1 ∈ D.shape.heap.blocks := List.fst_mem_of_mem_zipIdx hbi
  have hc : ∀ tm ∈ (⟨term .heap (mixedOf D.shape.heap.h (digitsAt D.shape t) bi.1) X.1 ::
      qTermsR (fun chunk ↦ .leafQuotient bi.2 chunk) (digitsAt D.shape t) (chunks X.2.2.1) 0 X.2.2.2, X.2.1⟩ :
        Relation E).terms, tm.twist = 0 ∧ tm.column.commitment = .c2 := by
    intro tm htm
    rcases List.mem_cons.mp htm with rfl | htm
    · exact ⟨rfl, rfl⟩
    · obtain ⟨i, -, h1, -, h3⟩ := mem_qTermsR _ _ _ _ _ tm htm
      exact ⟨h3, by rw [h1]; rfl⟩
  have hh := H.of hr .c2 hc
  simp only [RelHolds, List.map_cons, List.sum_cons, term] at hh
  have hsz : ∀ e ∈ chunks X.2.2.1, e < digitCount D.shape := fun e he ↦
    hS.sizes _ hbm e (by rw [blockSizes_eq (activeOf D s t) (digitsAt D.shape t) (mOf D s ch t vals), hX]; exact he)
  have hsz' : blockSizes bi.1 = chunks X.2.2.1 := by
    rw [blockSizes_eq (activeOf D s t) (digitsAt D.shape t) (mOf D s ch t vals), hX]
  rw [qTerms_eval D.shape c2 _ (digitsAt D.shape t) t _ _ 0 X.2.2.2 (fun i hi ↦ ?_)
    (fun i hi ↦ digitsAt_bang _ _ (hsz _ (Base.getD_mem' hi)))] at hh
  · have eR := ev_heapAt H (mixedOf D.shape.heap.h (digitsAt D.shape t) bi.1)
      (isPt_of hr (fun tm htm ↦ (hc tm htm).2) List.mem_cons_self) (mixP bi.1) (by simp [mixedOf]) fun l hl ↦ by
        simp only [mixedOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some,
          Option.getD_some, mixP]
        split_ifs
        · rw [Polynomial.eval_add, eval_C, digitsAt_bang D.shape t (by have := h_lt_digitCount D.shape; omega)]
        · rw [eval_C]
    rw [eR] at hh
    have e0 : (fun c ↦ Column.leafQuotient bi.2 (0 + c)) = Column.leafQuotient bi.2 := funext fun c ↦ by rw [zero_add]
    rw [e0] at hh
    linear_combination hh
  · have he := hsz _ (Base.getD_mem' hi)
    obtain ⟨tm, htm, -, h2⟩ := qTermsR_get (fun chunk ↦ Column.leafQuotient bi.2 chunk) (digitsAt D.shape t) _ 0 X.2.2.2 i hi
    have hp : IsPt D s ch fd t vals .c2 ((digitsAt D.shape t).take ((chunks X.2.2.1).getD i 0)) :=
      h2 ▸ isPt_of hr (fun tm htm ↦ (hc tm htm).2) (List.mem_cons_of_mem _ htm)
    refine ev_c2 H _ rfl (fun _ h ↦ by cases h) _ hp digitP ?_ fun l hl ↦ ?_
    · simp only [colV, hblk, hsz', zero_add]
      rw [wtake_length _ _ he.le]
    · simp only [colV, hblk, hsz', zero_add] at hl
      rw [wtake_getD _ _ he.le hl]

end Ids

end Pi1.Ids

end

/-- info: 'Pi1.Ids.heapRelationsE_mems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.heapRelationsE_mems

/-- info: 'Pi1.Ids.qTerms_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.qTerms_eval

/-- info: 'Pi1.Ids.evAt_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.evAt_col

/-- info: 'Pi1.Ids.treeP_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.treeP_eval

/-- info: 'Pi1.Ids.rootP_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.rootP_eval

/-- info: 'Pi1.Ids.block_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.block_eval

/-- info: 'Pi1.Ids.cq_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.cq_eval
