-- New here: every honest relation's column terms are placed (completeness, the batch's reading).
module

public import Pi1.Complete.Glue.Placed.Cols
public import Pi1.Complete.Core.Rel.Statement
public import Pi1.Ids.EvalKinds
import Base.Facts

/-!
# The honest relations' terms are placed

At a shape with the main and heap facts (`MainShape`, `HeapOK`), every relation at `t` (`relationsWith`) has its terms
on one commitment, and each of its column terms (not a `q_flock` slot) has its column listed in that commitment's
list with its variables (`ColIn`) and a point of at least those variables (**`relationsWith_placed`**), walked by
kind as `relationsWith_good`: the tables' parts (`tablePartE_cols`), the memory's, the bytecode's, the
setup's, the constraint relation's (`constraintRelationE_placed`), and `C2`'s: the heap's value, tree and root, the
constraint quotient's chunks, each heap block's.
-/

@[expose] public section

namespace Pi1.Complete.Glue.Placed

open LeanVM.Parameters Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Pi1.Ids Pi1.Complete.Core

/-- **A term placed**: a column term's column listed, its point of at least the column's variables. -/
def TPlaced (X : Shape) (tm : Term E) : Prop :=
  (∀ j, tm.column ≠ .qflockSlot j) → ColIn X tm.column ∧ colV X tm.column ≤ tm.point.length

/-- **A relation placed**: its terms on one commitment, each placed. -/
def RPlaced (X : Shape) (r : Relation E) : Prop :=
  (∃ c, ∀ tm ∈ r.terms, tm.column.commitment = c) ∧ ∀ tm ∈ r.terms, TPlaced X tm

/-- A listed column on a long enough point gives a placed term. -/
theorem tplaced_of {X : Shape} {tm : Term E} (hc : ColIn X tm.column) (hl : colV X tm.column ≤ tm.point.length) :
    TPlaced X tm := fun _ ↦ ⟨hc, hl⟩

/-- A one-term relation on a listed column and long enough point is placed. -/
theorem rplaced_single {X : Shape} (col : Column) (p : List E) (k v : E) (hc : ColIn X col)
    (hl : colV X col ≤ p.length) : RPlaced X ⟨[term col p k], v⟩ :=
  ⟨⟨col.commitment, fun tm htm ↦ by simp only [List.mem_singleton] at htm; subst htm; rfl⟩,
    fun tm htm ↦ by simp only [List.mem_singleton] at htm; subst htm; exact tplaced_of hc hl⟩

/-- The first `k ≤ digitCount X` digits have length `k`. -/
theorem take_len {X : Shape} (_hM : MainShape X) (t : E) {k : ℕ} (hk : k ≤ digitCount X) :
    ((digitsAt X t).take k).length = k := wtake_length X t hk

/-- For `k ≤ digitCount X`, the first `k` digits of `t` number at least `k`. -/
theorem le_take_len {X : Shape} (hM : MainShape X) (t : E) {k : ℕ} (hk : k ≤ digitCount X) :
    k ≤ ((digitsAt X t).take k).length := by rw [take_len hM t hk]

theorem height_lt {X : Shape} (hM : MainShape X) {o : ℕ} (ho : o < 6) : X.heights.getD o 0 < digitCount X :=
  hM.heights o ho

/-- A table column's term at its height's digits is placed. -/
theorem table_tplaced {X : Shape} (hM : MainShape X) (t : E) {tab : Table} (ht : tab ∈ tables) {c : ℕ}
    (hc : c < tab.width) (k : E) :
    TPlaced X (term (.table tab.opcode c) ((digitsAt X t).take (X.heights.getD tab.opcode 0)) k) := by
  obtain ⟨ho, hg⟩ := table_mem ht
  refine tplaced_of (colIn_table ho (by rw [hg]; exact hc)) ?_
  exact le_take_len hM t (height_lt hM ho).le

/-! ## The constraint relation -/

/-- A constraint term: on `C1`, placed. -/
def CPlaced (X : Shape) (tm : Term E) : Prop := tm.column.commitment = .c1 ∧ TPlaced X tm

theorem slotStep_placed {X : Shape} (hM : MainShape X) (t : E) (table : Table) (ht : table ∈ tables) (y : List E)
    (lift gamma : E) :
    ∀ (L : List (String × ℕ)) (acc : ConstraintAcc), (∀ nc ∈ L, nc.2 < table.width) →
      (∀ tm ∈ acc.2.1, CPlaced X tm) →
      ∀ tm ∈ (L.foldl (constraintSlotStepE table (X.heights.getD table.opcode 0) (digitsAt X t) y lift gamma)
        acc).2.1, CPlaced X tm
  | [], _, _, h => h
  | (name, col) :: L, ⟨known, terms, power⟩, hL, h => by
    rw [List.foldl_cons]
    refine slotStep_placed hM t table ht y lift gamma L _ (fun nc hnc ↦ hL nc (List.mem_cons_of_mem _ hnc))
      fun tm htm ↦ ?_
    unfold constraintSlotStepE at htm
    dsimp only at htm
    rcases hs : keccakSlot name with _ | slot <;> simp only [hs] at htm
    · exact h tm htm
    · simp only [Array.mem_push] at htm
      rcases htm with (htm | rfl) | rfl
      · exact h tm htm
      · exact ⟨rfl, table_tplaced hM t ht (hL (name, col) List.mem_cons_self) _⟩
      · exact ⟨rfl, fun hcol ↦ absurd rfl (hcol slot)⟩

theorem tableStep_placed {X : Shape} (hM : MainShape X) (gamma t : E) (acc : ConstraintAcc)
    (tp : Table × TablePart E) (ht : tp.1 ∈ tables) (hacc : ∀ tm ∈ acc.2.1, CPlaced X tm) :
    ∀ tm ∈ (constraintTableStepE X gamma t (digitsAt X t) acc tp).2.1, CPlaced X tm := by
  obtain ⟨known, terms, power⟩ := acc
  obtain ⟨tab, part⟩ := tp
  dsimp only at ht
  obtain ⟨ho, hg⟩ := table_mem ht
  have hinv : ∀ c, CPlaced X (term (.inverse tab.opcode) ((digitsAt X t).take (X.heights.getD tab.opcode 0)) c) :=
    fun _ ↦ ⟨rfl, tplaced_of (colIn_inverse ho) (le_take_len hM t (height_lt hM ho).le)⟩
  intro tm htm
  unfold constraintTableStepE at htm
  dsimp only at htm
  split_ifs at htm with h1 h2 h2
  · exact absurd (h1.symm.trans h2) (by decide)
  · refine slotStep_placed hM t tab ht _ _ gamma _ _ (fun nc hnc ↦ ?_) (fun tm htm ↦ ?_) tm htm
    · obtain ⟨-, h2, -⟩ := List.mem_zipIdx (x := nc.1) (i := nc.2) hnc
      simpa [Table.width] using h2
    · rcases Array.mem_push.mp htm with htm | rfl
      · exact hacc tm htm
      · exact hinv _
  · simp only [Array.mem_push] at htm
    rcases htm with (htm | rfl) | rfl
    · exact hacc tm htm
    · refine ⟨rfl, table_tplaced hM t ht ?_ _⟩
      have hj : tables.getD opJump default = tab := by rw [← h2]; exact hg
      rw [← hj]; exact jump_w_lt
    · exact hinv _
  · rcases Array.mem_push.mp htm with htm | rfl
    · exact hacc tm htm
    · exact hinv _

theorem lineStep_placed {X : Shape} (hM : MainShape X) (t lift gamma t' : E) :
    ∀ (L : List ((E × E) × ℕ)) (acc : ConstraintAcc), (∀ x ∈ L, x.2 < 4) → (∀ tm ∈ acc.2.1, CPlaced X tm) →
      ∀ tm ∈ (L.foldl (constraintLineStepE X.logMemory (digitsAt X t) lift gamma t') acc).2.1, CPlaced X tm
  | [], _, _, h => h
  | ((low, high), k) :: L, ⟨known, terms, power⟩, hL, h => by
    rw [List.foldl_cons]
    refine lineStep_placed hM t lift gamma t' L _ (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)) fun tm htm ↦ ?_
    simp only [constraintLineStepE, Array.mem_push] at htm
    rcases htm with htm | rfl
    · exact h tm htm
    · exact ⟨rfl, tplaced_of (colIn_memory (hL _ List.mem_cons_self)) (le_take_len hM t hM.lm)⟩

theorem tablesStep_placed {X : Shape} (hM : MainShape X) (gamma t : E) :
    ∀ (L : List (Table × TablePart E)) (acc : ConstraintAcc), (∀ tp ∈ L, tp.1 ∈ tables) →
      (∀ tm ∈ acc.2.1, CPlaced X tm) →
      ∀ tm ∈ (L.foldl (constraintTableStepE X gamma t (digitsAt X t)) acc).2.1, CPlaced X tm
  | [], _, _, h => h
  | tp :: L, acc, hL, h => by
    rw [List.foldl_cons]
    exact tablesStep_placed hM gamma t L _ (fun tp' h' ↦ hL tp' (List.mem_cons_of_mem _ h'))
      (tableStep_placed hM gamma t acc tp (hL tp List.mem_cons_self) h)

/-- **The constraint relation's terms** are placed `C1` terms. -/
theorem constraintRelationE_placed {X : Shape} (hM : MainShape X) (parts : List (TablePart E)) (pw : List E)
    (gamma t cv : E) : ∀ tm ∈ (constraintRelationE X parts pw gamma t (digitsAt X t) cv).terms, CPlaced X tm := by
  intro tm htm
  unfold constraintRelationE at htm
  dsimp only at htm
  rw [Array.mem_toList_iff] at htm
  refine lineStep_placed hM t _ gamma t _ _ (fun x hx ↦ ?_)
    (tablesStep_placed hM gamma t _ _ (fun tp htp ↦ (List.of_mem_zip htp).1) (by simp)) tm htm
  have := (List.mem_zipIdx (x := x.1) (i := x.2) hx).2.1
  simp at this
  omega

/-! ## Every relation -/

/-- A relation of constraint terms on `C1` is placed. -/
theorem rplaced_c1 {X : Shape} {r : Relation E} (h : ∀ tm ∈ r.terms, CPlaced X tm) : RPlaced X r :=
  ⟨⟨.c1, fun tm htm ↦ (h tm htm).1⟩, fun tm htm ↦ (h tm htm).2⟩

/-- **Every relation at `t` is placed**, at a shape with the main and heap facts. -/
theorem relationsWith_placed {X : Shape} (hM : MainShape X) (hH : HeapOK X) (pi : Bytes) (alphas : List E) (hα : alphas.length = 4) (beta gamma t : E)
    (vals : List E) : ∀ r ∈ relationsWith X pi alphas beta gamma t vals, RPlaced X r := by
  have hh := h_lt_digitCount X
  have hwl : (digitsAt X t).length = digitCount X := digitsAt_length X t
  intro r hr
  unfold relationsWith at hr
  dsimp only at hr
  rw [Array.mem_toList_iff] at hr
  rcases heapRelationsE_back _ _ _ _ _ _ _ r hr with hm | rfl | rfl | rfl | rfl | ⟨bi, hbi, rfl⟩
  · unfold mainRelsE at hm
    dsimp only at hm
    simp only [Array.mem_push] at hm
    rcases hm with (((((hm | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · rcases mfold_back _ _ _ _ _ _ _ r hm with hm | ⟨tab, htab, v, hv⟩
      · simp at hm
      · refine rplaced_c1 fun tm htm ↦ ?_
        obtain ⟨c, k, rfl, hc⟩ := tablePartE_cols tab htab _ _ _ _ _ r hv tm htm
        exact ⟨rfl, table_tplaced hM t htab hc k⟩
    · exact rplaced_single _ _ _ _ (colIn_memory (by decide)) (le_take_len hM t hM.lm)
    · exact rplaced_single _ _ _ _ colIn_address (le_take_len hM t hM.lm)
    · refine rplaced_c1 fun tm htm ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp htm
      exact ⟨rfl, tplaced_of (colIn_memory (by simp at hk; omega)) (le_take_len hM t hM.lm)⟩
    · exact rplaced_single _ _ _ _ colIn_bytecodeFinal (le_take_len hM t hM.lb)
    · exact rplaced_single _ _ _ _ colIn_tuple (by
        show X.logBytecode + 4 ≤ (alphas ++ (digitsAt X t).take X.logBytecode).length; rw [List.length_append, take_len hM t hM.lb, hα]; omega)
    · exact rplaced_c1 (constraintRelationE_placed hM _ _ _ _ _)
  · exact rplaced_single _ _ _ _ colIn_heap (le_take_len hM t hh.le)
  · refine ⟨⟨.c2, fun tm htm ↦ ?_⟩, fun tm htm ↦ ?_⟩
    · simp only [treeRel, List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl | rfl | rfl <;> rfl
    · simp only [treeRel, List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl | rfl | rfl
      · refine tplaced_of colIn_heap ?_
        show X.heap.h ≤ (((digitsAt X t).drop 1).take X.heap.h).length
        simp only [List.length_take, List.length_drop, hwl]
        omega
      · refine tplaced_of colIn_heap ?_
        show X.heap.h ≤ (((digitsAt X t).take X.heap.h).set 0 _).length
        simp only [List.length_set, take_len hM t hh.le, le_refl]
      · exact tplaced_of colIn_tree0 (le_take_len hM t hh.le)
      · exact tplaced_of colIn_tree1 (by show 0 ≤ _; omega)
  · exact rplaced_single _ _ _ _ colIn_heap (by
      show X.heap.h ≤ ((List.range X.heap.h).map fun l ↦ if l = 0 then (1 : E) else 0).length; simp)
  · refine ⟨⟨.c2, fun tm htm ↦ ?_⟩, fun tm htm ↦ ?_⟩ <;> simp only [cqRel, quotientTermsE_eq] at htm <;>
      obtain ⟨i, hi, h1, h2, -⟩ := mem_qTermsR _ _ _ _ _ tm htm
    · rw [h1]; rfl
    · rw [zero_add] at h1
      have he : (chunks (constraintCount X)).getD i 0 < digitCount X := hH.cq _ (Base.getD_mem' hi)
      refine tplaced_of (by rw [h1]; exact colIn_cq hi) ?_
      rw [h1, h2, take_len hM t he.le]
      exact le_refl _
  · rw [blockRelE_eq] at *
    have hb : bi.1 ∈ X.heap.blocks := List.fst_mem_of_mem_zipIdx hbi
    refine ⟨⟨.c2, fun tm htm ↦ ?_⟩, fun tm htm ↦ ?_⟩
    · rcases List.mem_cons.mp htm with rfl | htm
      · rfl
      · obtain ⟨i, -, h1, -, -⟩ := mem_qTermsR _ _ _ _ _ tm htm
        rw [h1]; rfl
    · rcases List.mem_cons.mp htm with rfl | htm
      · exact tplaced_of colIn_heap (by
        show X.heap.h ≤ (mixedOf X.heap.h (digitsAt X t) bi.1).length; simp [mixedOf])
      · obtain ⟨i, hi, h1, h2, -⟩ := mem_qTermsR _ _ _ _ _ tm htm
        rw [zero_add] at h1
        rw [← blockSizes_eq] at hi h2
        have hu : bi.1.leaves ≠ .unused := fun hu ↦ by
          obtain ⟨⟨lv, r, pos⟩, j⟩ := bi
          simp only at hu
          subst hu
          simp [blockSizes, leafChunkOf] at hi
        have he : (blockSizes bi.1).getD i 0 < digitCount X := hH.sizes _ hb _ (Base.getD_mem' hi)
        refine tplaced_of (by rw [h1]; exact colIn_leaf (leafChunk_mem hbi hu) hi) ?_
        rw [h1, h2, take_len hM t he.le]
        show (blockSizes (X.heap.blocks.getD bi.2 default)).getD i 0 ≤ _
        rw [Pi1.Ids.getD_of_mem_zipIdx default hbi]

end Pi1.Complete.Glue.Placed

end

/-- info: 'Pi1.Complete.Glue.Placed.relationsWith_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.Placed.relationsWith_placed
