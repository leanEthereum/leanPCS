-- New here: π1's stacks' layouts have their blocks aligned and inside the stack, each column's limbs of the
-- column's variables.
module

public import Pi1.Complete.Core.Batch.Weights.Entry
public import Pi1.Ids.EvalHeap

/-!
# The layouts' blocks

`StackLayout.new` places each piece (a column's limb) at an offset aligned to its variables (its pieces sorted by
variables, largest first: `Pi1.Ids.fold_aligned`) and inside the stack (`fold_inside`); when every column has one
variables' count in its list (`Functional`), each limb of a column has the column's variables (`lv`):
**`layoutGood_new`**. π1's column lists are functional, `C2`'s when its leaf blocks are distinct (they are the heap's
blocks' indices): **`layoutGood_layoutsOf`**, at every shape, so every layout `layoutOf (layoutsOf S) c` is good.
-/

@[expose] public section

namespace Pi1.Complete.Weights

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Finset Pi1.Ids

/-- **A column list gives each column one variables' count.** -/
def Functional (columns : List (Column × ℕ × Bool)) : Prop :=
  ∀ a ∈ columns, ∀ b ∈ columns, a.1 = b.1 → a.2.1 = b.2.1

theorem functional_of (columns : List (Column × ℕ × Bool)) (f : Column → ℕ) (h : ∀ e ∈ columns, e.2.1 = f e.1) :
    Functional columns := fun a ha b hb hab ↦ by rw [h a ha, h b hb, hab]

/-- **`StackLayout.new` of a functional list has good blocks.** -/
theorem layoutGood_new (columns : List (Column × ℕ × Bool)) (hF : Functional columns) :
    LayoutGood (StackLayout.new columns) := by
  have hsort : (piecesOf columns).Pairwise (fun a b ↦ b.2.2 ≤ a.2.2) := by
    have := List.pairwise_mergeSort (le := fun a b : Column × ℕ × ℕ ↦ decide (a.2.2 ≥ b.2.2))
      (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (columns.flatMap fun (column, vars, eValued) ↦
        (List.range (if eValued then 3 else 1)).map fun limb ↦ (column, limb, vars))
    exact this.imp fun h ↦ by simpa using h
  rcases hR : (piecesOf columns).foldl blkStep ([], 0) with ⟨B, total⟩
  have hproj := fold_proj (piecesOf columns) ([], 0)
  rw [hR] at hproj
  simp only [List.map_nil, List.nil_append] at hproj
  have hnew : (StackLayout.new columns).blocks = B ∧
      (StackLayout.new columns).vars = max (Spec.Pi1.log2Ceil (max total 2)) minVariables := by
    rw [stackLayout_new_eq, hR]
    exact ⟨rfl, rfl⟩
  -- a block's column and variables are an entry's
  have hentry : ∀ b ∈ B, ∃ e ∈ columns, e.1 = b.1 ∧ e.2.1 = b.2.2.1 := by
    intro b hb
    have h1 : (b.1, b.2.1, b.2.2.1) ∈ piecesOf columns := by
      rw [← hproj]; exact List.mem_map_of_mem hb
    have h2 := (List.mergeSort_perm _ _).mem_iff.mp h1
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp h2
    obtain ⟨k, -, hk⟩ := List.mem_map.mp hx
    exact ⟨e, he, congrArg Prod.fst hk, congrArg (fun x ↦ x.2.2) hk⟩
  have hlimb : ∀ col, ∀ x ∈ (StackLayout.new columns).limbs col,
      ∃ b ∈ B, b.1 = col ∧ x = (b.2.1, b.2.2.1, b.2.2.2) := by
    intro col x hx
    unfold StackLayout.limbs at hx
    rw [hnew.1] at hx
    obtain ⟨b, hbf, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hbB, hbc⟩ := List.mem_filter.mp hbf
    exact ⟨b, hbB, by simpa using hbc, rfl⟩
  intro col x hx
  obtain ⟨b, hbB, hbc, rfl⟩ := hlimb col x hx
  refine ⟨?_, ?_, ?_⟩
  · -- the column's variables: its first limb's, an entry's of the same column
    unfold lv
    cases hl : (StackLayout.new columns).limbs col with
    | nil => rw [hl] at hx; simp at hx
    | cons y rest =>
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      obtain ⟨b', hb'B, hb'c, rfl⟩ := hlimb col y (by rw [hl]; exact List.mem_cons_self)
      obtain ⟨e, he, he1, he2⟩ := hentry b hbB
      obtain ⟨e', he', he1', he2'⟩ := hentry b' hb'B
      dsimp only
      rw [← he2, ← he2']
      exact hF e he e' he' (by rw [he1, he1', hbc, hb'c])
  · have h := fold_aligned (piecesOf columns) ([], 0) hsort (by simp) _ (by rw [hR]; exact hbB)
    rcases h with h | h
    · simp at h
    · exact h
  · rw [hnew.2]
    have h := fold_inside (piecesOf columns) ([], 0) (by simp) _ (by rw [hR]; exact hbB)
    rw [hR] at h
    have h2 := le_two_pow_log2Ceil (max total 2) (le_max_right _ _)
    have h3 : 2 ^ Spec.Pi1.log2Ceil (max total 2) ≤ 2 ^ max (Spec.Pi1.log2Ceil (max total 2)) minVariables :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : total ≤ max total 2 := le_max_left _ _
    exact h.trans (h4.trans (h2.trans h3))

theorem layoutGood_default : LayoutGood default := fun col x hx ↦ by
  simp [StackLayout.limbs, show (default : StackLayout).blocks = [] from rfl] at hx

/-! ## π1's column lists -/

/-- `C1`'s columns' variables. -/
def c1VarsOf (S : Shape) : Column → ℕ
  | .qflock => S.heights.getD Spec.KeccakVm.opSha3 0 + qflockRowBits
  | .table t _ => S.heights.getD t 0
  | .inverse t => S.heights.getD t 0
  | .memory _ => S.logMemory
  | .bytecodeFinal => S.logBytecode
  | _ => 0

/-- Each column of `c1Columns` has one number of variables. -/
theorem functional_c1 (S : Shape) : Functional (c1Columns S) := by
  refine functional_of _ (c1VarsOf S) fun e he ↦ ?_
  unfold c1Columns at he
  dsimp only at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rw [List.mem_singleton] at he; subst he; rfl
      · obtain ⟨t, -, he⟩ := List.mem_flatMap.mp he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨c, -, rfl⟩ := List.mem_map.mp he; rfl
        · rw [List.mem_singleton] at he; subst he; rfl
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp he; rfl
  · rw [List.mem_singleton] at he; subst he; rfl

theorem functional_setup (S : Shape) : Functional (setupColumns S) := by
  refine functional_of _ (fun c ↦ match c with | .bytecodeTuple => S.logBytecode + 4 | _ => S.logMemory)
    fun e he ↦ ?_
  simp only [setupColumns, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> rfl

/-- `C2`'s columns' variables. -/
def c2VarsOf (h : ℕ) (cc : List ℕ) (lc : List (ℕ × List ℕ)) : Column → ℕ
  | .heap => h
  | .treeQuotient 0 => h
  | .constraintQuotient c => cc.getD c 0
  | .leafQuotient block chunk => ((lc.lookup block).getD []).getD chunk 0
  | _ => 0

theorem lookup_of_mem_nodup {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {v : β}, (l.map Prod.fst).Nodup →
    (k, v) ∈ l → l.lookup k = some v
  | [], _, _, _, h => by simp at h
  | (a, b) :: l, k, v, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [List.lookup]
    · have hka : k ≠ a := fun hk ↦ hn.1 (List.mem_map.mpr ⟨(k, v), h, hk⟩)
      simp only [List.lookup, show (k == a) = false by simpa using hka]
      exact lookup_of_mem_nodup hn.2 h

theorem functional_c2 (h : ℕ) (cc : List ℕ) (lc : List (ℕ × List ℕ)) (hn : (lc.map Prod.fst).Nodup) :
    Functional (c2Columns h cc lc) := by
  refine functional_of _ (c2VarsOf h cc lc) fun e he ↦ ?_
  unfold c2Columns at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> rfl
    · obtain ⟨⟨x, c⟩, hx, rfl⟩ := List.mem_map.mp he
      exact (Pi1.Ids.getD_of_mem_zipIdx 0 hx).symm
  · obtain ⟨⟨block, sizes⟩, hb, he⟩ := List.mem_flatMap.mp he
    obtain ⟨⟨y, chunk⟩, hy, rfl⟩ := List.mem_map.mp he
    show y = ((lc.lookup block).getD []).getD chunk 0
    rw [lookup_of_mem_nodup hn hb, Option.getD_some, Pi1.Ids.getD_of_mem_zipIdx 0 hy]

/-! ## The leaf blocks are distinct -/

theorem filterMap_sublist_map {α β : Type} (f : α → Option (ℕ × β)) (g : α → ℕ)
    (hf : ∀ a p, f a = some p → p.1 = g a) : ∀ l : List α, ((l.filterMap f).map Prod.fst).Sublist (l.map g)
  | [] => by simp
  | a :: l => by
    rw [List.filterMap_cons, List.map_cons]
    cases h : f a with
    | none => exact (filterMap_sublist_map f g hf l).cons _
    | some p =>
      rw [List.map_cons, hf a p h]
      exact (filterMap_sublist_map f g hf l).cons_cons _

/-- The leaf chunks' block indices are distinct. -/
theorem leafChunks_nodup (S : Shape) : ((leafChunksOf S).map Prod.fst).Nodup := by
  rw [leafChunksOf_code, Pi1.Sound.Code.leafChunksOf_eq]
  refine List.Nodup.sublist (filterMap_sublist_map _ Prod.snd (fun bi p h ↦ ?_) _) ?_
  · unfold Pi1.Sound.Code.leafChunkOf at h
    split at h <;> simp only [List.getD_eq_getElem?_getD, Option.some.injEq, reduceCtorEq] at h <;> rw [← h]
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range' 1

/-- **π1's layouts at a shape have good blocks.** -/
theorem layoutGood_layoutsOf (S : Shape) : ∀ x ∈ layoutsOf S, LayoutGood x.2 := by
  intro x hx
  simp only [layoutsOf, stackLayouts, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact layoutGood_new _ (functional_c1 S)
  · exact layoutGood_new _ (functional_c2 _ _ _ (leafChunks_nodup S))
  · exact layoutGood_new _ (functional_setup S)

/-- If all layouts are good, so is `layoutOf layouts c`. -/
theorem layoutGood_layoutOf (layouts : List (Commitment × StackLayout)) (h : ∀ x ∈ layouts, LayoutGood x.2)
    (c : Commitment) : LayoutGood (Pi1.Complete.layoutOf layouts c) := by
  unfold Pi1.Complete.layoutOf
  cases hf : layouts.find? (·.1 == c) with
  | none => exact layoutGood_default
  | some x => exact h x (List.mem_of_find?_eq_some hf)

end Pi1.Complete.Weights

end

/-- info: 'Pi1.Complete.Weights.layoutGood_layoutsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.layoutGood_layoutsOf
