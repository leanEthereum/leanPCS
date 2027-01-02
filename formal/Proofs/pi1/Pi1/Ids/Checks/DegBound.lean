-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Polys.Identities
public import Pi1.Ids.Bus.Rel
public import Pi1.Ids.Checks.Degrees
public import Pi1.Ids.LeafChunks

@[expose] public section

/-!
# The identities' degrees (`Bridges4.degBound`)

Every polynomial of `polys` is bounded from its construction (`natDegree_add_le` as a maximum,
`natDegree_mul_le`, `natDegree_list_prod_le`), each column at its own variables (`limbs_vars_le_of`: a layout's blocks
have their columns' variables; a column at the digits below `2^v`): the tables' columns of `C1` at `mt S`, `C1`'s
others but `q_flock` at `m1 S`, the setup's addresses at `ma S` and its bytecode tuples at `m3 S` (the tuple's four
slots constant), the heap and the tree quotient's first chunk at `m2 S`, its second at `0`, each quotient chunk at
its size (`leafQ_vars`, `consQ_vars`), a block's mixed point below `2^r`, `w_m / w_r` below `2^m`. **`degBound`**:
the identities' degrees sum to at most `degTotal S` (the tree's, the root's, the constraint quotient's with `Z_bad`,
each heap block's).
-/

namespace Pi1.Ids

open LeanVM.Parameters Pi1.Rounds Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial Finset

/-! ## Degrees of sums and products -/

theorem ndeg_add {p q : Polynomial E} {a b : ℕ} (ha : p.natDegree ≤ a) (hb : q.natDegree ≤ b) :
    (p + q).natDegree ≤ a + b :=
  (natDegree_add_le _ _).trans (max_le (ha.trans (Nat.le_add_right _ _)) (hb.trans (Nat.le_add_left _ _)))

theorem ndeg_mul {p q : Polynomial E} {a b : ℕ} (ha : p.natDegree ≤ a) (hb : q.natDegree ≤ b) :
    (p * q).natDegree ≤ a + b :=
  natDegree_mul_le.trans (Nat.add_le_add ha hb)

/-- A sum's degree: at most the larger of its terms'. -/
theorem ndeg_max {p q : Polynomial E} {a b : ℕ} (ha : p.natDegree ≤ a) (hb : q.natDegree ≤ b) :
    (p + q).natDegree ≤ max a b :=
  (natDegree_add_le _ _).trans (max_le_max ha hb)

theorem ndeg_C (c : E) : (C c).natDegree ≤ 0 := by rw [natDegree_C]

theorem ndeg_Cmul (c : E) {p : Polynomial E} {a : ℕ} (ha : p.natDegree ≤ a) : (C c * p).natDegree ≤ a :=
  (natDegree_C_mul_le _ _).trans ha

theorem ndeg_sq {p : Polynomial E} {a : ℕ} (ha : p.natDegree ≤ a) : (p ^ 2).natDegree ≤ 2 * a :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left _ ha)

/-- A product of a list of polynomials each of degree at most `B`. -/
theorem ndeg_prod_le (B : ℕ) (l : List (Polynomial E)) (h : ∀ p ∈ l, p.natDegree ≤ B) :
    l.prod.natDegree ≤ l.length * B := by
  refine (natDegree_list_prod_le l).trans ?_
  have := List.sum_le_length_nsmul (l.map natDegree) B (fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact h p hp)
  simpa using this

theorem ndeg_foldl_mul (f : ℕ → Polynomial E) (B : ℕ → ℕ) (hf : ∀ b, (f b).natDegree ≤ B b) :
    ∀ (L : List ℕ) (p : Polynomial E) (a : ℕ), p.natDegree ≤ a →
      (L.foldl (fun q b ↦ q * f b) p).natDegree ≤ a + (L.map B).sum
  | [], p, a, h => by simpa using h
  | b :: L, p, a, h => by
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact ndeg_foldl_mul f B hf L _ _ (ndeg_mul h (hf b))

theorem sum_pow_le (v : ℕ) : ∑ l ∈ range v, 2 ^ l ≤ 2 ^ v := (sum_two_pow_lt v).le

theorem list_range_pow_lt (r : ℕ) : ((List.range r).map fun b ↦ 2 ^ b).sum < 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, pow_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega

/-! ## A layout's blocks have their columns' variables -/

/-- The largest variables of the columns `P` keeps. -/
def varsMax (cols : List (Column × ℕ × Bool)) (P : Column → Bool) : ℕ :=
  ((cols.filter fun x ↦ P x.1).map (·.2.1)).foldr max 0

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons x l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **A column's blocks in a layout have its entries' variables**: at most `v` when each of its entries has. -/
theorem limbs_vars_le_of (cols : List (Column × ℕ × Bool)) (column : Column) (v : ℕ)
    (h : ∀ x ∈ cols, x.1 = column → x.2.1 ≤ v) :
    ∀ b ∈ (StackLayout.new cols).limbs column, b.2.1 ≤ v := by
  have hstep : ∀ (acc : List (Column × ℕ × ℕ × ℕ) × ℕ) (p : Column × ℕ × ℕ),
      (fun (acc : List (Column × ℕ × ℕ × ℕ) × ℕ) (p : Column × ℕ × ℕ) ↦
        (acc.1 ++ [(p.1, p.2.1, p.2.2, acc.2)], acc.2 + 2 ^ p.2.2)) acc p =
        (acc.1 ++ [(p.1, p.2.1, p.2.2, acc.2)], acc.2 + 2 ^ p.2.2) := fun _ _ ↦ rfl
  intro e he
  unfold StackLayout.limbs StackLayout.new at he
  simp only [List.mem_map, List.mem_filter, beq_iff_eq] at he
  obtain ⟨b, ⟨hb, hb1⟩, rfl⟩ := he
  rcases mem_fold_blocks _ hstep _ [] 0 b hb with h' | h'
  · exact absurd h' List.not_mem_nil
  · have h'' := List.mem_mergeSort.mp h'
    obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp h''
    obtain ⟨limb, -, he⟩ := List.mem_map.mp hpx
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, -, e3⟩ := he
    rw [← e3]
    exact h x hx (by rw [e1, hb1])

/-- **A column's blocks in a layout have at most `varsMax` variables.** -/
theorem limbs_vars_le (cols : List (Column × ℕ × Bool)) (P : Column → Bool) (column : Column)
    (hP : P column = true) : ∀ b ∈ (StackLayout.new cols).limbs column, b.2.1 ≤ varsMax cols P :=
  limbs_vars_le_of cols column _ fun x hx hx1 ↦
    le_foldr_max (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by rw [hx1]; exact hP⟩, rfl⟩)

/-- **A column's claim at a point** has degree at most the sum of the point's first `v` coordinates' degrees, `v`
bounding its blocks' variables. -/
theorem colPoly_le (L : StackLayout) (Cs : Stk) (column : Column) (pt : ℕ → Polynomial E) (v : ℕ)
    (hv : ∀ b ∈ L.limbs column, b.2.1 ≤ v) :
    (colPoly L Cs column pt).natDegree ≤ ∑ l ∈ range v, (pt l).natDegree := by
  unfold colPoly
  refine natDegree_list_sum_le _ _ fun p hp ↦ ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mlP_le _ _ _).trans ?_)
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (hv b hb))

/-- A column at the digits: below `2^v`. -/
theorem colPoly_digits (L : StackLayout) (Cs : Stk) (column : Column) (v : ℕ)
    (hv : ∀ b ∈ L.limbs column, b.2.1 ≤ v) : (colPoly L Cs column digitP).natDegree ≤ 2 ^ v :=
  (colPoly_le L Cs column digitP v hv).trans ((Finset.sum_le_sum fun l _ ↦ natDegree_digitP l).trans (sum_pow_le v))

/-! ## The stacks' variables -/

/-- `C1`'s columns' largest variables, but `q_flock`'s. -/
def m1 (S : Shape) : ℕ := varsMax (c1Columns S) fun c ↦ c != .qflock

/-- `C2`'s columns' largest variables. -/
def m2 (S : Shape) : ℕ := varsMax (c2Columns S.heap.h (chunks (constraintCount S)) (leafChunksOf S)) fun _ ↦ true

/-- The setup's columns' largest variables. -/
def m3 (S : Shape) : ℕ := varsMax (setupColumns S) fun _ ↦ true

theorem layoutOf_c2 (S : Shape) :
    layoutOf S .c2 = StackLayout.new (c2Columns S.heap.h (chunks (constraintCount S)) (leafChunksOf S)) := rfl

theorem layoutOf_setup_new (S : Shape) : layoutOf S .setup = StackLayout.new (setupColumns S) := rfl

/-- A table's column or counter inverse. -/
def tableCol : Column → Bool
  | .table _ _ => true
  | .inverse _ => true
  | _ => false

/-- `C1`'s tables' columns' largest variables. -/
def mt (S : Shape) : ℕ := varsMax (c1Columns S) tableCol

/-- The setup's addresses' variables. -/
def ma (S : Shape) : ℕ := varsMax (setupColumns S) fun c ↦ c == .address

/-! ## `C2`'s quotient chunks -/

theorem leafChunkOf_fst {bi : Block × ℕ} {bs : ℕ × List ℕ} (h : Pi1.Sound.Code.leafChunkOf bi = some bs) :
    bs.1 = bi.2 := by
  unfold Pi1.Sound.Code.leafChunkOf at h
  split at h <;> cases h <;> rfl

/-- **`C2`'s columns**: the heap, the tree quotient's two chunks, the constraint quotient's chunks, each leaf
quotient's chunks, each at its size. -/
theorem mem_c2Columns {h : ℕ} {cc : List ℕ} {lc : List (ℕ × List ℕ)} {x : Column × ℕ × Bool}
    (hx : x ∈ c2Columns h cc lc) :
    x = (.heap, h, true) ∨ x = (.treeQuotient 0, h, true) ∨ x = (.treeQuotient 1, 0, true) ∨
      (∃ ec ∈ cc.zipIdx, x = (.constraintQuotient ec.2, ec.1, true)) ∨
      ∃ bs ∈ lc, ∃ ec ∈ bs.2.zipIdx, x = (.leafQuotient bs.1 ec.2, ec.1, true) := by
  unfold c2Columns at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨⟨e, c⟩, hec, rfl⟩ := List.mem_map.mp hx
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(e, c), hec, rfl⟩)))
  · obtain ⟨⟨blk, sizes⟩, hbs, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨e, c⟩, hec, rfl⟩ := List.mem_map.mp hx
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(blk, sizes), hbs, (e, c), hec, rfl⟩)))

theorem chunk_getD_of_mem {l : List ℕ} {ec : ℕ × ℕ} (h : ec ∈ l.zipIdx) : l.getD ec.2 0 = ec.1 := by
  rw [List.getD_eq_getElem?_getD, List.mem_zipIdx_iff_getElem?.mp h]
  rfl

/-- **A leaf quotient's chunk has its size's variables**: block `index` of the heap, its chunks `sizes`. -/
theorem leafQ_vars {S : Shape} {index : ℕ} {b : Block} (hb : S.heap.blocks[index]? = some b) {sizes : List ℕ}
    (hs : Pi1.Sound.Code.leafChunkOf (b, index) = some (index, sizes)) (c : ℕ) :
    ∀ e ∈ (layoutOf S .c2).limbs (.leafQuotient index c), e.2.1 ≤ sizes.getD c 0 := by
  rw [layoutOf_c2]
  refine limbs_vars_le_of _ _ _ fun x hx hx1 ↦ ?_
  rw [leafChunksOf_code, Pi1.Sound.Code.leafChunksOf_eq] at hx
  rcases mem_c2Columns hx with rfl | rfl | rfl | ⟨ec, -, rfl⟩ | ⟨bs, hbs, ec, hec, rfl⟩
  · cases hx1
  · cases hx1
  · cases hx1
  · cases hx1
  · simp only [Column.leafQuotient.injEq] at hx1
    obtain ⟨h1, h2⟩ := hx1
    obtain ⟨bi, hbi, hbs'⟩ := List.mem_filterMap.mp hbs
    have hidx := leafChunkOf_fst hbs'
    have hget := List.mem_zipIdx_iff_getElem?.mp hbi
    rw [← hidx, h1, hb] at hget
    have hbi' : bi = (b, index) := by
      obtain ⟨b', i'⟩ := bi
      simp only at hidx hget
      rw [← Option.some.inj hget, ← hidx, h1]
    rw [hbi', hs] at hbs'
    cases hbs'
    rw [← h2]
    exact (chunk_getD_of_mem hec).ge

/-- **A constraint quotient's chunk has its size's variables.** -/
theorem consQ_vars (S : Shape) (c : ℕ) :
    ∀ e ∈ (layoutOf S .c2).limbs (.constraintQuotient c), e.2.1 ≤ (chunks (constraintCount S)).getD c 0 := by
  rw [layoutOf_c2]
  refine limbs_vars_le_of _ _ _ fun x hx hx1 ↦ ?_
  rcases mem_c2Columns hx with rfl | rfl | rfl | ⟨ec, hec, rfl⟩ | ⟨bs, -, ec, -, rfl⟩
  · cases hx1
  · cases hx1
  · cases hx1
  · simp only [Column.constraintQuotient.injEq] at hx1
    rw [← hx1]
    exact (chunk_getD_of_mem hec).ge
  · cases hx1

/-- **The tree quotient's second chunk has no variables.** -/
theorem treeQ1_vars (S : Shape) : ∀ e ∈ (layoutOf S .c2).limbs (.treeQuotient 1), e.2.1 ≤ 0 := by
  rw [layoutOf_c2]
  refine limbs_vars_le_of _ _ _ fun x hx hx1 ↦ ?_
  rcases mem_c2Columns hx with rfl | rfl | rfl | ⟨ec, -, rfl⟩ | ⟨bs, -, ec, -, rfl⟩
  · cases hx1
  · cases hx1
  · exact le_rfl
  · cases hx1
  · cases hx1

section Cols

variable (S : Shape) (c1 c2 setup : Stk)

theorem c1P_le (column : Column) (h : column ≠ .qflock) : (c1P S c1 column).natDegree ≤ 2 ^ m1 S :=
  colPoly_digits _ _ _ _ (limbs_vars_le _ _ column (by simpa using h))

theorem c1P_table (column : Column) (h : tableCol column = true) : (c1P S c1 column).natDegree ≤ 2 ^ mt S :=
  colPoly_digits _ _ _ _ (limbs_vars_le _ _ column h)

theorem c2P_le (column : Column) (pt : ℕ → Polynomial E) :
    (c2P S c2 column pt).natDegree ≤ ∑ l ∈ range (m2 S), (pt l).natDegree := by
  unfold c2P
  rw [layoutOf_c2]
  exact colPoly_le _ _ _ _ _ (limbs_vars_le _ _ column rfl)

theorem c2P_digits (column : Column) : (c2P S c2 column digitP).natDegree ≤ 2 ^ m2 S :=
  (c2P_le S c2 column digitP).trans ((Finset.sum_le_sum fun l _ ↦ natDegree_digitP l).trans (sum_pow_le _))

theorem suP_le (column : Column) (pt : ℕ → Polynomial E) :
    (suP S setup column pt).natDegree ≤ ∑ l ∈ range (m3 S), (pt l).natDegree := by
  unfold suP
  rw [layoutOf_setup_new]
  exact colPoly_le _ _ _ _ _ (limbs_vars_le _ _ column rfl)

/-- The setup's addresses at the digits: below `2^(ma S)`. -/
theorem suP_address : (suP S setup .address digitP).natDegree ≤ 2 ^ ma S := by
  unfold suP
  rw [layoutOf_setup_new]
  exact colPoly_digits _ _ _ _ (limbs_vars_le _ _ _ (by decide))

/-- A point whose coordinates have degree at most `2^l`, a column at it: below `2^v`. -/
theorem sum_le_pow (pt : ℕ → Polynomial E) (v : ℕ) (h : ∀ l, (pt l).natDegree ≤ 2 ^ l) :
    ∑ l ∈ range v, (pt l).natDegree ≤ 2 ^ v :=
  (Finset.sum_le_sum fun l _ ↦ h l).trans (sum_pow_le v)

/-- **`q_flock`'s slot at `y(X)`**: at most `(κ + 11) 2^κ`. -/
theorem slotP_le (slot : ℕ) :
    (slotP S c1 slot).natDegree ≤ (S.heights.getD opSha3 0 + qflockRowBits) * 2 ^ S.heights.getD opSha3 0 := by
  unfold slotP
  have hv := (limbs_new_of (c1Columns_qflock S).1 (c1Columns_qflock S).2).1
  refine (colPoly_le _ _ _ _ (S.heights.getD opSha3 0 + qflockRowBits) fun b hb ↦ (hv b hb).2.le).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ 2 ^ S.heights.getD opSha3 0) fun l _ ↦ ?_).trans (by simp)
  by_cases hl : l < slotBitsOf S
  · simp only [hl, ↓reduceIte, natDegree_C]
    exact Nat.zero_le _
  · simp only [hl, ↓reduceIte]
    have := natDegree_yP_le (coordinateFunctionals (S.heights.getD opSha3 0)) (l - slotBitsOf S)
    rwa [size_coordinateFunctionals] at this

end Cols

/-! ## The tables' products -/

theorem formP_le (f : Form) (cols : ℕ → Polynomial E) (B : ℕ) (h : ∀ i, (cols i).natDegree ≤ B) :
    (formP f cols).natDegree ≤ 2 * B := by
  unfold formP
  refine natDegree_list_sum_le _ _ fun p hp ↦ ?_
  obtain ⟨mc, -, rfl⟩ := List.mem_map.mp hp
  rcases mc with ⟨_ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩, c⟩
  · exact (ndeg_C _).trans (Nat.zero_le _)
  · exact (ndeg_Cmul _ (h i)).trans (by omega)
  · exact (natDegree_mul_le.trans (Nat.add_le_add (ndeg_Cmul _ (h i)) (h j))).trans (by omega)
  · simp

theorem tupleP_le (tuple : List Form) (weights : List E) (cols : ℕ → Polynomial E) (B : ℕ)
    (h : ∀ i, (cols i).natDegree ≤ B) : (tupleP tuple weights cols).natDegree ≤ 2 * B := by
  unfold tupleP
  refine natDegree_list_sum_le _ _ fun p hp ↦ ?_
  obtain ⟨fw, -, rfl⟩ := List.mem_map.mp hp
  exact ndeg_Cmul _ (formP_le _ _ _ h)

/-- A table's flushes' number. -/
def nFlushes (tab : Table) : ℕ := (tab.flushes.pull.zip tab.flushes.push).length

theorem pullP_le (tab : Table) (weights : List E) (beta : E) (cols : ℕ → Polynomial E) (B : ℕ)
    (h : ∀ i, (cols i).natDegree ≤ B) : (pullP tab weights beta cols).natDegree ≤ nFlushes tab * (2 * B) := by
  unfold pullP
  refine (ndeg_prod_le (2 * B) _ fun p hp ↦ ?_).trans (by simp [nFlushes])
  obtain ⟨fl, -, rfl⟩ := List.mem_map.mp hp
  exact (ndeg_add (ndeg_C beta) (tupleP_le _ weights cols B h)).trans (by omega)

theorem pushP_le (tab : Table) (weights : List E) (beta : E) (cols : ℕ → Polynomial E) (B : ℕ)
    (h : ∀ i, (cols i).natDegree ≤ B) : (pushP tab weights beta cols).natDegree ≤ nFlushes tab * (2 * B) := by
  unfold pushP
  refine (ndeg_prod_le (2 * B) _ fun p hp ↦ ?_).trans (by simp [nFlushes])
  obtain ⟨fl, -, rfl⟩ := List.mem_map.mp hp
  exact (ndeg_add (ndeg_C beta) (tupleP_le _ weights cols B h)).trans (by omega)

/-- **`Z_act`**: below `2^(r + 1)`. -/
theorem zActP_le (bits : List E) (r : ℕ) : (zActP bits r).natDegree ≤ 2 ^ r + 2 ^ r := by
  unfold zActP
  have hf : ∀ b, (1 + C (bits.getD b 0) * (digitP b + C (cosetOffset r b + 1))).natDegree ≤ 2 ^ b := fun b ↦
    (ndeg_add (natDegree_one.le) (ndeg_Cmul _ (ndeg_add (natDegree_digitP b) (ndeg_C _)))).trans (by omega)
  have h0 : (1 + C (bits.getD r 0) * (digitP r + 1)).natDegree ≤ 2 ^ r :=
    (ndeg_add (natDegree_one.le) (ndeg_Cmul _ (ndeg_add (natDegree_digitP r) natDegree_one.le))).trans (by omega)
  exact (ndeg_foldl_mul _ (fun b ↦ 2 ^ b) hf (List.range r) _ _ h0).trans
    (Nat.add_le_add_left (list_range_pow_lt r).le _)

theorem sum_range'_pow (r : ℕ) : ∀ k, ((List.range' r k).map (2 ^ ·)).sum + 2 ^ r = 2 ^ (r + k)
  | 0 => by simp
  | k + 1 => by
    rw [List.range'_succ, List.map_cons, List.sum_cons, show r + (k + 1) = r + 1 + k by omega,
      ← sum_range'_pow (r + 1) k, pow_succ]
    omega

/-- `w_m / w_r`: below `2^m`. -/
theorem liftP_le (r m : ℕ) : (liftP r m).natDegree ≤ 2 ^ m := by
  unfold liftP
  refine (natDegree_list_prod_le _).trans ?_
  rw [List.map_map]
  have hle : ((List.range' r (m - r)).map ((natDegree) ∘ fun j ↦ digitP j + 1)).sum ≤
      ((List.range' r (m - r)).map (2 ^ ·)).sum :=
    List.sum_le_sum fun j _ ↦ (ndeg_add (natDegree_digitP j) natDegree_one.le).trans (by simp)
  refine hle.trans ?_
  rcases le_or_gt r m with h | h
  · have h2 := sum_range'_pow r (m - r)
    rw [Nat.add_sub_cancel' h] at h2
    rw [← h2]
    exact Nat.le_add_right _ _
  · rw [Nat.sub_eq_zero_of_le h.le]
    simp

/-- A block's mixed point's coordinate: below `2^l` where it varies, a constant above. -/
theorem mixP_le (b : Block) (l : ℕ) : (mixP b l).natDegree ≤ if l < b.r then 2 ^ l else 0 := by
  unfold mixP
  split_ifs
  · exact (ndeg_add (natDegree_digitP l) (ndeg_C _)).trans (by omega)
  · rw [natDegree_C]

/-- **The heap at a block's mixed point**: below `2^r`. -/
theorem heapP_mix_le (S : Shape) (c2 : Stk) (b : Block) : (c2P S c2 .heap (mixP b)).natDegree ≤ 2 ^ b.r := by
  refine (c2P_le S c2 _ _).trans ?_
  calc ∑ l ∈ range (m2 S), (mixP b l).natDegree ≤ ∑ l ∈ range (m2 S), (if l < b.r then 2 ^ l else 0) :=
        Finset.sum_le_sum fun l _ ↦ mixP_le b l
    _ ≤ ∑ l ∈ range b.r, (if l < b.r then 2 ^ l else 0) :=
        Finset.sum_le_sum_of_ne_zero fun l _ hl ↦ Finset.mem_range.mpr (by by_contra h; simp [h] at hl)
    _ = ∑ l ∈ range b.r, 2 ^ l := Finset.sum_congr rfl fun l hl ↦ by simp [Finset.mem_range.mp hl]
    _ ≤ 2 ^ b.r := sum_pow_le _

/-- **The bytecode tuples' point**: four constant slots, then the digits, below `2^(v − 4)`. -/
theorem tuple_sum_le (v : ℕ) (g : ℕ → ℕ) (hg : ∀ l, g l ≤ if l < 4 then 0 else 2 ^ (l - 4)) :
    ∑ l ∈ range v, g l ≤ 2 ^ (v - 4) := by
  have h4 : ∑ l ∈ range 4, g l = 0 := Finset.sum_eq_zero fun l hl ↦ by
    have := hg l
    simp only [Finset.mem_range.mp hl, ↓reduceIte] at this
    omega
  calc ∑ l ∈ range v, g l ≤ ∑ l ∈ range (4 + (v - 4)), g l :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = ∑ l ∈ range 4, g l + ∑ l ∈ range (v - 4), g (4 + l) := Finset.sum_range_add _ _ _
    _ ≤ 0 + ∑ l ∈ range (v - 4), 2 ^ l := by
        rw [h4]
        refine Nat.add_le_add_left (Finset.sum_le_sum fun l _ ↦ (hg (4 + l)).trans ?_) _
        simp [show ¬ 4 + l < 4 by omega]
    _ ≤ 2 ^ (v - 4) := by rw [zero_add]; exact sum_pow_le _

/-- **A quotient from its chunks**, each chunk at its size's variables: at most `Σ_c 2^(e_c)`. -/
theorem quotP_le (S : Shape) (c2 : Stk) (column : ℕ → Column) (sizes : List ℕ)
    (hv : ∀ c, ∀ b ∈ (layoutOf S .c2).limbs (column c), b.2.1 ≤ sizes.getD c 0) :
    (quotP S c2 column sizes).natDegree ≤ (sizes.map (2 ^ ·)).sum := by
  unfold quotP
  refine natDegree_list_sum_le _ _ fun p hp ↦ ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  have hcol : (c2P S c2 (column c) digitP).natDegree ≤ 2 ^ sizes.getD c 0 := colPoly_digits _ _ _ _ (hv c)
  have key : ∀ k ≤ sizes.length,
      ((List.range k).map fun c' ↦ (digitP (sizes.getD c' 0)).natDegree).sum ≤
        ((sizes.take k).map (2 ^ ·)).sum := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.sum_append, List.take_add_one, List.map_append,
        List.sum_append]
      refine Nat.add_le_add (ih (by omega)) ?_
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Option.toList_some]
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact natDegree_digitP _
  have hprod : (((List.range c).map fun c' ↦ digitP (sizes.getD c' 0)).prod).natDegree ≤
      ((sizes.take c).map (2 ^ ·)).sum := by
    refine (natDegree_list_prod_le _).trans ?_
    rw [List.map_map]
    exact le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun c' _ ↦ rfl))
      (key c (List.mem_range.mp hc).le)
  refine (ndeg_mul hcol hprod).trans ?_
  · have hc' := List.mem_range.mp hc
    have e1 : ((sizes.take (c + 1)).map (2 ^ ·)).sum = ((sizes.take c).map (2 ^ ·)).sum + 2 ^ sizes.getD c 0 := by
      rw [List.take_add_one, List.getElem?_eq_getElem hc', List.getD_eq_getElem _ _ hc', List.map_append,
        List.sum_append]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have e2 : ((sizes.take (c + 1)).map (2 ^ ·)).sum ≤ (sizes.map (2 ^ ·)).sum := by
      have : ((sizes.take (c + 1)).map (2 ^ ·)).sum ≤
          ((sizes.take (c + 1)).map (2 ^ ·)).sum + ((sizes.drop (c + 1)).map (2 ^ ·)).sum := Nat.le_add_right _ _
      rwa [← List.sum_append, ← List.map_append, List.take_append_drop] at this
    omega

/-! ## The constraints -/

/-- The tables' most counters. -/
def maxCounts : ℕ := (tables.map fun tab ↦ tab.countColumns.length).foldr max 0

/-- `q_flock`'s slot's bound. -/
def slotB (S : Shape) : ℕ := (S.heights.getD opSha3 0 + qflockRowBits) * 2 ^ S.heights.getD opSha3 0

/-- **A table's constraints' `W_i` bound**, its columns at `mt S`. -/
def consT (S : Shape) : ℕ := 3 * 2 ^ mt S + maxCounts * 2 ^ mt S + slotB S + 1

/-- **The constraints' `W_i` bound**: a table's, or a public line's (a memory limb, at `m1 S`). -/
def consB (S : Shape) : ℕ := max (consT S) (2 ^ m1 S + 1)

theorem fst_mem_zipIdx {α : Type} {l : List α} {x : α × ℕ} (h : x ∈ l.zipIdx) : x.1 ∈ l := by
  have := List.mem_map_of_mem (f := Prod.fst) h
  rwa [List.zipIdx_map_fst] at this

section Cons

variable (S : Shape) (c1 c2 setup : Stk)

theorem tableConstraintsP_le (tab : Table) (htab : tab ∈ tables) :
    ∀ mw ∈ tableConstraintsP S c1 tab, mw.1.natDegree ≤ 2 ^ S.constraintVars ∧ mw.2.natDegree ≤ consB S := by
  have hcnt : tab.countColumns.length ≤ maxCounts := le_foldr_max (List.mem_map.mpr ⟨tab, htab, rfl⟩)
  have hc (c : Column) (hc : tableCol c = true) := c1P_table S c1 c hc
  have hcm : tab.countColumns.length * 2 ^ mt S ≤ maxCounts * 2 ^ mt S := Nat.mul_le_mul_right _ hcnt
  have hT : consT S ≤ consB S := le_max_left _ _
  intro mw hmw
  unfold tableConstraintsP at hmw
  simp only [List.mem_append] at hmw
  have hl := liftP_le (S.heights.getD tab.opcode 0) S.constraintVars
  unfold consT at hT
  rcases hmw with (h | h) | h
  · split_ifs at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨hl, (ndeg_add (hc _ rfl) (ndeg_mul (hc _ rfl) (hc _ rfl))).trans (by omega)⟩
      · exact ⟨hl, (ndeg_mul (hc _ rfl) (ndeg_add (hc _ rfl) natDegree_one.le)).trans (by omega)⟩
    · exact absurd h List.not_mem_nil
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    refine ⟨hl, (ndeg_add (ndeg_mul (hc _ rfl) (ndeg_prod_le (2 ^ mt S) _ fun p hp ↦ ?_))
      natDegree_one.le).trans ?_⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
      exact hc _ rfl
    · simp only [List.length_map]
      omega
  · split_ifs at h
    · obtain ⟨nc, -, hnc⟩ := List.mem_filterMap.mp h
      obtain ⟨slot, -, rfl⟩ := Option.map_eq_some_iff.mp hnc
      exact ⟨hl, (ndeg_add (ndeg_add (hc _ rfl) (slotP_le S c1 slot)) (ndeg_C _)).trans
        (by unfold slotB at hT; omega)⟩
    · exact absurd h List.not_mem_nil

theorem constraintsP_le (pw : List E) :
    ∀ mw ∈ constraintsP S c1 pw, mw.1.natDegree ≤ 2 ^ S.constraintVars ∧ mw.2.natDegree ≤ consB S := by
  intro mw hmw
  unfold constraintsP at hmw
  rcases List.mem_append.mp hmw with h | h
  · obtain ⟨tab, htab, h⟩ := List.mem_flatMap.mp h
    exact tableConstraintsP_le S c1 tab htab mw h
  · unfold linesP at h
    obtain ⟨lk, -, rfl⟩ := List.mem_map.mp h
    refine ⟨liftP_le 1 S.constraintVars, ?_⟩
    have := c1P_le S c1 (.memory lk.2) (by simp)
    have hx : (X * C (lk.1.1 + lk.1.2) : Polynomial E).natDegree ≤ 1 + 0 := ndeg_mul natDegree_X_le (ndeg_C _)
    have hL : 2 ^ m1 S + 1 ≤ consB S := le_max_right _ _
    exact (ndeg_add (ndeg_add this (ndeg_C _)) hx).trans (by omega)

/-- **The constraint quotient's identity's bound.** -/
def wB (S : Shape) (zbB : ℕ) : ℕ :=
  zbB + max (2 ^ S.constraintVars + consB S) (((chunks (constraintCount S)).map (2 ^ ·)).sum + 2 ^ S.constraintVars)

theorem wP_le (pw : List E) (gamma : E) (zbP : Polynomial E) (zbB : ℕ) (hz : zbP.natDegree ≤ zbB) :
    (wP S c1 c2 pw gamma zbP).natDegree ≤ wB S zbB := by
  unfold wP wB
  refine ndeg_mul hz (ndeg_max (natDegree_list_sum_le _ _ fun p hp ↦ ?_)
    (ndeg_mul (quotP_le S c2 _ _ (consQ_vars S)) (natDegree_digitP _)))
  obtain ⟨mw, hmw, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h1, h2⟩ := constraintsP_le S c1 pw mw.1 (fst_mem_zipIdx hmw)
  exact ndeg_mul (ndeg_Cmul _ h1) h2

/-! ## The tree, the root -/

/-- **The tree's identity's bound.** -/
def treeB (S : Shape) : ℕ :=
  max (2 ^ 1 + max (2 * 2 ^ m2 S) (2 ^ m2 S + 2 ^ m2 S)) (2 ^ S.heap.h + max (2 ^ m2 S) (2 ^ S.heap.h + 2 ^ 0))

theorem treeP_le : (treeP S c2).natDegree ≤ treeB S := by
  unfold treeP treeB
  have hs : (c2P S c2 .heap (fun l ↦ digitP (l + 1))).natDegree ≤ 2 * 2 ^ m2 S := by
    refine (c2P_le S c2 _ _).trans ((Finset.sum_le_sum fun l _ ↦ natDegree_digitP (l + 1)).trans ?_)
    simp only [pow_succ, ← Finset.sum_mul]
    have := sum_pow_le (m2 S)
    omega
  have hn : (c2P S c2 .heap (fun l ↦ if l = 0 then digitP 0 + 1 else digitP l)).natDegree ≤ 2 ^ m2 S := by
    refine (c2P_le S c2 _ _).trans (sum_le_pow _ _ fun l ↦ ?_)
    split_ifs with h
    · subst h
      exact (ndeg_add (natDegree_digitP 0) natDegree_one.le).trans (by simp)
    · exact natDegree_digitP l
  have h1 : (c2P S c2 (.treeQuotient 1) digitP).natDegree ≤ 2 ^ 0 := colPoly_digits _ _ _ _ (treeQ1_vars S)
  exact ndeg_max (ndeg_mul (natDegree_digitP 1) (ndeg_max hs (ndeg_mul (c2P_digits S c2 _) hn)))
    (ndeg_mul (natDegree_digitP _) (ndeg_max (c2P_digits S c2 _) (ndeg_mul (natDegree_digitP _) h1)))

theorem rootP_le (weights : List E) (beta : E) : (rootP S c2 weights beta).natDegree ≤ 0 := by
  unfold rootP
  have h := c2P_le S c2 .heap (fun l ↦ if l = 0 then (1 : Polynomial E) else 0)
  have h0 : ∑ l ∈ range (m2 S), ((fun l ↦ if l = 0 then (1 : Polynomial E) else 0) l).natDegree = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by dsimp only; split_ifs <;> simp
  rw [h0] at h
  exact (ndeg_add (ndeg_Cmul _ h) (ndeg_C _)).trans (by simp)

/-! ## The heap's blocks -/

/-- The memory's pull fingerprint's bound (`C1`'s variables `a1`, the setup's addresses' `aa`). -/
def memB (a1 aa : ℕ) : ℕ := max (max (max (max 0 0) (2 ^ aa)) (2 ^ a1)) (2 ^ a1)

/-- The bytecode's pull fingerprint's bound (the setup's variables `a3`). -/
def bcB (a1 a3 : ℕ) : ℕ := max (max 0 (2 ^ (a3 - 4))) (2 ^ a1)

theorem memPullP_le (weights : List E) (beta : E) : (memPullP S c1 setup weights beta).natDegree ≤
    memB (m1 S) (ma S) := by
  unfold memPullP memB
  refine ndeg_max (ndeg_max (ndeg_max (ndeg_max (ndeg_C _) (ndeg_C _))
    (ndeg_Cmul _ (suP_address S setup)))
    (ndeg_Cmul _ (c1P_le S c1 _ (by simp)))) (natDegree_list_sum_le _ _ fun p hp ↦ ?_)
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
  exact ndeg_Cmul _ (c1P_le S c1 _ (by simp))

theorem bcPullP_le (alphas weights : List E) (beta : E) :
    (bcPullP S c1 setup alphas weights beta).natDegree ≤ bcB (m1 S) (m3 S) := by
  unfold bcPullP bcB
  refine ndeg_max (ndeg_max (ndeg_C _) ((suP_le S setup _ _).trans (tuple_sum_le _ _ fun l ↦ ?_)))
    (ndeg_Cmul _ (c1P_le S c1 _ (by simp)))
  split_ifs
  · rw [natDegree_C]
  · exact natDegree_digitP _

/-- **A heap block's leaf identity's bound**, at the tables' heights and the stacks' variables: `a1` of `C1`'s
columns, `t1` of its tables', `aa` of the setup's addresses, `a3` of its bytecode tuples. -/
def blockB (heights : List ℕ) (a1 t1 aa a3 : ℕ) (b : Block) : ℕ :=
  match b.leaves with
  | .unused => max (2 ^ b.r) 0
  | .memory =>
    max (max (2 ^ b.r + memB a1 aa)
        (((chunks (Spec.Pi1.degree (2 * (2 ^ b.r - 1)) (2 ^ b.r) + 1)).map (2 ^ ·)).sum + 2 ^ b.r))
      (max (memB a1 aa) (max 0 (2 ^ a1)))
  | .bytecode =>
    max (max (2 ^ b.r + bcB a1 a3)
        (((chunks (Spec.Pi1.degree (2 * (2 ^ b.r - 1)) (2 ^ b.r) + 1)).map (2 ^ ·)).sum + 2 ^ b.r))
      (max (bcB a1 a3) (max 0 (2 ^ a1)))
  | .table t =>
    let zB := 2 ^ heights.getD t 0 + 2 ^ heights.getD t 0
    let nf := nFlushes (tables.getD t default)
    max (max (2 ^ b.r + max (nf * (2 * 2 ^ t1) + 2 ^ b.r) (2 * zB))
        (((chunks (tableLeafCount (tables.getD t default) b.r)).map (2 ^ ·)).sum + (2 ^ b.r + zB)))
      (max (nf * (2 * 2 ^ t1) + 2 ^ b.r) (2 * zB))

theorem blockP_le (bits : List (List E)) (alphas : List E) (beta : E) (b : Block) (index : ℕ)
    (hb : S.heap.blocks[index]? = some b) :
    (blockP S c1 c2 setup bits alphas beta b index).natDegree ≤
      blockB S.heights (m1 S) (mt S) (ma S) (m3 S) b := by
  have hR := heapP_mix_le S c2 b
  obtain ⟨leaves, r, pos⟩ := b
  have hq (sizes : List ℕ) (hs : Pi1.Sound.Code.leafChunkOf (⟨leaves, r, pos⟩, index) = some (index, sizes)) :=
    quotP_le S c2 (Column.leafQuotient index) sizes (leafQ_vars hb hs)
  cases leaves with
  | unused =>
    exact ndeg_max hR natDegree_one.le
  | memory =>
    exact ndeg_max (ndeg_max (ndeg_mul hR (memPullP_le S c1 setup _ _))
      (ndeg_mul (hq _ rfl) (natDegree_digitP _)))
      (ndeg_max (memPullP_le S c1 setup _ _) (ndeg_Cmul _ (ndeg_max natDegree_one.le (c1P_le S c1 _ (by simp)))))
  | bytecode =>
    exact ndeg_max (ndeg_max (ndeg_mul hR (bcPullP_le S c1 setup _ _ _))
      (ndeg_mul (hq _ rfl) (natDegree_digitP _)))
      (ndeg_max (bcPullP_le S c1 setup _ _ _) (ndeg_Cmul _ (ndeg_max natDegree_one.le (c1P_le S c1 _ (by simp)))))
  | table t =>
    have hcols : ∀ c, (c1P S c1 (.table (tables.getD t default).opcode c)).natDegree ≤ 2 ^ mt S :=
      fun c ↦ c1P_table S c1 _ rfl
    have hZ := zActP_le (bits.getD t []) (S.heights.getD t 0)
    exact ndeg_max (ndeg_max
      (ndeg_mul hR (ndeg_max (ndeg_mul (pullP_le _ _ _ _ _ hcols) (natDegree_digitP _)) (ndeg_sq hZ)))
      (ndeg_mul (hq _ rfl) (ndeg_mul (natDegree_digitP _) hZ)))
      (ndeg_max (ndeg_mul (pushP_le _ _ _ _ _ hcols) (natDegree_digitP _)) (ndeg_sq hZ))

end Cons

/-! ## The identities -/

/-- **The identities' degrees' bound** at a shape. -/
def degTotal (S : Shape) : ℕ :=
  treeB S + (0 + (wB S (2 * 2 ^ S.heights.getD opSha3 0) +
    (S.heap.blocks.map (blockB S.heights (m1 S) (mt S) (ma S) (m3 S))).sum))

/-- **`degBound`**: the identities' degrees sum to at most `degTotal`. -/
theorem degBound (D : Dep) :
    ∀ s c1 ch fd c2, ((polys D s c1 ch fd c2).map natDegree).sum ≤ degTotal D.shape := by
  intro s c1 ch fd c2
  unfold polys
  split_ifs
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.map_map]
    unfold degTotal
    rw [← add_assoc, ← add_assoc, ← add_assoc]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (treeP_le _ _) (rootP_le _ _ _ _))
      (wP_le _ _ _ _ _ _ _ (zb_natDegree_le D fd))) ?_
    have e : D.shape.heap.blocks.map (blockB D.shape.heights (m1 D.shape) (mt D.shape) (ma D.shape) (m3 D.shape)) =
        D.shape.heap.blocks.zipIdx.map fun bi ↦
          blockB D.shape.heights (m1 D.shape) (mt D.shape) (ma D.shape) (m3 D.shape) bi.1 := by
      conv_lhs => rw [← List.zipIdx_map_fst 0 D.shape.heap.blocks]
      rw [List.map_map]
      rfl
    rw [e]
    exact List.sum_le_sum fun bi hbi ↦ blockP_le _ _ _ _ _ _ _ _ _ (List.mem_zipIdx_iff_getElem?.mp hbi)
  · simp

end Pi1.Ids

end
