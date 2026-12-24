-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniSound/UniSound/Ids/Deployed.lean (`limbs_new_single`, `layoutAligned_new`) and
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsMain/Reading.lean (`c1LimbsK`, `c1AbsentK`, `setupLimbsK`), on
-- `Spec.Pi1.StackLayout.new` (`crates/leanvm/univariate/src/stacks.rs`, `StackLayout::new`).
module

public import Pi1.Ids.HeapRead

@[expose] public section

/-!
# One-limb columns inside their stack

**`limbs_single`**: a column listed once, `K`-valued, of `v` variables, is one limb of a `StackLayout.new` stack,
its block `[off, off + 2^v)` inside the stack's `2^vars` words (`StackLayout.new` lays the pieces end to end and takes
at least their total). **`limbs_absent`**: a column not listed has no limbs. At both reference shapes, every column
`C1`'s identities read is one limb (`c1_single`), and a table's columns past its width are absent (`c1_absent`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm

/-- `StackLayout::new`'s step: the piece at the running offset. -/
def layStep (acc : List (Column × ℕ × ℕ × ℕ) × ℕ) (p : Column × ℕ × ℕ) : List (Column × ℕ × ℕ × ℕ) × ℕ :=
  (acc.1 ++ [(p.1, p.2.1, p.2.2, acc.2)], acc.2 + 2 ^ p.2.2)

/-- The layout's fold: the blocks after `bs` are the pieces, each at the running offset, inside the final offset. -/
theorem layFold_blocks : ∀ (l : List (Column × ℕ × ℕ)) (bs : List (Column × ℕ × ℕ × ℕ)) (o : ℕ),
    (l.foldl layStep (bs, o)).1.map (fun b ↦ (b.1, b.2.1, b.2.2.1)) = bs.map (fun b ↦ (b.1, b.2.1, b.2.2.1)) ++ l ∧
      o ≤ (l.foldl layStep (bs, o)).2 ∧
      ∀ b ∈ (l.foldl layStep (bs, o)).1, b ∈ bs ∨ b.2.2.2 + 2 ^ b.2.2.1 ≤ (l.foldl layStep (bs, o)).2
  | [], bs, o => ⟨by simp, le_rfl, fun b hb ↦ Or.inl hb⟩
  | p :: l, bs, o => by
    obtain ⟨h1, h2, h3⟩ := layFold_blocks l (bs ++ [(p.1, p.2.1, p.2.2, o)]) (o + 2 ^ p.2.2)
    have hs : layStep (bs, o) p = (bs ++ [(p.1, p.2.1, p.2.2, o)], o + 2 ^ p.2.2) := rfl
    rw [List.foldl_cons, hs]
    refine ⟨?_, le_trans (Nat.le_add_right _ _) h2, fun b hb ↦ ?_⟩
    · rw [h1]; simp
    · rcases h3 b hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact Or.inl hb
        · rw [List.mem_singleton] at hb; subst hb; exact Or.inr h2
      · exact Or.inr hb

theorem flatMap_ite_filter {α β : Type} (p : α → Bool) (g : α → List β) : ∀ l : List α,
    l.flatMap (fun x ↦ if p x then g x else []) = (l.filter p).flatMap g
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.filter_cons]
    cases hx : p x
    · simp [flatMap_ite_filter p g xs]
    · simp [flatMap_ite_filter p g xs]

theorem le_pow_log2Ceil' (n : ℕ) : n ≤ 2 ^ log2Ceil n := by
  unfold log2Ceil
  split_ifs with h
  · simp; omega
  · have := Nat.lt_log2_self (n := n - 1)
    rw [pow_succ]
    omega

/-- **A column listed once is one limb, inside the stack.** -/
theorem limbs_single (columns : List (Column × ℕ × Bool)) (col : Column) (v : ℕ)
    (h : columns.filter (fun x ↦ x.1 == col) = [(col, v, false)]) :
    ∃ off, (StackLayout.new columns).limbs col = [(0, v, off)] ∧
      off + 2 ^ v ≤ 2 ^ (StackLayout.new columns).vars := by
  set pieces := columns.flatMap fun (x : Column × ℕ × Bool) ↦
    (List.range (if x.2.2 then 3 else 1)).map fun limb ↦ (x.1, limb, x.2.1) with hpieces
  have hpf : pieces.filter (fun p ↦ p.1 == col) = [(col, 0, v)] := by
    rw [hpieces, List.filter_flatMap]
    have e : ∀ x : Column × ℕ × Bool, ((List.range (if x.2.2 then 3 else 1)).map fun limb ↦ (x.1, limb, x.2.1)).filter
        (fun p ↦ p.1 == col) = if x.1 == col then (List.range (if x.2.2 then 3 else 1)).map fun limb ↦
          (x.1, limb, x.2.1) else [] := by
      intro x
      by_cases hx : (x.1 == col) = true
      · simp only [hx, ↓reduceIte]
        exact List.filter_eq_self.mpr fun p hp ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact hx
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact List.filter_eq_nil_iff.mpr fun p hp ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact hx
    rw [List.flatMap_congr fun x _ ↦ e x]
    have e2 := flatMap_ite_filter (fun x : Column × ℕ × Bool ↦ x.1 == col)
      (fun x ↦ (List.range (if x.2.2 then 3 else 1)).map fun limb ↦ (x.1, limb, x.2.1)) columns
    rw [e2, h]
    rfl
  set sorted := pieces.mergeSort fun a b ↦ decide (a.2.2 ≥ b.2.2)
  have hsf : sorted.filter (fun p ↦ p.1 == col) = [(col, 0, v)] := by
    have hp : (sorted.filter fun p ↦ p.1 == col).Perm (pieces.filter fun p ↦ p.1 == col) :=
      (List.mergeSort_perm _ _).filter _
    rw [hpf] at hp
    exact List.perm_singleton.mp hp
  obtain ⟨h1, h2, h3⟩ := layFold_blocks sorted [] 0
  set r := sorted.foldl layStep ([], 0) with hr
  have hlay : StackLayout.new columns = ⟨max (log2Ceil (max r.2 2)) minVariables, r.1⟩ := rfl
  simp only [List.map_nil, List.nil_append] at h1
  have hbf : (r.1.filter fun b ↦ b.1 == col).map (fun b ↦ (b.1, b.2.1, b.2.2.1)) = [(col, 0, v)] := by
    have e : (r.1.map (fun b ↦ (b.1, b.2.1, b.2.2.1))).filter (fun p ↦ p.1 == col) =
        (r.1.filter fun b ↦ b.1 == col).map (fun b ↦ (b.1, b.2.1, b.2.2.1)) := by
      rw [List.filter_map]; rfl
    rw [← e, h1, hsf]
  obtain ⟨b, hb⟩ : ∃ b, r.1.filter (fun b ↦ b.1 == col) = [b] := by
    rcases hl : r.1.filter (fun b ↦ b.1 == col) with _ | ⟨b, _ | ⟨b', l⟩⟩
    · rw [hl] at hbf; simp at hbf
    · exact ⟨b, hl⟩
    · rw [hl] at hbf; simp at hbf
  rw [hb] at hbf
  have hb' : b = (col, 0, v, b.2.2.2) := by
    obtain ⟨b1, b2, b3, b4⟩ := b
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hbf
    obtain ⟨h1', h2', h3'⟩ := hbf
    subst h1' h2' h3'
    rfl
  have hmem : b ∈ r.1 := by
    have : b ∈ r.1.filter (fun b ↦ b.1 == col) := by rw [hb]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  refine ⟨b.2.2.2, ?_, ?_⟩
  · rw [hlay]
    unfold StackLayout.limbs
    dsimp only
    rw [hb, hb']
    rfl
  · rcases h3 _ hmem with hm | hm
    · exact absurd hm List.not_mem_nil
    · rw [hlay]
      dsimp only
      have hv' : b.2.2.1 = v := by rw [hb']
      rw [hv'] at hm
      refine le_trans hm (le_trans (le_trans (le_max_left _ 2) (le_pow_log2Ceil' _)) ?_)
      exact Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)

/-- **A column not listed has no limbs.** -/
theorem limbs_absent (columns : List (Column × ℕ × Bool)) (col : Column)
    (h : ∀ x ∈ columns, x.1 ≠ col) : (StackLayout.new columns).limbs col = [] := by
  unfold StackLayout.limbs StackLayout.new
  dsimp only
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro b hb hbc
  rcases mem_fold_blocks _ (fun _ _ ↦ rfl) _ [] 0 b hb with hb | hb
  · exact List.not_mem_nil hb
  · obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp (List.mem_mergeSort.mp hb)
    obtain ⟨_, _, he⟩ := List.mem_map.mp hpx
    simp only [beq_iff_eq] at hbc
    have := congrArg Prod.fst he
    simp only at this
    exact h x hx (this.trans hbc)

end Pi1.Ids

end

/-- info: 'Pi1.Ids.limbs_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.limbs_single

/-- info: 'Pi1.Ids.limbs_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.limbs_absent
