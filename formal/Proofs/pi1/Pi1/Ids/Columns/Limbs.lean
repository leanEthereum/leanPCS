-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Batch.Weight

@[expose] public section

/-!
# The layouts' limbs

Every stack has at most the batch's variables (`layoutVars`), and every limb's variables are at most its stack's
(`new_limbs`, from `StackLayout.new`'s offsets): so a batch over at most `64` variables has every limb below `2^62`
(`limbsSmall_of`), `weightAtLinear`'s hypothesis.
-/

namespace Pi1.Ids

open Pi1.Rounds Spec Spec.Pi1 Pi1.Sound.Code LeanPcs.Field LeanVM.Parameters

/-- **`layoutVars`**: every stack has at most the batch's variables. -/
theorem layoutVars (S : Shape) (c : Commitment) : (layoutOf S c).vars ≤ batchV S := by
  unfold layoutOf batchV batchVarsOf
  generalize layoutsOf S = L
  have key : ∀ (L : List (Commitment × StackLayout)) (m : ℕ), m ≤ L.foldl (fun m (x : Commitment × StackLayout) ↦
      max m x.2.vars) m ∧ ∀ x ∈ L, x.2.vars ≤ L.foldl (fun m (x : Commitment × StackLayout) ↦ max m x.2.vars) m := by
    intro L
    induction L with
    | nil => intro m; simp
    | cons y L ih =>
      intro m
      obtain ⟨h1, h2⟩ := ih (max m y.2.vars)
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx
  cases h : List.find? (fun x : Commitment × StackLayout ↦ x.1 == c) L with
  | none => simp only [Option.map_none, Option.getD_none]; exact Nat.zero_le _
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    exact (key L 0).2 x (List.mem_of_find?_eq_some h)

/-! ## The layouts' limbs -/

/-- `StackLayout::new`'s pieces. -/
def piecesOf (columns : List (Column × ℕ × Bool)) : List (Column × ℕ × ℕ) :=
  (columns.flatMap fun (column, vars, eValued) ↦
    (List.range (if eValued then 3 else 1)).map fun limb ↦ (column, limb, vars)).mergeSort fun a b ↦ a.2.2 ≥ b.2.2

/-- `StackLayout::new`'s step on a piece. -/
def blkStep : List (Column × ℕ × ℕ × ℕ) × ℕ → Column × ℕ × ℕ → List (Column × ℕ × ℕ × ℕ) × ℕ
  | (blocks, offset), (column, limb, vars) => (blocks ++ [(column, limb, vars, offset)], offset + 2 ^ vars)

theorem stackLayout_new_eq (columns : List (Column × ℕ × Bool)) : StackLayout.new columns =
    (let (blocks, offset) := (piecesOf columns).foldl blkStep ([], 0)
     ⟨max (log2Ceil (max offset 2)) minVariables, blocks⟩) := rfl

theorem fold_blocks : ∀ (P : List (Column × ℕ × ℕ)) (acc : List (Column × ℕ × ℕ × ℕ) × ℕ),
    (∀ b ∈ acc.1, 2 ^ b.2.2.1 ≤ acc.2) → ∀ b ∈ (P.foldl blkStep acc).1, 2 ^ b.2.2.1 ≤ (P.foldl blkStep acc).2
  | [], _, h => h
  | x :: P, acc, h => by
    refine fold_blocks P (blkStep acc x) fun b hb ↦ ?_
    obtain ⟨blocks, offset⟩ := acc
    obtain ⟨column, limb, vars⟩ := x
    simp only [blkStep, List.mem_append, List.mem_singleton] at hb ⊢
    rcases hb with hb | rfl
    · exact (h b hb).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

theorem le_vars_of_pow {v off : ℕ} (h : 2 ^ v ≤ off) : v ≤ max (log2Ceil (max off 2)) minVariables := by
  refine le_trans ?_ (le_max_left _ _)
  unfold log2Ceil
  have hn : ¬ max off 2 ≤ 1 := by omega
  simp only [hn, ↓reduceIte]
  rcases v with _ | v
  · exact Nat.zero_le _
  · have h2 : 2 ^ v ≤ max off 2 - 1 := by
      have : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
      have := Nat.one_le_two_pow (n := v)
      omega
    have := (Nat.le_log2 (by omega)).2 h2
    omega

/-- **Every limb's variables are at most its stack's.** -/
theorem new_limbs (columns : List (Column × ℕ × Bool)) (col : Column) :
    ∀ x ∈ (StackLayout.new columns).limbs col, x.2.1 ≤ (StackLayout.new columns).vars := by
  intro x hx
  rw [stackLayout_new_eq] at hx ⊢
  rcases hR : (piecesOf columns).foldl blkStep ([], 0) with ⟨blocks, offset⟩
  have hI := fold_blocks (piecesOf columns) ([], 0) (by simp)
  rw [hR] at hI hx
  simp only [StackLayout.limbs, List.mem_map, List.mem_filter] at hx
  obtain ⟨⟨c, limb, vars, off⟩, ⟨hb, -⟩, rfl⟩ := hx
  exact le_vars_of_pow (hI _ hb)

theorem layoutOf_new (S : Shape) (c : Commitment) : ∃ X, layoutOf S c = StackLayout.new X := by
  cases c <;> exact ⟨_, rfl⟩

/-- **`limbsSmall`** from the batch's variables. -/
theorem limbsSmall_of (S : Shape) (h : batchV S ≤ 64) (c : Commitment) : LimbsSmall (layoutOf S c) := by
  intro col x hx
  obtain ⟨X, hX⟩ := layoutOf_new S c
  have h1 := new_limbs X col x (hX ▸ hx)
  have h2 := layoutVars S c
  rw [hX] at h2
  have : (64 : ℕ) < 2 ^ 62 := by norm_num
  omega

end Pi1.Ids

end
