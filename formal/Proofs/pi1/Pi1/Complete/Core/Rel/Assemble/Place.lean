-- New here: where the prover's placements (`placeLimb`, `placeE`) put a column's words in a stack (completeness).
module

public import Pi1.Complete.Core.Rel.AtT
public import Pi1.Ids.Limbs
public import Pi1.Ids.RingIn

/-!
# A column's words, placed

`StackLayout.new` lays its blocks one after the other (`blocks_disjoint`: a block ends before the next starts;
`blocks_inside`: every block inside the stack's `2^vars` words). The prover fills a column's limb `l` by `placeLimb`
(the subset sums of its novel coefficients at the block `find?` gives limb `l`), an `E` column by `placeE` (its three
limbs), a list of columns by `placeAll`.

**`placeAll_extract`**: when the listed columns are distinct, the block of a listed column's limb holds, after all the
placements, the subset sums of that limb's novel coefficients: a placement writes only its own column's blocks, and
distinct blocks are disjoint.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Ids

/-! ## The layout's blocks -/

/-- A block's end. -/
def blockEnd (b : Column × Nat × Nat × Nat) : Nat := b.2.2.2 + 2 ^ b.2.2.1

theorem fold_pairwise : ∀ (P : List (Column × Nat × Nat)) (acc : List (Column × Nat × Nat × Nat) × Nat),
    acc.1.Pairwise (fun a b ↦ blockEnd a ≤ b.2.2.2) → (∀ b ∈ acc.1, blockEnd b ≤ acc.2) →
      (P.foldl blkStep acc).1.Pairwise (fun a b ↦ blockEnd a ≤ b.2.2.2)
  | [], _, h, _ => h
  | x :: P, (blocks, offset), h, hin => by
    obtain ⟨c, l, v⟩ := x
    refine fold_pairwise P _ ?_ ?_
    · simp only [blkStep]
      exact List.pairwise_append.mpr ⟨h, List.pairwise_singleton _ _, fun a ha b hb ↦ by
        rw [List.mem_singleton] at hb; rw [hb]; exact hin a ha⟩
    · intro b hb
      simp only [blkStep, List.mem_append, List.mem_singleton] at hb ⊢
      rcases hb with hb | rfl
      · exact (hin b hb).trans (Nat.le_add_right _ _)
      · exact le_rfl

/-- **`StackLayout.new`'s blocks follow one another**: each ends before any later one starts. -/
theorem blocks_disjoint (columns : List (Column × Nat × Bool)) :
    (StackLayout.new columns).blocks.Pairwise (fun a b ↦ blockEnd a ≤ b.2.2.2) := by
  rw [stackLayout_new_eq]
  exact fold_pairwise _ ([], 0) List.Pairwise.nil (by simp)

/-- **`StackLayout.new`'s blocks lie inside the stack.** -/
theorem blocks_inside (columns : List (Column × Nat × Bool)) :
    ∀ b ∈ (StackLayout.new columns).blocks, blockEnd b ≤ 2 ^ (StackLayout.new columns).vars := by
  rw [stackLayout_new_eq]
  rcases hR : (piecesOf columns).foldl blkStep ([], 0) with ⟨B, total⟩
  intro b hb
  have h1 := fold_inside (piecesOf columns) ([], 0) (by simp) b (by rw [hR]; exact hb)
  rw [hR] at h1
  have h2 : max total 2 ≤ 2 ^ log2Ceil (max total 2) := le_two_pow_log2Ceil _ (le_max_right _ _)
  have h3 : 2 ^ log2Ceil (max total 2) ≤ 2 ^ max (log2Ceil (max total 2)) minVariables :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  exact h1.trans ((le_max_left _ _).trans (h2.trans h3))

/-- In a list pairwise related, two different members are related one way or the other. -/
theorem pairwise_or {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b ∨ R b a
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: l, h, a, ha, b, hb, hab => by
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl (hx b hb')
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr (hx a ha')
      · exact pairwise_or hl a ha' b hb' hab

/-- A block of a column is a block of the layout. -/
theorem mem_blocks_of_limbs {L : StackLayout} {col : Column} {x : Nat × Nat × Nat} (hx : x ∈ L.limbs col) :
    (col, x.1, x.2.1, x.2.2) ∈ L.blocks := by
  simp only [StackLayout.limbs, List.mem_map, List.mem_filter, beq_iff_eq] at hx
  obtain ⟨⟨c, l, v, o⟩, ⟨hb, rfl⟩, rfl⟩ := hx
  exact hb

/-- A position in a block `(limb, vars, offset)`. -/
def InBlock (x : Nat × Nat × Nat) (i : Nat) : Prop := x.2.2 ≤ i ∧ i < x.2.2 + 2 ^ x.2.1

instance (x : Nat × Nat × Nat) (i : Nat) : Decidable (InBlock x i) := inferInstanceAs (Decidable (_ ∧ _))

/-- **Two different blocks of `StackLayout.new` share no position.** -/
theorem not_inBlock_of_ne {columns : List (Column × Nat × Bool)} {col col' : Column} {x y : Nat × Nat × Nat}
    (hx : x ∈ (StackLayout.new columns).limbs col) (hy : y ∈ (StackLayout.new columns).limbs col')
    (hne : (col, x) ≠ (col', y)) {i : Nat} (hi : InBlock x i) : ¬ InBlock y i := by
  have hbx := mem_blocks_of_limbs hx
  have hby := mem_blocks_of_limbs hy
  have hne' : (col, x.1, x.2.1, x.2.2) ≠ (col', y.1, y.2.1, y.2.2) := fun h ↦ hne (by
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)⟩)
  rintro ⟨hy1, hy2⟩
  rcases pairwise_or (blocks_disjoint columns) _ hbx _ hby hne' with h | h <;>
    simp only [blockEnd] at h <;> unfold InBlock at hi <;> omega

/-! ## Writing a block -/

theorem foldl_set_size (o : Nat) (f : Nat → K) : ∀ (l : List Nat) (words : Array K),
    (l.foldl (fun w k ↦ w.set! (o + k) (f k)) words).size = words.size
  | [], _ => rfl
  | k :: l, words => by
    rw [List.foldl_cons, foldl_set_size o f l, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem foldl_set_getElem? (o : Nat) (f : Nat → K) : ∀ (l : List Nat) (words : Array K) (i : Nat),
    (l.foldl (fun w k ↦ w.set! (o + k) (f k)) words)[i]? =
      if o ≤ i ∧ i - o ∈ l ∧ i < words.size then some (f (i - o)) else words[i]?
  | [], words, i => by simp
  | k :: l, words, i => by
    rw [List.foldl_cons, foldl_set_getElem? o f l, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds,
      Array.getElem?_setIfInBounds]
    by_cases hk : o + k = i
    · subst hk
      have hk' : o + k - o = k := by omega
      by_cases hs : o + k < words.size <;> simp [hk', hs]
    · have hk' : ¬ (o ≤ i ∧ i - o = k) := fun h ↦ hk (by omega)
      by_cases h1 : o ≤ i ∧ i - o ∈ l ∧ i < words.size
      · simp only [h1, and_self, ↓reduceIte, List.mem_cons, or_true]
      · simp only [h1, ↓reduceIte, hk, List.mem_cons]
        split_ifs with h2
        · exfalso
          rcases h2 with ⟨ha, hb | hb, hc⟩
          · exact hk' ⟨ha, hb⟩
          · exact h1 ⟨ha, hb, hc⟩
        · rfl

/-- The subset sums `placeLimb` writes for a block of `vars` variables. -/
def limbWords (vars : Nat) (novel : Array K) : Array K :=
  subsetSums vars (Array.ofFn (n := 2 ^ vars) fun k ↦ novel.getD k.val 0)

theorem size_placeLimb (L : StackLayout) (col : Column) (limb : Nat) (novel words : Array K) :
    (placeLimb L col limb novel words).size = words.size := by
  unfold placeLimb
  split
  · rfl
  · exact foldl_set_size _ _ _ _

/-- **`placeLimb` writes the subset sums at the block `find?` gives**, nothing elsewhere. -/
theorem placeLimb_getElem? (L : StackLayout) (col : Column) (limb : Nat) (novel words : Array K)
    {x : Nat × Nat × Nat} (hf : (L.limbs col).find? (·.1 == limb) = some x) (i : Nat) :
    (placeLimb L col limb novel words)[i]? =
      if InBlock x i ∧ i < words.size then some ((limbWords x.2.1 novel).getD (i - x.2.2) 0) else words[i]? := by
  obtain ⟨l, v, o⟩ := x
  unfold placeLimb
  rw [hf]
  simp only
  rw [foldl_set_getElem?]
  unfold InBlock limbWords
  simp only [List.mem_range]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 ⟨⟨h1.1, by omega⟩, h1.2.2⟩
  · exfalso; exact h1 ⟨h2.1.1, by omega, h2.2⟩
  · rfl

theorem placeLimb_none (L : StackLayout) (col : Column) (limb : Nat) (novel words : Array K)
    (hf : (L.limbs col).find? (·.1 == limb) = none) : placeLimb L col limb novel words = words := by
  unfold placeLimb
  rw [hf]

/-- **`placeLimb` leaves a position of none of the column's blocks.** -/
theorem placeLimb_out (L : StackLayout) (col : Column) (limb : Nat) (novel words : Array K) {i : Nat}
    (h : ∀ x ∈ L.limbs col, x.1 = limb → ¬ InBlock x i) :
    (placeLimb L col limb novel words)[i]? = words[i]? := by
  rcases hf : (L.limbs col).find? (·.1 == limb) with _ | x
  · rw [placeLimb_none L col limb novel words hf]
  · rw [placeLimb_getElem? L col limb novel words hf]
    have hx := List.mem_of_find?_eq_some hf
    have hl : x.1 = limb := by simpa using List.find?_some hf
    split_ifs with h'
    · exact absurd h'.1 (h x hx hl)
    · rfl

/-- `placeE`'s three limbs, one after the other. -/
theorem placeE_eq (L : StackLayout) (col : Column) (novel : Array E) (words : Array K) :
    placeE L col novel words = placeLimb L col 2 (novel.map (·.c2))
      (placeLimb L col 1 (novel.map (·.c1)) (placeLimb L col 0 (novel.map (·.c0)) words)) := rfl

theorem size_placeE (L : StackLayout) (col : Column) (novel : Array E) (words : Array K) :
    (placeE L col novel words).size = words.size := by
  rw [placeE_eq, size_placeLimb, size_placeLimb, size_placeLimb]

/-- **`placeE` leaves a position of none of the column's blocks.** -/
theorem placeE_out (L : StackLayout) (col : Column) (novel : Array E) (words : Array K) {i : Nat}
    (h : ∀ x ∈ L.limbs col, ¬ InBlock x i) : (placeE L col novel words)[i]? = words[i]? := by
  rw [placeE_eq, placeLimb_out _ _ _ _ _ fun x hx _ ↦ h x hx, placeLimb_out _ _ _ _ _ fun x hx _ ↦ h x hx,
    placeLimb_out _ _ _ _ _ fun x hx _ ↦ h x hx]

/-- Limb `l`'s array of an `E` column. -/
def limbOf (novel : Array E) : Nat → Array K
  | 0 => novel.map (·.c0)
  | 1 => novel.map (·.c1)
  | _ => novel.map (·.c2)

/-- **`placeE` writes limb `l`'s subset sums at its block**, when the column's other blocks do not hold the
position. -/
theorem placeE_in (L : StackLayout) (col : Column) (novel : Array E) (words : Array K) {limb : Nat}
    (hlimb : limb < 3) {x : Nat × Nat × Nat} (hf : (L.limbs col).find? (·.1 == limb) = some x) {i : Nat}
    (hi : InBlock x i) (hs : i < words.size) (hother : ∀ y ∈ L.limbs col, y.1 ≠ limb → ¬ InBlock y i) :
    (placeE L col novel words)[i]? = some ((limbWords x.2.1 (limbOf novel limb)).getD (i - x.2.2) 0) := by
  have hl : x.1 = limb := by simpa using List.find?_some hf
  rw [placeE_eq]
  have hs0 := size_placeLimb L col 0 (novel.map (·.c0)) words
  have hs1 := size_placeLimb L col 1 (novel.map (·.c1)) (placeLimb L col 0 (novel.map (·.c0)) words)
  have out : ∀ (l : Nat), l ≠ limb → ∀ (a w : Array K), (placeLimb L col l a w)[i]? = w[i]? := fun l hne a w ↦
    placeLimb_out _ _ _ _ _ fun y hy hyl ↦ hother y hy (by omega)
  have hw : ∀ (a w : Array K), w.size = words.size →
      (placeLimb L col limb a w)[i]? = some ((limbWords x.2.1 a).getD (i - x.2.2) 0) := fun a w hw ↦ by
    rw [placeLimb_getElem? L col limb a w hf]
    split_ifs with h'
    · rfl
    · exact absurd ⟨hi, by omega⟩ h'
  interval_cases limb
  · rw [out 2 (by omega), out 1 (by omega), hw _ _ rfl]; rfl
  · rw [out 2 (by omega), hw _ _ hs0]; rfl
  · rw [hw _ _ (hs1.trans hs0)]; rfl

/-! ## A list of placements -/

/-- **The columns placed one after the other.** -/
def placeAll (L : StackLayout) (P : List (Column × Array E)) (words : Array K) : Array K :=
  P.foldl (fun w p ↦ placeE L p.1 p.2 w) words

theorem size_placeAll (L : StackLayout) : ∀ (P : List (Column × Array E)) (words : Array K),
    (placeAll L P words).size = words.size
  | [], _ => rfl
  | p :: P, words => by
    unfold placeAll
    rw [List.foldl_cons]
    exact (size_placeAll L P _).trans (size_placeE _ _ _ _)

/-- `placeAll` on `p :: P` places `p`, then `P`. -/
theorem placeAll_cons (L : StackLayout) (p : Column × Array E) (P : List (Column × Array E)) (words : Array K) :
    placeAll L (p :: P) words = placeAll L P (placeE L p.1 p.2 words) := rfl

/-- `placeAll` of an append places `P`, then `P'`. -/
theorem placeAll_append (L : StackLayout) (P P' : List (Column × Array E)) (words : Array K) :
    placeAll L (P ++ P') words = placeAll L P' (placeAll L P words) := by
  unfold placeAll; rw [List.foldl_append]

/-- Placements of other columns leave a position of the target's block. -/
theorem placeAll_out (L : StackLayout) {i : Nat} :
    ∀ (P : List (Column × Array E)) (words : Array K), (∀ p ∈ P, ∀ x ∈ L.limbs p.1, ¬ InBlock x i) →
      (placeAll L P words)[i]? = words[i]?
  | [], _, _ => rfl
  | p :: P, words, h => by
    rw [placeAll_cons, placeAll_out L P _ fun q hq ↦ h q (List.mem_cons_of_mem _ hq),
      placeE_out _ _ _ _ (h p List.mem_cons_self)]

/-- **A listed column's limb holds its subset sums after every placement**, the listed columns distinct, at a layout
of `StackLayout.new`. -/
theorem placeAll_getElem? (columns : List (Column × Nat × Bool)) (P : List (Column × Array E)) (words : Array K)
    (hP : (P.map Prod.fst).Nodup) {col : Column} {novel : Array E} (hmem : (col, novel) ∈ P) {limb : Nat}
    (hlimb : limb < 3) {x : Nat × Nat × Nat} (hf : ((StackLayout.new columns).limbs col).find? (·.1 == limb) = some x)
    {i : Nat} (hi : InBlock x i) (hs : i < words.size) :
    (placeAll (StackLayout.new columns) P words)[i]? =
      some ((limbWords x.2.1 (limbOf novel limb)).getD (i - x.2.2) 0) := by
  have hx := List.mem_of_find?_eq_some hf
  have hl : x.1 = limb := by simpa using List.find?_some hf
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hmem
  have hnd := hP
  rw [List.map_append, List.map_cons] at hnd
  have hB : ∀ p ∈ B, p.1 ≠ col := fun p hp hpc ↦ by
    have := (List.nodup_middle.mp hnd)
    exact (List.nodup_cons.mp this).1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, hpc⟩))
  rw [placeAll_append, placeAll_cons, placeAll_out _ B _ fun p hp y hy ↦
      not_inBlock_of_ne hx hy (fun h ↦ hB p hp (Prod.mk.inj h).1.symm) hi,
    placeE_in _ _ _ _ hlimb hf hi (by rw [size_placeAll]; exact hs) fun y hy hyl ↦
      not_inBlock_of_ne hx hy (fun h ↦ hyl (by rw [← hl]; exact (congrArg (·.1) (Prod.mk.inj h).2).symm)) hi]

/-- **A listed column's limb's block, after every placement**: its subset sums. -/
theorem placeAll_extract (columns : List (Column × Nat × Bool)) (P : List (Column × Array E)) (words : Array K)
    (hP : (P.map Prod.fst).Nodup) {col : Column} {novel : Array E} (hmem : (col, novel) ∈ P) {limb : Nat}
    (hlimb : limb < 3) {x : Nat × Nat × Nat} (hf : ((StackLayout.new columns).limbs col).find? (·.1 == limb) = some x)
    (hs : x.2.2 + 2 ^ x.2.1 ≤ words.size) :
    (placeAll (StackLayout.new columns) P words).extract x.2.2 (x.2.2 + 2 ^ x.2.1) =
      limbWords x.2.1 (limbOf novel limb) := by
  have hsize : (limbWords x.2.1 (limbOf novel limb)).size = 2 ^ x.2.1 := by
    unfold limbWords
    rw [Pi1.Stack.subsetSums_eq, Pi1.Stack.foldl_ssStage_size, Array.size_ofFn]
  have hW := size_placeAll (StackLayout.new columns) P words
  apply Array.ext
  · rw [Array.size_extract, hW, hsize]; omega
  · intro k h1 h2
    rw [Array.getElem_extract]
    have hk : k < 2 ^ x.2.1 := by rw [hsize] at h2; exact h2
    have := placeAll_getElem? columns P words hP hmem hlimb hf (i := x.2.2 + k) ⟨by omega, by omega⟩ (by omega)
    rw [Array.getElem?_eq_getElem (by rw [hW]; omega)] at this
    rw [Option.some.inj this, Nat.add_sub_cancel_left, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2]
    rfl

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.placeAll_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.placeAll_extract
