module

public import Pi2.Piop.Constants

/-!
# The groups' indicator sums: runs (S32) and fold values (D8t)

`crates/leanvm/rec/src/pi2/verifier.rs` (`indicator_runs`, `at_t`, `reduce`'s group fold). A group's indicator sum at
`t` is `Σ_(p ∈ g) 1/d_p`, `d_p = Ẑ_s(t) + z_p` the pair's denominator (`pairDen_eq`: `Ẑ_s(t + ω_base)`).

* D8t (`reduceValuesWith`): `(n, d) ← (1, d_(p_0))`, then `(n x + d, d x)` for the others: `n/d = Σ 1/d_p`
  (`valuesFold_div`).
* S32 (`atT`): the greedy `blockRuns` splits each block's pairs into cosets `k ⊕ span(basis)` of roles (the bases
  from `subspaces` are in reduced echelon form, so their spans have distinct points; a coset is taken only if all its
  roles are present), and a run's `c_R / Z_R(X)` (`X` its first pair's denominator, `Z_R` the subspace polynomial of
  the roles' `Ẑ_s(ω_ρ)`) is the sum of its pairs' `1/d_p` (`Subspace.sum_inv_spanList`); the runs of a group add up to
  `Σ_(p ∈ g) 1/d_p` (`atT_group`).
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2

/-! ## Lists -/

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun h ↦ ?_, nodup_eraseDups _⟩
    have := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    simp at this
  termination_by l => l.length
  decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → E) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- Summing by keys: over a duplicate-free list of keys holding every key, the keys' sums add up to the sum. -/
theorem sum_by_keys {α κ : Type} [DecidableEq κ] (key : α → κ) (f : α → E) (K : List κ) (hK : K.Nodup) :
    ∀ (L : List α), (∀ a ∈ L, key a ∈ K) →
      (K.map fun k ↦ ((L.filter fun a ↦ decide (key a = k)).map f).sum).sum = (L.map f).sum
  | [], _ => by simp
  | a :: L, h => by
    have hL := sum_by_keys key f K hK L fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    have e : ∀ k, (((a :: L).filter fun b ↦ decide (key b = k)).map f).sum =
        (if key a = k then f a else 0) + ((L.filter fun b ↦ decide (key b = k)).map f).sum := by
      intro k
      by_cases hk : key a = k
      · rw [List.filter_cons_of_pos (by simpa using hk), List.map_cons, List.sum_cons, ite_eq_left hk]
      · rw [List.filter_cons_of_neg (by simpa using hk), ite_eq_right hk, zero_add]
    simp only [e]
    rw [List.sum_map_add, hL, List.map_cons, List.sum_cons, ← List.sum_toFinset _ hK, Finset.sum_ite_eq]
    rw [ite_eq_left (List.mem_toFinset.mpr (h a List.mem_cons_self))]

/-- The elements of a list (distinct first coordinates) whose first coordinate is in `S` (distinct, each present)
sum as `S`. -/
theorem sum_filter_of_nodup {β : Type} (L : List (Nat × β)) (hL : (L.map (·.1)).Nodup) (S : List Nat)
    (hS : S.Nodup) (hsub : ∀ x ∈ S, ∃ e ∈ L, e.1 = x) (f : Nat → E) :
    ((L.filter fun e ↦ S.contains e.1).map fun e ↦ f e.1).sum = (S.map f).sum := by
  have hperm : ((L.map (·.1)).filter fun x ↦ S.contains x).Perm S := by
    refine (List.perm_ext_iff_of_nodup (hL.filter _) hS).mpr fun x ↦ ?_
    simp only [List.mem_filter, List.contains_iff_mem]
    constructor
    · exact fun h ↦ h.2
    · intro hx
      obtain ⟨e, he, rfl⟩ := hsub x hx
      exact ⟨List.mem_map_of_mem he, hx⟩
  rw [← (hperm.map f).sum_eq, List.filter_map, List.map_map]
  rfl

/-! ## The spans of `subspaces` -/

theorem spanPoints_eq_cons (basis : List Nat) : spanPoints basis = 0 :: (spanPoints basis).tail := by
  induction basis using List.reverseRecOn with
  | nil => rfl
  | append_singleton basis b ih => rw [spanPoints_append, ih]; rfl

/-- **A basis in reduced echelon form**: each vector's top bit `l` (`2^l ≤ v < 2^(l+1)`) above the previous ones'. -/
def Echelon : Nat → List Nat → Prop
  | _, [] => True
  | lo, v :: rest => ∃ l, lo ≤ l ∧ 2 ^ l ≤ v ∧ v < 2 ^ (l + 1) ∧ Echelon (l + 1) rest

/-- The span of an echelon basis has distinct points, all below `2^lo` past the points already there. -/
theorem nodup_foldl_span : ∀ (basis : List Nat) (lo : Nat) (pts : List Nat), Echelon lo basis → pts.Nodup →
    (∀ x ∈ pts, x < 2 ^ lo) →
      (basis.foldl (fun points b ↦ points ++ points.map (· ^^^ b)) pts).Nodup
  | [], _, _, _, hn, _ => hn
  | v :: rest, lo, pts, ⟨l, hlo, hv1, hv2, hrest⟩, hn, hlt => by
    rw [List.foldl_cons]
    have hpl : ∀ x ∈ pts, x < 2 ^ l := fun x hx ↦
      lt_of_lt_of_le (hlt x hx) (Nat.pow_le_pow_right (by norm_num) hlo)
    refine nodup_foldl_span rest (l + 1) _ hrest ?_ ?_
    · refine List.nodup_append.mpr ⟨hn, (hn.map_on fun a _ b _ hab ↦ ?_), ?_⟩
      · rw [← Nat.xor_xor_cancel_left v a, ← Nat.xor_xor_cancel_left v b, Nat.xor_comm v a, Nat.xor_comm v b,
          hab]
      · intro a ha b hb hab
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        have h1 : a < 2 ^ l := hpl a ha
        have h2 : c < 2 ^ l := hpl c hc
        have : (c ^^^ v).testBit l = true := by
          rw [Nat.testBit_xor, Nat.testBit_lt_two_pow h2, Bool.false_xor]
          exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hv1 hv2
        rw [← hab, Nat.testBit_lt_two_pow h1] at this
        exact absurd this Bool.false_ne_true
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact lt_trans (hpl x hx) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact Nat.xor_lt_two_pow (lt_trans (hpl c hc) (Nat.pow_lt_pow_right (by norm_num) (by omega))) hv2

theorem nodup_spanPoints {basis : List Nat} (h : Echelon 0 basis) : (spanPoints basis).Nodup :=
  nodup_foldl_span basis 0 [0] h (List.nodup_singleton 0) (by simp)

/-- A basis vector's bounds from its top bit. -/
def TopBit (l v : Nat) : Prop := 2 ^ l ≤ v ∧ v < 2 ^ (l + 1)

theorem echelon_of_forall2 : ∀ {ls X : List Nat} (lo : Nat), List.Forall₂ TopBit ls X → ls.Pairwise (· < ·) →
    (∀ l ∈ ls, lo ≤ l) → Echelon lo X
  | [], [], _, _, _, _ => trivial
  | l :: ls, v :: X, lo, List.Forall₂.cons hv hrest, hp, hlo =>
    ⟨l, hlo l List.mem_cons_self, hv.1, hv.2, echelon_of_forall2 (l + 1) hrest (List.pairwise_cons.mp hp).2
      fun l' hl' ↦ (List.pairwise_cons.mp hp).1 l' hl'⟩

/-- `subspaces`' inner loop: `2^l` with bits below `l` set keeps its top bit. -/
theorem topBit_foldl {l : Nat} (step : Nat × Nat → Nat → Nat × Nat)
    (hstep : ∀ v p b, (step (v, p) b).1 = v ∨ (step (v, p) b).1 = v ||| 2 ^ b) :
    ∀ (f : List Nat) (v p : Nat), (∀ b ∈ f, b < l) → TopBit l v → TopBit l (f.foldl step (v, p)).1
  | [], _, _, _, hv => hv
  | b :: f, v, p, hf, hv => by
    rw [List.foldl_cons, ← Prod.mk.eta (p := step (v, p) b)]
    refine topBit_foldl step hstep f _ _ (fun b' hb' ↦ hf b' (List.mem_cons_of_mem b hb')) ?_
    rcases hstep v p b with h | h <;> rw [h]
    · exact hv
    · refine ⟨le_trans hv.1 Nat.left_le_or, Nat.or_lt_two_pow hv.2 ?_⟩
      exact Nat.pow_lt_pow_right (by norm_num) (by have := hf b List.mem_cons_self; omega)

/-- `subspaces`' outer loop: each `(lead, free bits)` appends one vector of that top bit. -/
theorem forall2_foldl (step : List Nat × Nat → Nat × List Nat → List Nat × Nat)
    (hstep : ∀ bs p l f, (∀ b ∈ f, b < l) → ∃ v, (step (bs, p) (l, f)).1 = bs ++ [v] ∧ TopBit l v) :
    ∀ (zs : List (Nat × List Nat)) (bs : List Nat) (p : Nat), (∀ z ∈ zs, ∀ b ∈ z.2, b < z.1) →
      ∃ X, (zs.foldl step (bs, p)).1 = bs ++ X ∧ List.Forall₂ TopBit (zs.map (·.1)) X
  | [], bs, _, _ => ⟨[], by simp, List.Forall₂.nil⟩
  | z :: zs, bs, p, hz => by
    obtain ⟨v, hv, hb⟩ := hstep bs p z.1 z.2 (hz z List.mem_cons_self)
    rw [List.foldl_cons, ← Prod.mk.eta (p := step (bs, p) z)]
    obtain ⟨X, hX, hF⟩ := forall2_foldl step hstep zs _ _ fun z' hz' ↦ hz z' (List.mem_cons_of_mem z hz')
    refine ⟨v :: X, ?_, List.Forall₂.cons hb hF⟩
    rw [hX, show (step (bs, p) z).1 = bs ++ [v] from hv, List.append_assoc, List.singleton_append]

theorem mem_zip_map_self {g : Nat → List Nat} : ∀ {ls : List Nat} {z : Nat × List Nat},
    z ∈ ls.zip (ls.map g) → z.2 = g z.1
  | [], _, h => by simp at h
  | l :: ls, z, h => by
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact mem_zip_map_self h

theorem echelon_foldl (step : List Nat × Nat → Nat × List Nat → List Nat × Nat)
    (hstep : ∀ bs p l f, (∀ b ∈ f, b < l) → ∃ v, (step (bs, p) (l, f)).1 = bs ++ [v] ∧ TopBit l v)
    (zs : List (Nat × List Nat)) (p : Nat) (hz : ∀ z ∈ zs, ∀ b ∈ z.2, b < z.1)
    (hp : (zs.map (·.1)).Pairwise (· < ·)) : Echelon 0 (zs.foldl step ([], p)).1 := by
  obtain ⟨X, hX, hF⟩ := forall2_foldl step hstep zs [] p hz
  rw [hX, List.nil_append]
  exact echelon_of_forall2 0 hF hp (fun _ _ ↦ Nat.zero_le _)

/-- **The subspaces' bases are in reduced echelon form**: every listed subspace is the span of its basis, with
distinct points. -/
theorem subspaces_spec (r : Nat) : ∀ e ∈ subspaces r, e.1 = spanPoints e.2 ∧ (spanPoints e.2).Nodup := by
  intro e he
  unfold subspaces at he
  dsimp only at he
  rw [List.mem_mergeSort] at he
  simp only [List.mem_flatMap, List.mem_map] at he
  obtain ⟨leads, -, pick, -, rfl⟩ := he
  refine ⟨rfl, nodup_spanPoints (echelon_foldl _ ?_ _ _ ?_ ?_)⟩
  · intro bs p l f hf
    refine ⟨_, rfl, topBit_foldl _ (fun v p b ↦ ?_) f _ p hf
      ⟨le_refl _, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩⟩
    dsimp only
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro z hz b hb
    rw [mem_zip_map_self hz] at hb
    exact List.mem_range.mp (List.mem_filter.mp hb).1
  · rw [List.map_fst_zip (by simp)]
    exact List.Pairwise.filter _ List.pairwise_lt_range

/-! ## `blockRuns` -/

/-- The run `blockRuns` finds first: the largest listed subspace one of whose cosets `k ⊕ span` has all its roles
left. -/
def runFind (all : List (List Nat × List Nat)) (left : List (Nat × Nat)) : Option (Nat × List Nat) :=
  all.findSome? fun x ↦
    ((left.map fun x ↦ x.1).find? fun k ↦ x.1.all fun y ↦ left.any fun z ↦ decide (z.1 = k ^^^ y)).map
      fun k ↦ (k, x.2)

theorem blockRuns_cons (all : List (List Nat × List Nat)) (g : Nat → K) (fuel : Nat) (e : Nat × Nat)
    (rest : List (Nat × Nat)) :
    blockRuns all g (fuel + 1) (e :: rest) =
      ⟨(((e :: rest).find? fun x ↦ decide (x.1 = ((runFind all (e :: rest)).getD (e.1, [])).1)).map
          (·.2)).getD 0,
        ((runFind all (e :: rest)).getD (e.1, [])).2.foldl
          (fun steps b ↦ steps ++ [steps.foldl (fun z kap ↦ z * (z + kap)) (g b)]) []⟩ ::
        blockRuns all g fuel ((e :: rest).filter fun x ↦
          !((spanPoints ((runFind all (e :: rest)).getD (e.1, [])).2).any fun y ↦
            decide (x.1 = ((runFind all (e :: rest)).getD (e.1, [])).1 ^^^ y))) := by
  conv_lhs => rw [blockRuns]
  dsimp only
  rfl

/-- What a run's choice satisfies: its base role is left, every role of its coset is left, its span has distinct
points. -/
theorem runFind_spec {all : List (List Nat × List Nat)}
    (hall : ∀ e ∈ all, e.1 = spanPoints e.2 ∧ (spanPoints e.2).Nodup) (left : List (Nat × Nat)) {first : Nat}
    (hfirst : first ∈ left.map (·.1)) :
    ((runFind all left).getD (first, [])).1 ∈ left.map (·.1) ∧
      (∀ x ∈ spanPoints ((runFind all left).getD (first, [])).2,
        ((runFind all left).getD (first, [])).1 ^^^ x ∈ left.map (·.1)) ∧
      (spanPoints ((runFind all left).getD (first, [])).2).Nodup := by
  cases hf : runFind all left with
  | none =>
    simp only [Option.getD_none]
    refine ⟨hfirst, fun x hx ↦ ?_, List.nodup_singleton 0⟩
    rw [show spanPoints ([] : List Nat) = [0] from rfl, List.mem_singleton] at hx
    rw [hx, Nat.xor_zero]
    exact hfirst
  | some kb =>
    obtain ⟨⟨points, basis⟩, hmem, hx⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hx
    have hall' := hall _ hmem
    simp only at hall'
    simp only [Option.getD_some]
    have hpred := List.find?_some hk
    refine ⟨List.mem_of_find?_eq_some hk, fun x hxs ↦ ?_, hall'.2⟩
    rw [← hall'.1] at hxs
    have := (List.all_eq_true.mp hpred) x hxs
    obtain ⟨z, hz, hzk⟩ := List.any_eq_true.mp this
    exact List.mem_map.mpr ⟨z, hz, of_decide_eq_true hzk⟩

theorem sum_filter_add {β : Type} (l : List β) (p : β → Bool) (f : β → E) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun x ↦ !p x).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp])]
      simp only [List.map_cons, List.sum_cons, ih]
      ring
    · rw [List.filter_cons_of_neg hp, List.filter_cons_of_pos (by simpa using hp)]
      simp only [List.map_cons, List.sum_cons, ih]
      ring

theorem kE_eq_ofKHom' : (kE : K → E) = ofKHom := rfl

theorem foldl_kE (l : List K) (x : E) : l.foldl (fun z kap ↦ z * (z + kE kap)) x = subZ (l.map kE) x := by
  rw [subZ, List.foldl_map]
  rfl

/-- A run's value: `c_R / Z_R(X)`, `X = D(run.pair)` the denominator of its first pair (`at_t`). -/
def runVal (D : Nat → E) (run : IndicatorRun) : E :=
  kE (run.steps.foldl (fun acc kap ↦ acc * kap) 1) / run.steps.foldl (fun z kap ↦ z * (z + kE kap)) (D run.pair)

theorem foldl_mul_eq_prod (l : List K) : l.foldl (fun acc kap ↦ acc * kap) 1 = l.prod :=
  (List.prod_eq_foldl).symm

/-- **A run's value is its coset's sum** `Σ_(y ∈ span) 1/(X + γ(y))`, `X = A + γ(k)`, `γ = kE ∘ g` additive. -/
theorem runVal_coset (g : Nat → K) (hg0 : g 0 = 0) (hg : ∀ a b, g (a ^^^ b) = g a + g b) (A : E) (D : Nat → E)
    (k p : Nat) (basis : List Nat) (hX : D p = A + kE (g k))
    (hne : ∀ y ∈ spanPoints basis, A + kE (g (k ^^^ y)) ≠ 0) :
    runVal D ⟨p, basis.foldl (fun steps b ↦ steps ++ [steps.foldl (fun z kap ↦ z * (z + kap)) (g b)]) []⟩ =
      ((spanPoints basis).map fun y ↦ (A + kE (g (k ^^^ y)))⁻¹).sum := by
  have hG0 : kE (g 0) = 0 := by rw [hg0]; exact kE_zero
  have hGx : ∀ a b, kE (g (a ^^^ b)) = kE (g a) + kE (g b) := fun a b ↦ by rw [hg, kE_add]
  have hsteps : (basis.foldl (fun steps b ↦ steps ++ [steps.foldl (fun z kap ↦ z * (z + kap)) (g b)]) []).map
      kE = stepsOf (basis.map fun x ↦ kE (g x)) := by
    rw [stepsOf_map, kE_eq_ofKHom', map_stepsOf, List.map_map]
    rfl
  have hspanL : spanList (basis.map fun x ↦ kE (g x)) = (spanPoints basis).map fun x ↦ kE (g x) :=
    (map_spanPoints _ hG0 hGx basis).symm
  have hval : ∀ y, D p + kE (g y) = A + kE (g (k ^^^ y)) := fun y ↦ by rw [hX, hGx, add_assoc]
  unfold runVal
  dsimp only
  rw [foldl_mul_eq_prod, kE_prod, foldl_kE, hsteps, ← sum_inv_spanList]
  · rw [hspanL, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun y _ ↦ by simp only [Function.comp, hval])
  · rw [subZ_stepsOf, hspanL, List.map_map]
    intro h0
    obtain ⟨y, hy, hy0⟩ := List.mem_map.mp ((List.prod_eq_zero_iff).mp h0)
    simp only [Function.comp, hval] at hy0
    exact hne y hy hy0

/-- **The runs of a block add up to its pairs' `1/d_p`**: for pairs `(role, p)` of distinct roles whose
denominators are `D p = A + γ(role)`, `γ = Ẑ_s ∘ ω` additive, all nonzero. -/
theorem blockRuns_sum {all : List (List Nat × List Nat)}
    (hall : ∀ e ∈ all, e.1 = spanPoints e.2 ∧ (spanPoints e.2).Nodup) (g : Nat → K)
    (hg0 : g 0 = 0) (hg : ∀ a b, g (a ^^^ b) = g a + g b) (A : E) (D : Nat → E) :
    ∀ (fuel : Nat) (left : List (Nat × Nat)), left.length < fuel → (left.map (·.1)).Nodup →
      (∀ e ∈ left, D e.2 = A + kE (g e.1)) → (∀ e ∈ left, D e.2 ≠ 0) →
      ((blockRuns all g fuel left).map (runVal D)).sum = (left.map fun e ↦ (D e.2)⁻¹).sum := by
  intro fuel
  induction fuel with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
  intro left
  cases left with
  | nil => intro _ _ _ _; unfold blockRuns; rfl
  | cons e rest =>
    intro hlen hnd hD hD0
    obtain ⟨hk, hspan, hnodup⟩ := runFind_spec hall (e :: rest) (List.mem_map_of_mem List.mem_cons_self)
    rw [blockRuns_cons]
    generalize hkb : (runFind all (e :: rest)).getD (e.1, []) = kb at hk hspan hnodup ⊢
    obtain ⟨k, basis⟩ := kb
    simp only at hk hspan hnodup ⊢
    generalize hleft : e :: rest = left at hk hspan hlen hnd hD hD0 ⊢
    obtain ⟨S, hS⟩ : ∃ S, S = (spanPoints basis).map (k ^^^ ·) := ⟨_, rfl⟩
    have hSnd : S.Nodup := by
      rw [hS]
      refine hnodup.map_on fun a _ b _ hab ↦ ?_
      have := congrArg (k ^^^ ·) hab
      simpa only [Nat.xor_xor_cancel_left] using this
    have hSsub : ∀ x ∈ S, ∃ e ∈ left, e.1 = x := fun x hx ↦ by
      rw [hS] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e', he', h'⟩ := List.mem_map.mp (hspan y hy)
      exact ⟨e', he', h'⟩
    -- the denominators by role
    have hδ : ∀ x ∈ S, ∃ e ∈ left, e.1 = x ∧ D e.2 = A + kE (g x) := fun x hx ↦ by
      obtain ⟨e', he', h'⟩ := hSsub x hx
      exact ⟨e', he', h', h' ▸ hD e' he'⟩
    -- the run's first pair
    obtain ⟨ek, hek, hek1⟩ := List.mem_map.mp hk
    have hfind : ((left.find? fun x ↦ decide (x.1 = k)).map (·.2)).getD 0 = ek.2 := by
      cases hfd : left.find? fun x ↦ decide (x.1 = k) with
      | none =>
        have := List.find?_eq_none.mp hfd ek hek
        simp [hek1] at this
      | some e' =>
        have h0 := List.find?_some hfd
        have h1 : e'.1 = k := of_decide_eq_true h0
        have h2 := List.mem_of_find?_eq_some hfd
        simp only [Option.map_some, Option.getD_some]
        have := (List.inj_on_of_nodup_map hnd) h2 hek (h1.trans hek1.symm)
        rw [this]
    -- the run's value
    have hrun := runVal_coset g hg0 hg A D k ek.2 basis (by rw [hD ek hek, hek1]) (fun y hy h0 ↦ by
      obtain ⟨e', he', h1, h2⟩ := hδ (k ^^^ y) (hS ▸ List.mem_map_of_mem hy)
      exact hD0 e' he' (h2.trans h0))
    replace hrun : runVal D ⟨ek.2, basis.foldl
        (fun steps b ↦ steps ++ [steps.foldl (fun z kap ↦ z * (z + kap)) (g b)]) []⟩ =
        (S.map fun x ↦ (A + kE (g x))⁻¹).sum := by rw [hrun, hS, List.map_map]; rfl
    -- the rest
    have hfilt : (left.filter fun x ↦ !((spanPoints basis).any fun y ↦ decide (x.1 = k ^^^ y))) =
        left.filter fun x ↦ !(S.contains x.1) := by
      apply List.filter_congr
      intro x _
      congr 1
      rw [hS, Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem, List.mem_map]
      constructor
      · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, (of_decide_eq_true hxy).symm⟩
      · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, decide_eq_true hxy.symm⟩
    have hek_rm : S.contains ek.1 = true := by
      rw [List.contains_iff_mem, hS]
      refine List.mem_map.mpr ⟨0, ?_, by rw [Nat.xor_zero, hek1]⟩
      rw [spanPoints_eq_cons]
      exact List.mem_cons_self
    have hlen' : (left.filter fun x ↦ !(S.contains x.1)).length < fuel := by
      have h1 := (List.length_filter_lt_length_iff_exists (p := fun x ↦ !(S.contains x.1))).mpr
        ⟨ek, hek, by rw [hek_rm]; decide⟩
      have h2 : left.length ≤ fuel := Nat.lt_succ_iff.mp hlen
      omega
    have hsub := List.filter_sublist (p := fun x ↦ !(S.contains x.1)) (l := left)
    rw [hfilt, List.map_cons, List.sum_cons, hfind, hrun,
      ih _ hlen' ((hsub.map _).nodup hnd) (fun e' he' ↦ hD e' (hsub.mem he'))
        (fun e' he' ↦ hD0 e' (hsub.mem he')), sum_filter_add left (fun x ↦ S.contains x.1),
      ← sum_filter_of_nodup left hnd S hSnd hSsub (fun x ↦ (A + kE (g x))⁻¹)]
    have hmap : ((left.filter fun e ↦ S.contains e.1).map fun e ↦ (D e.2)⁻¹) =
        (left.filter fun e ↦ S.contains e.1).map fun e ↦ (A + kE (g e.1))⁻¹ :=
      List.map_congr_left fun e' he' ↦ by rw [hD e' (List.mem_of_mem_filter he')]
    rw [hmap]

end Pi2.Piop

end
