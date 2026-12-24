module

public import Pi2.Piop.Constants

/-!
# The groups' indicator sums by runs (the block fold)

`crates/leanvm/rec/src/pi2/verifier.rs` (`indicator_runs`, `at_t`). A group's indicator sum at `t` is
`Σ_(p ∈ g) 1/d_p`, `d_p = Ẑ_s(t) + z_p` the pair's denominator (`specDen`; `pairDen_eq`: `Ẑ_s(t + ω_base)`).
`indicator_runs` splits each block's pairs into cosets `k ⊕ span(basis)` of roles, greedily (`blockRuns`): the bases
from `subspaces` are in reduced echelon form, so their spans have distinct points (`subspaces_spec`), and a coset is
taken only if all its roles are left (`runFind_spec`). A run's `c_R / Z_R(X)` (`X` its first pair's denominator, `Z_R`
the subspace polynomial of the roles' `γ(ρ) = Ẑ_s(ω_ρ)`) is the sum of its pairs' `1/d_p` (`runVal_coset`, from
`sum_inv_spanList`), and its `Z_R(X)` the product of their `d_p` (`runDen_coset`). So the runs of a block add up to
its pairs' `1/d_p` (`blockRuns_sum`), and **a group's entry of `at_t`, if its denominator is nonzero, has every
`d_p ≠ 0` and the value `Σ_(p ∈ g) 1/d_p`** (`atT_group`).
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
  | l :: _, _ :: _, _, List.Forall₂.cons hv hrest, hp, hlo =>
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

/-- `blockRuns` takes one coset run, then recurses on the roles left. -/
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

/-- A run's denominator: `Z_R(X)`, `X = D(run.pair)` (`at_t`). -/
def runDen (D : Nat → E) (run : IndicatorRun) : E := run.steps.foldl (fun z kap ↦ z * (z + kE kap)) (D run.pair)

/-- **A run's denominator is its coset's product** `Π_(y ∈ span) (X + γ(y))`. -/
theorem runDen_coset (g : Nat → K) (hg0 : g 0 = 0) (hg : ∀ a b, g (a ^^^ b) = g a + g b) (A : E) (D : Nat → E)
    (k p : Nat) (basis : List Nat) (hX : D p = A + kE (g k)) :
    runDen D ⟨p, basis.foldl (fun steps b ↦ steps ++ [steps.foldl (fun z kap ↦ z * (z + kap)) (g b)]) []⟩ =
      ((spanPoints basis).map fun y ↦ A + kE (g (k ^^^ y))).prod := by
  have hG0 : kE (g 0) = 0 := by rw [hg0]; exact kE_zero
  have hGx : ∀ a b, kE (g (a ^^^ b)) = kE (g a) + kE (g b) := fun a b ↦ by rw [hg, kE_add]
  have hsteps : (basis.foldl (fun steps b ↦ steps ++ [steps.foldl (fun z kap ↦ z * (z + kap)) (g b)]) []).map
      kE = stepsOf (basis.map fun x ↦ kE (g x)) := by
    rw [stepsOf_map, kE_eq_ofKHom', map_stepsOf, List.map_map]
    rfl
  unfold runDen
  dsimp only
  rw [foldl_kE, hsteps, subZ_stepsOf, ← map_spanPoints _ hG0 hGx basis, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun y _ ↦ by simp only [Function.comp]; rw [hX, hGx, add_assoc])

/-- **A role's pair in a block**: among entries `(role, pair)` of distinct roles, the pair found for role `k` is that of
the entry of role `k`. -/
theorem find_role_pair {left : List (Nat × Nat)} (hnd : (left.map (·.1)).Nodup) {k : Nat} {ek : Nat × Nat}
    (hek : ek ∈ left) (hek1 : ek.1 = k) : ((left.find? fun x ↦ decide (x.1 = k)).map (·.2)).getD 0 = ek.2 := by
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

/-- Leaving out the entries whose role is in the coset `k ⊕ span(basis)`, tested by the span or by the coset's
points, is the same. -/
theorem filter_not_coset (left : List (Nat × Nat)) (k : Nat) (basis : List Nat) :
    (left.filter fun x ↦ !((spanPoints basis).any fun y ↦ decide (x.1 = k ^^^ y))) =
      left.filter fun x ↦ !(((spanPoints basis).map (k ^^^ ·)).contains x.1) := by
  apply List.filter_congr
  intro x _
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, (of_decide_eq_true hxy).symm⟩
  · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, decide_eq_true hxy.symm⟩

/-- **The runs of a block add up to its pairs' `1/d_p`**: for pairs `(role, p)` of distinct roles whose
denominators are `D p = A + γ(role)`, `γ = kE ∘ g` additive, and runs of nonzero denominators; then every pair's
denominator is nonzero. -/
theorem blockRuns_sum {all : List (List Nat × List Nat)}
    (hall : ∀ e ∈ all, e.1 = spanPoints e.2 ∧ (spanPoints e.2).Nodup) (g : Nat → K)
    (hg0 : g 0 = 0) (hg : ∀ a b, g (a ^^^ b) = g a + g b) (A : E) (D : Nat → E) :
    ∀ (fuel : Nat) (left : List (Nat × Nat)), left.length < fuel → (left.map (·.1)).Nodup →
      (∀ e ∈ left, D e.2 = A + kE (g e.1)) → (∀ run ∈ blockRuns all g fuel left, runDen D run ≠ 0) →
      (∀ e ∈ left, D e.2 ≠ 0) ∧
        ((blockRuns all g fuel left).map (runVal D)).sum = (left.map fun e ↦ (D e.2)⁻¹).sum := by
  intro fuel
  induction fuel with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
  intro left
  cases left with
  | nil => intro _ _ _ _; refine ⟨by simp, ?_⟩; unfold blockRuns; rfl
  | cons e rest =>
    intro hlen hnd hD hR
    obtain ⟨hk, hspan, hnodup⟩ := runFind_spec hall (e :: rest) (List.mem_map_of_mem List.mem_cons_self)
    rw [blockRuns_cons] at hR ⊢
    generalize hkb : (runFind all (e :: rest)).getD (e.1, []) = kb at hk hspan hnodup hR ⊢
    obtain ⟨k, basis⟩ := kb
    simp only at hk hspan hnodup hR ⊢
    generalize hleft : e :: rest = left at hk hspan hlen hnd hD hR ⊢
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
    -- the run's first pair
    obtain ⟨ek, hek, hek1⟩ := List.mem_map.mp hk
    have hfind := find_role_pair hnd hek hek1
    rw [hfind] at hR ⊢
    have hX : D ek.2 = A + kE (g k) := by rw [hD ek hek, hek1]
    -- the coset's denominators are nonzero
    have hden := hR _ List.mem_cons_self
    rw [runDen_coset g hg0 hg A D k ek.2 basis hX] at hden
    have hne : ∀ y ∈ spanPoints basis, A + kE (g (k ^^^ y)) ≠ 0 := fun y hy h0 ↦
      hden (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨y, hy, h0⟩))
    have hrun := runVal_coset g hg0 hg A D k ek.2 basis hX hne
    replace hrun : runVal D ⟨ek.2, basis.foldl
        (fun steps b ↦ steps ++ [steps.foldl (fun z kap ↦ z * (z + kap)) (g b)]) []⟩ =
        (S.map fun x ↦ (A + kE (g x))⁻¹).sum := by rw [hrun, hS, List.map_map]; rfl
    -- the rest
    have hfilt := filter_not_coset left k basis
    rw [← hS] at hfilt
    rw [hfilt] at hR ⊢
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
    obtain ⟨ihD, ihS⟩ := ih _ hlen' ((hsub.map _).nodup hnd) (fun e' he' ↦ hD e' (hsub.mem he'))
      (fun run hrun' ↦ hR run (List.mem_cons_of_mem _ hrun'))
    refine ⟨fun e' he' ↦ ?_, ?_⟩
    · by_cases hc : S.contains e'.1 = true
      · rw [List.contains_iff_mem, hS] at hc
        obtain ⟨y, hy, hye⟩ := List.mem_map.mp hc
        rw [hD e' he', ← hye]
        exact hne y hy
      · exact ihD e' (List.mem_filter.mpr ⟨he', by simpa using hc⟩)
    rw [List.map_cons, List.sum_cons, hrun, ihS, sum_filter_add left (fun x ↦ S.contains x.1),
      ← sum_filter_of_nodup left hnd S hSnd hSsub (fun x ↦ (A + kE (g x))⁻¹)]
    have hmap : ((left.filter fun e ↦ S.contains e.1).map fun e ↦ (D e.2)⁻¹) =
        (left.filter fun e ↦ S.contains e.1).map fun e ↦ (A + kE (g e.1))⁻¹ :=
      List.map_congr_left fun e' he' ↦ by rw [hD e' (List.mem_of_mem_filter he')]
    rw [hmap]

/-! ## `at_t`'s fold over a group's runs -/

/-- `at_t`'s step: a run's `(n, d)` (`n = none` for one), added to the group's fraction. -/
def atStep (spec : VerifierSpec) (t : E) (acc : Option (Option E × E)) (run : IndicatorRun) :
    Option (Option E × E) :=
  let pair := spec.pairs.getD run.pair default
  let x := at! (blockVanishing spec t) pair.logRows + kE pair.z
  let d := run.steps.foldl (fun z kap ↦ z * (z + kE kap)) x
  let c := run.steps.foldl (fun acc kap ↦ acc * kap) (1 : K)
  let n : Option E := if c = 1 then none else some (kE c)
  some (match acc with
    | none => (n, d)
    | some (an, ad) =>
      let left := match an with | none => d | some an => an * d
      let right := match n with | none => ad | some n => n * ad
      (some (left + right), ad * d))

/-- `atT`'s groups are the folds of `atStep` over each group's runs. -/
theorem atT_groups (spec : VerifierSpec) (scalars : Array E) (alpha gamma t : E) :
    (atT spec scalars alpha gamma t).groups =
      spec.runs.map fun runs ↦ (runs.foldl (atStep spec t) none).getD (none, 1) := rfl

/-- The verifier's denominator of pair `p` at `t` (`d_p = Ẑ_s(t) + z_p`). -/
def specDen (spec : VerifierSpec) (t : E) (p : Nat) : E :=
  at! (blockVanishing spec t) (spec.pairs.getD p default).logRows + kE (spec.pairs.getD p default).z

/-- The value of an accumulated fraction: none is the empty sum. -/
def accVal : Option (Option E × E) → E
  | none => 0
  | some (n, d) => n.getD 1 / d

/-- The denominator of an accumulated fraction: none is one. -/
def accDen : Option (Option E × E) → E
  | none => 1
  | some (_, d) => d

theorem atStep_spec (spec : VerifierSpec) (t : E) (acc : Option (Option E × E)) (run : IndicatorRun) :
    accDen (atStep spec t acc run) = accDen acc * runDen (specDen spec t) run ∧
      (accDen acc * runDen (specDen spec t) run ≠ 0 →
        accVal (atStep spec t acc run) = accVal acc + runVal (specDen spec t) run) := by
  have hn : (if run.steps.foldl (fun acc kap ↦ acc * kap) (1 : K) = 1 then none
      else some (kE (run.steps.foldl (fun acc kap ↦ acc * kap) (1 : K)))).getD 1 =
      kE (run.steps.foldl (fun acc kap ↦ acc * kap) (1 : K)) := by
    split
    · next h => rw [h]; exact (map_one ofKHom).symm
    · rfl
  cases acc with
  | none =>
    refine ⟨(one_mul _).symm, fun _ ↦ ?_⟩
    simp only [atStep, accVal, zero_add]
    rw [hn]
    rfl
  | some p =>
    obtain ⟨an, ad⟩ := p
    refine ⟨rfl, fun hne ↦ ?_⟩
    have had : ad ≠ 0 := left_ne_zero_of_mul hne
    have hd : runDen (specDen spec t) run ≠ 0 := right_ne_zero_of_mul hne
    unfold runDen specDen at hd
    simp only [atStep, accVal, runVal, specDen]
    generalize List.foldl (fun z kap ↦ z * (z + kE kap)) (at! (blockVanishing spec t)
      (spec.pairs.getD run.pair default).logRows + kE (spec.pairs.getD run.pair default).z) run.steps = d at hd ⊢
    generalize List.foldl (fun acc kap ↦ acc * kap) (1 : K) run.steps = c
    have hk1 : kE 1 = 1 := map_one ofKHom
    cases an <;> split_ifs with hc <;> simp only [Option.getD_some, Option.getD_none] <;>
      (try rw [hc, hk1]) <;> field_simp

/-- Folding the runs multiplies their denominators and, if nonzero, adds their values. -/
theorem foldl_atStep (spec : VerifierSpec) (t : E) : ∀ (runs : List IndicatorRun) (acc : Option (Option E × E)),
    accDen (runs.foldl (atStep spec t) acc) = accDen acc * (runs.map (runDen (specDen spec t))).prod ∧
      (accDen acc * (runs.map (runDen (specDen spec t))).prod ≠ 0 →
        accVal (runs.foldl (atStep spec t) acc) = accVal acc + (runs.map (runVal (specDen spec t))).sum)
  | [], acc => by simp
  | run :: runs, acc => by
    obtain ⟨h1, h2⟩ := atStep_spec spec t acc run
    obtain ⟨ih1, ih2⟩ := foldl_atStep spec t runs (atStep spec t acc run)
    rw [List.foldl_cons, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    refine ⟨by rw [ih1, h1, mul_assoc], fun hne ↦ ?_⟩
    have hne' : accDen (atStep spec t acc run) * (runs.map (runDen (specDen spec t))).prod ≠ 0 := by
      rwa [h1, mul_assoc]
    rw [ih2 hne', h2 (left_ne_zero_of_mul (by rwa [h1] at hne')), add_assoc]

theorem foldl_atStep_some (spec : VerifierSpec) (t : E) : ∀ (runs : List IndicatorRun) (acc : Option (Option E × E)),
    runs ≠ [] → ∃ q, runs.foldl (atStep spec t) acc = some q
  | [], _, h => absurd rfl h
  | [run], acc, _ => ⟨_, rfl⟩
  | run :: run' :: runs, acc, _ => by
    rw [List.foldl_cons]
    exact foldl_atStep_some spec t (run' :: runs) _ (List.cons_ne_nil _ _)

/-- **A group's entry of `at_t`**: its denominator is the product of its runs' and, when nonzero, its fraction is
the sum of its runs' values. -/
theorem atT_entry (spec : VerifierSpec) (t : E) (runs : List IndicatorRun) (hne : runs ≠ []) :
    ((runs.foldl (atStep spec t) none).getD (none, 1)).2 = (runs.map (runDen (specDen spec t))).prod ∧
      (((runs.foldl (atStep spec t) none).getD (none, 1)).2 ≠ 0 →
        ((runs.foldl (atStep spec t) none).getD (none, 1)).1.getD 1 /
          ((runs.foldl (atStep spec t) none).getD (none, 1)).2 = (runs.map (runVal (specDen spec t))).sum) := by
  obtain ⟨q, hq⟩ := foldl_atStep_some spec t runs none hne
  obtain ⟨h1, h2⟩ := foldl_atStep spec t runs none
  rw [hq] at h1 h2 ⊢
  simp only [accDen, accVal, one_mul, zero_add, Option.getD_some] at h1 h2 ⊢
  exact ⟨h1, fun hd ↦ h2 (h1 ▸ hd)⟩

/-! ## `indicator_runs` -/

/-- A block's `γ` (`indicator_runs`' `gamma_of`): `Ẑ_s(ω_role)` in `K`. -/
def gammaAt (c : Circuit) (s role : Nat) : K :=
  vanishing (point role) (cosetConstants c.logRow (c.logN - c.logRow)) s *
    (List.foldl (fun x1 x2 ↦ x1 * x2) 1 (List.take s (cosetConstants c.logRow (c.logN - c.logRow))))⁻¹

/-- A pair's block key `(first row, log rows)`. -/
def blockKey (c : Circuit) (p : Nat) : Nat × Nat := ((c.pairs.getD p default).firstRow, (c.pairs.getD p default).logRows)

/-- A group's pairs in one block, as `(role, pair)` sorted by role. -/
def blockLeft (c : Circuit) (g : Group) (x : Nat × Nat) : List (Nat × Nat) :=
  (List.map (fun p ↦ ((c.pairs.getD p default).role, p))
    (List.filter (fun p ↦ decide (((c.pairs.getD p default).firstRow, (c.pairs.getD p default).logRows) = (x.1, x.2)))
      g.pairs)).mergeSort fun x y ↦ decide (x.1 ≤ y.1)

/-- A group's blocks, sorted. -/
def groupKeys (c : Circuit) (g : Group) : List (Nat × Nat) :=
  (List.map (fun p ↦ ((c.pairs.getD p default).firstRow, (c.pairs.getD p default).logRows)) g.pairs).eraseDups.mergeSort
    fun x y ↦ decide (x.1 < y.1) || decide (x.1 = y.1) && decide (x.2 ≤ y.2)

/-- `indicatorRuns` splits each group's blocks into coset runs. -/
theorem indicatorRuns_eq (c : Circuit) (gs : List Group) : indicatorRuns c gs = gs.map fun g ↦
    (groupKeys c g).flatMap fun x ↦
      blockRuns (subspaces c.logRow) (gammaAt c x.2) ((blockLeft c g x).length + 1) (blockLeft c g x) := by
  unfold indicatorRuns
  rfl

section Cantor

variable (h : CantorOK)
include h

omit h in
theorem gammaAt_kE (c : Circuit) {s : Nat} (hs : s ≤ c.logN - c.logRow) (role : Nat) :
    kE (gammaAt c s role) = zHat c.logRow s (omega role) := by
  rw [gammaAt, kE_eq_ofKHom, map_mul, map_inv₀, ← kE_eq_ofKHom, ← kE_eq_ofKHom, kE_vanishing _ hs, kE_norm _ hs]
  rfl

/-- `γ(ρ)` is additive under XOR of roles. -/
theorem gammaAt_xor (c : Circuit) {s : Nat} (hs : s ≤ c.logN - c.logRow) (a b : Nat) :
    gammaAt c s (a ^^^ b) = gammaAt c s a + gammaAt c s b := by
  apply (ofKHom : K →+* E).injective
  rw [map_add]
  simp only [← kE_eq_ofKHom']
  rw [gammaAt_kE c hs, gammaAt_kE c hs, gammaAt_kE c hs, omega_xor h, zHat_add]

omit h in
/-- `γ(0)` is `0`. -/
theorem gammaAt_zero (c : Circuit) {s : Nat} (hs : s ≤ c.logN - c.logRow) : gammaAt c s 0 = 0 := by
  apply (ofKHom : K →+* E).injective
  rw [map_zero, ← kE_eq_ofKHom, gammaAt_kE c hs, omega_zero, zHat, zU_zero_arg, zero_div]

omit h in
theorem pairs_getD (c : Circuit) {p : Nat} (hp : p < c.pairs.size) : c.pairs.getD p default = c.pairs[p] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp, Option.getD_some]

omit h in
/-- At rows of 32 or more, the verifier's runs are `indicatorRuns` of the groups. -/
theorem specOf_runs (c : Circuit) (hrel : 5 ≤ c.logRow) :
    (VerifierSpec.of c).runs = indicatorRuns c (groupsOf c) := by
  simp [VerifierSpec.of, VerifierSpec.withFold, hrel]

/-- A pair's denominator split by its block: `d_p = Ẑ_s(t + ω_(firstRow 2^r)) + γ(role)`. -/
theorem specDen_split (c : Circuit) (hm : c.logN ≤ extBasis) (t : E) {p : Nat} (hp : p < c.pairs.size)
    (hshape : PairShape c.logN c.logRow (c.pairs.getD p default).logRows (c.pairs.getD p default).firstRow
      (c.pairs.getD p default).role)
    (hmax : (c.pairs.getD p default).logRows ≤ (VerifierSpec.of c).maxLogRows) :
    specDen (VerifierSpec.of c) t p =
      zHat c.logRow (c.pairs.getD p default).logRows (t + omega ((c.pairs.getD p default).firstRow * 2 ^ c.logRow)) +
        kE (gammaAt c (c.pairs.getD p default).logRows (c.pairs.getD p default).role) := by
  have hsr : (c.pairs.getD p default).logRows ≤ c.logN - c.logRow := by have := hshape.s_le; omega
  rw [gammaAt_kE c hsr]
  rw [pairs_getD c hp] at hshape hmax hsr ⊢
  have e := pairDen_eq h c hm hshape.width t hp hsr hmax
  unfold specDen at!
  rw [e, pairBase, Heap.add_eq_xor_of_dvd (Nat.dvd_mul_left _ _) hshape.role, omega_xor h, ← add_assoc, zHat_add]

omit h in
/-- A group's keys are distinct. -/
theorem groupKeys_nodup (c : Circuit) (g : Group) : (groupKeys c g).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups _)

omit h in
/-- A pair's block key is one of its group's keys. -/
theorem blockKey_mem_groupKeys (c : Circuit) {g : Group} {p : Nat} (hp : p ∈ g.pairs) :
    blockKey c p ∈ groupKeys c g := by
  rw [groupKeys, List.mem_mergeSort, List.mem_eraseDups]
  exact List.mem_map_of_mem hp

omit h in
/-- Each of a group's keys is one of its pairs' block key. -/
theorem exists_of_mem_groupKeys (c : Circuit) {g : Group} {x : Nat × Nat} (hx : x ∈ groupKeys c g) :
    ∃ p ∈ g.pairs, blockKey c p = x := by
  rw [groupKeys, List.mem_mergeSort, List.mem_eraseDups] at hx
  exact List.mem_map.mp hx

omit h in
/-- **A block's entries** are the `(role, p)` of the group's pairs `p` of that block key. -/
theorem mem_blockLeft (c : Circuit) (g : Group) (x e : Nat × Nat) :
    e ∈ blockLeft c g x ↔ ∃ p ∈ g.pairs, blockKey c p = x ∧ e = ((c.pairs.getD p default).role, p) := by
  rw [blockLeft, List.mem_mergeSort, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hp, hk⟩ := List.mem_filter.mp hp
    exact ⟨p, hp, by simpa [blockKey, Prod.ext_iff] using hk, rfl⟩
  · rintro ⟨p, hp, hk, rfl⟩
    exact ⟨p, List.mem_filter.mpr ⟨hp, by simp [← hk, blockKey]⟩, rfl⟩

omit h in
/-- A nonempty group has a run (its first pair's block has one). -/
theorem groupRuns_ne_nil (c : Circuit) {g : Group} (hne : g.pairs ≠ []) :
    ((groupKeys c g).flatMap fun x ↦ blockRuns (subspaces c.logRow) (gammaAt c x.2)
      ((blockLeft c g x).length + 1) (blockLeft c g x)) ≠ [] := by
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hne
  intro h0
  have := List.flatMap_eq_nil_iff.mp h0 _ (blockKey_mem_groupKeys c hp0)
  cases hl : blockLeft c g (blockKey c p0) with
  | nil =>
    have := (mem_blockLeft c g (blockKey c p0) ((c.pairs.getD p0 default).role, p0)).mpr ⟨p0, hp0, rfl, rfl⟩
    rw [hl] at this
    exact List.not_mem_nil this
  | cons e rest =>
    rw [hl, List.length_cons, blockRuns_cons] at this
    exact List.cons_ne_nil _ _ this

omit h in
/-- **A block's roles are distinct** when the group's pairs are distinct and told apart by block key and role. -/
theorem blockLeft_roles_nodup (c : Circuit) {g : Group} (hnd : g.pairs.Nodup)
    (hdist : ∀ p ∈ g.pairs, ∀ q ∈ g.pairs, blockKey c p = blockKey c q →
      (c.pairs.getD p default).role = (c.pairs.getD q default).role → p = q) (x : Nat × Nat) :
    ((blockLeft c g x).map (·.1)).Nodup := by
  rw [blockLeft]
  refine (List.mergeSort_perm _ _).symm.map _ |>.nodup_iff.mp ?_
  rw [List.map_map]
  refine (hnd.filter _).map_on fun p hp q hq hpq ↦ ?_
  have hp' := List.mem_filter.mp hp
  have hq' := List.mem_filter.mp hq
  refine hdist p hp'.1 q hq'.1 ?_ hpq
  have h1 := of_decide_eq_true hp'.2
  have h2 := of_decide_eq_true hq'.2
  exact h1.trans h2.symm

omit h in
/-- A sum over a block's entries is the sum over the group's pairs of that block key. -/
theorem blockLeft_sum (c : Circuit) (g : Group) (x : Nat × Nat) (f : Nat → E) :
    ((blockLeft c g x).map fun e ↦ f e.2).sum = ((g.pairs.filter fun p ↦ decide (blockKey c p = x)).map f).sum := by
  rw [blockLeft, ((List.mergeSort_perm _ _).map _).sum_eq, List.map_map]
  have hf : (List.filter (fun p ↦ decide (((c.pairs.getD p default).firstRow,
      (c.pairs.getD p default).logRows) = (x.1, x.2))) g.pairs) = g.pairs.filter fun p ↦ decide (blockKey c p = x) :=
    List.filter_congr fun p _ ↦ by simp [blockKey, Prod.ext_iff]
  rw [hf]
  exact congrArg List.sum (List.map_congr_left fun p _ ↦ rfl)

/-- **A block's runs sum to its pairs' `1/d_p`**: for a key `x` of a group whose pairs are the circuit's, shaped and
told apart by block and role, if every run's denominator is nonzero then every pair's `d_p` in the block is, and the
runs' values sum to `Σ 1/d_p` over the block (`blockRuns_sum`, `d_p` split by `specDen_split`). -/
theorem blockRuns_sum_of_key (c : Circuit) (hm : c.logN ≤ extBasis) (t : E) {g : Group}
    (hshape : ∀ p ∈ g.pairs, p < c.pairs.size ∧
      PairShape c.logN c.logRow (c.pairs.getD p default).logRows (c.pairs.getD p default).firstRow
        (c.pairs.getD p default).role ∧ (c.pairs.getD p default).logRows ≤ (VerifierSpec.of c).maxLogRows)
    (hdist : ∀ p ∈ g.pairs, ∀ q ∈ g.pairs, blockKey c p = blockKey c q →
      (c.pairs.getD p default).role = (c.pairs.getD q default).role → p = q)
    (hnd : g.pairs.Nodup) {x : Nat × Nat} (hx : x ∈ groupKeys c g)
    (hR : ∀ run ∈ blockRuns (subspaces c.logRow) (gammaAt c x.2) ((blockLeft c g x).length + 1) (blockLeft c g x),
      runDen (specDen (VerifierSpec.of c) t) run ≠ 0) :
    (∀ e ∈ blockLeft c g x, specDen (VerifierSpec.of c) t e.2 ≠ 0) ∧
      ((blockRuns (subspaces c.logRow) (gammaAt c x.2) ((blockLeft c g x).length + 1)
        (blockLeft c g x)).map (runVal (specDen (VerifierSpec.of c) t))).sum =
        ((blockLeft c g x).map fun e ↦ (specDen (VerifierSpec.of c) t e.2)⁻¹).sum := by
  obtain ⟨px, hpx, hkx⟩ := exists_of_mem_groupKeys c hx
  have hsr : x.2 ≤ c.logN - c.logRow := by
    have := (hshape px hpx).2.1.s_le
    rw [← hkx]
    show (c.pairs.getD px default).logRows ≤ _
    omega
  refine blockRuns_sum (subspaces_spec c.logRow) (gammaAt c x.2) (gammaAt_zero c hsr) (gammaAt_xor h c hsr)
    (zHat c.logRow x.2 (t + omega (x.1 * 2 ^ c.logRow))) (specDen (VerifierSpec.of c) t) _ _
    (Nat.lt_succ_self _) (blockLeft_roles_nodup c hnd hdist x) (fun e he ↦ ?_) hR
  obtain ⟨p, hp, hk, rfl⟩ := (mem_blockLeft c g x e).mp he
  obtain ⟨hps, hshp, hmax⟩ := hshape p hp
  rw [specDen_split h c hm t hps hshp hmax]
  have hk' : (c.pairs.getD p default).firstRow = x.1 ∧ (c.pairs.getD p default).logRows = x.2 := by
    rw [← hk]; exact ⟨rfl, rfl⟩
  rw [hk'.1, hk'.2]

/-- **A group's entry of `at_t`** (the block fold, rows of 32 or more): if its denominator is nonzero, every
pair's denominator `d_p` is, and its fraction is `Σ_(p ∈ g) 1/d_p`. Hypotheses on the group, as `Circuit.validate`
gives them: its pairs are pairs of the circuit, of the shape `PairShape`, distinct, and in one block of distinct
roles. -/
theorem atT_group (c : Circuit) (hm : c.logN ≤ extBasis) (hrel : 5 ≤ c.logRow) (scalars : Array E)
    (alpha gamma t : E) {gi : Nat} (hgi : gi < (groupsOf c).length)
    (hshape : ∀ p ∈ (groupsOf c)[gi].pairs, p < c.pairs.size ∧
      PairShape c.logN c.logRow (c.pairs.getD p default).logRows (c.pairs.getD p default).firstRow
        (c.pairs.getD p default).role ∧ (c.pairs.getD p default).logRows ≤ (VerifierSpec.of c).maxLogRows)
    (hdist : ∀ p ∈ (groupsOf c)[gi].pairs, ∀ q ∈ (groupsOf c)[gi].pairs, blockKey c p = blockKey c q →
      (c.pairs.getD p default).role = (c.pairs.getD q default).role → p = q)
    (hnd : (groupsOf c)[gi].pairs.Nodup) (hne : (groupsOf c)[gi].pairs ≠ [])
    (hden : ((atT (VerifierSpec.of c) scalars alpha gamma t).groups.getD gi default).2 ≠ 0) :
    (∀ p ∈ (groupsOf c)[gi].pairs, specDen (VerifierSpec.of c) t p ≠ 0) ∧
      ((atT (VerifierSpec.of c) scalars alpha gamma t).groups.getD gi default).1.getD 1 /
          ((atT (VerifierSpec.of c) scalars alpha gamma t).groups.getD gi default).2 =
        ((groupsOf c)[gi].pairs.map fun p ↦ (specDen (VerifierSpec.of c) t p)⁻¹).sum := by
  have hentry : (atT (VerifierSpec.of c) scalars alpha gamma t).groups.getD gi default =
      (((groupKeys c (groupsOf c)[gi]).flatMap fun x ↦ blockRuns (subspaces c.logRow) (gammaAt c x.2)
        ((blockLeft c (groupsOf c)[gi] x).length + 1) (blockLeft c (groupsOf c)[gi] x)).foldl
          (atStep (VerifierSpec.of c) t) none).getD (none, 1) := by
    rw [atT_groups, specOf_runs c hrel, indicatorRuns_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_map, List.getElem?_eq_getElem hgi]
    rfl
  rw [hentry] at hden ⊢
  generalize (groupsOf c)[gi] = g at hshape hdist hnd hne hden ⊢
  obtain ⟨hprod, hval⟩ := atT_entry (VerifierSpec.of c) t _ (groupRuns_ne_nil c hne)
  have hden' := hden
  rw [hprod] at hden'
  -- each block: its pairs' `d_p` nonzero, its runs summing to their `1/d_p`
  have hblock : ∀ x ∈ groupKeys c g, (∀ e ∈ blockLeft c g x, specDen (VerifierSpec.of c) t e.2 ≠ 0) ∧
      ((blockRuns (subspaces c.logRow) (gammaAt c x.2) ((blockLeft c g x).length + 1)
        (blockLeft c g x)).map (runVal (specDen (VerifierSpec.of c) t))).sum =
        ((g.pairs.filter fun p ↦ decide (blockKey c p = x)).map fun p ↦ (specDen (VerifierSpec.of c) t p)⁻¹).sum := by
    intro x hx
    obtain ⟨h1, h2⟩ := blockRuns_sum_of_key h c hm t hshape hdist hnd hx fun run hr h0 ↦
      hden' (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨run, List.mem_flatMap.mpr ⟨x, hx, hr⟩, h0⟩))
    exact ⟨h1, h2.trans (blockLeft_sum c g x fun p ↦ (specDen (VerifierSpec.of c) t p)⁻¹)⟩
  have hsum : ∀ x ∈ groupKeys c g, ((blockRuns (subspaces c.logRow) (gammaAt c x.2) ((blockLeft c g x).length + 1)
      (blockLeft c g x)).map (runVal (specDen (VerifierSpec.of c) t))).sum =
        ((g.pairs.filter fun p ↦ decide (blockKey c p = x)).map fun p ↦ (specDen (VerifierSpec.of c) t p)⁻¹).sum :=
    fun x hx ↦ (hblock x hx).2
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · exact (hblock (blockKey c p) (blockKey_mem_groupKeys c hp)).1 ((c.pairs.getD p default).role, p)
      ((mem_blockLeft c g _ _).mpr ⟨p, hp, rfl, rfl⟩)
  rw [hval hden, sum_map_flatMap, List.map_congr_left hsum]
  exact sum_by_keys (blockKey c) (fun p ↦ (specDen (VerifierSpec.of c) t p)⁻¹) (groupKeys c g) (groupKeys_nodup c g)
    g.pairs fun p hp ↦ blockKey_mem_groupKeys c hp

end Cantor

/-- info: 'Pi2.Piop.atT_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.atT_group

/-- info: 'Pi2.Piop.blockRuns_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.blockRuns_sum

end Pi2.Piop

end
