-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E; `docs/ZK_PLAIN_WHIR.md` §3 "The bad set", §9.3).
import ZkAlg.Novel

/-!
# The separations behind (N1), (N3), (N4), (N5): conditions on single coordinates

`ZK_PLAIN_WHIR.md` §3 reduces each rank condition of Lemma 3 (and Lemma 6) to Lemma 4 (b) (`ZkAlg.Separated`,
`ZkAlg.linearIndependent_cubeEq`), under conditions on single coordinates of the coins. Here those conditions, as
`InK` (a coordinate in `K`) and `Conj` (a coordinate a conjugate of another), and the separations they give:

* `separates_of_hit`: a product separates a point when each factor is nonzero there and every other point meets
  some factor (a hitting set);
* `separated_linePts` (**(N3), (N5)**): the points `R_j = (α_{<j}, c_{≥j})`, `j < D`, and the conjugates
  `φ^t(α)` (`α = R_D`) of `E^D`, `D ≥ 4`, are separated when every `α_b ∉ K` and `α_b` is no conjugate of `c_b`;
* `separated_of_distinct`, `separated_conjPts` (**(N4)**'s high bits): `N` points pairwise distinct at `N − 1`
  coordinates are separated; the `3m` conjugates of `m` points are, at coordinates where each point is outside
  `K` and no conjugate of another;
* `groups_span` (Lemma 6's dense groups `0–3`): `eq(α_{2..6}, g)` for `g < 4` span `E` over `K` when `α_2, α_3 ∉ K`
  and `α_4, α_5, α_6 ≠ 1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MaskBad

open ZkAlg V5zCore Finset

/-! ## A hitting set separates -/

theorem separates_of_hit {F : Type*} [Field F] {ι : Type*} {m : ℕ} (P : ι → Fin m → F) (i : ι)
    (B : Finset (Fin m)) (κ : Fin m → F) (h1 : ∀ b ∈ B, P i b ≠ κ b)
    (h2 : ∀ j, j ≠ i → ∃ b ∈ B, P j b = κ b) : Separates P i B κ :=
  ⟨Finset.prod_ne_zero_iff.2 fun b hb ↦ sub_ne_zero.2 (h1 b hb), fun j hj ↦
    let ⟨_, hb, he⟩ := h2 j hj
    Finset.prod_eq_zero hb (sub_eq_zero.2 he)⟩

/-- **Points pairwise distinct at `N − 1` coordinates are separated** (one coordinate for each other point). -/
theorem separated_of_distinct {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (P : ι → Fin m → F) (C : Finset (Fin m)) (hC : Fintype.card ι ≤ C.card + 1)
    (hd : ∀ b ∈ C, ∀ i j, i ≠ j → P i b ≠ P j b) : Separated P := by
  classical
  intro i
  have hcard : Fintype.card {j // j ≠ i} ≤ Fintype.card C := by
    have := Fintype.card_subtype_lt (p := fun j : ι ↦ j ≠ i) (x := i) (by simp)
    rw [Fintype.card_coe]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨C, fun b ↦ if h : ∃ j, (g j).1 = b then P (Classical.choose h).1 b else P i b + 1,
    separates_of_hit P i C _ (fun b _ ↦ ?_) (fun j hj ↦ ?_)⟩
  · by_cases h : ∃ j, (g j).1 = b
    · simp only [h, ↓reduceDIte]
      have hb : b ∈ C := by rw [← Classical.choose_spec h]; exact (g _).2
      exact hd b hb i _ (Classical.choose h).2.symm
    · simp only [h, ↓reduceDIte]
      intro he
      have := congrArg (· - P i b) he
      simp at this
  · refine ⟨(g ⟨j, hj⟩).1, (g ⟨j, hj⟩).2, ?_⟩
    have h : ∃ j', (g j').1 = (g ⟨j, hj⟩).1 := ⟨_, rfl⟩
    simp only [h, ↓reduceDIte]
    have : Classical.choose h = ⟨j, hj⟩ := g.injective (Subtype.ext (Classical.choose_spec h))
    rw [this]

/-! ## Coordinates in `K`, conjugate coordinates -/

variable (K : Type*) {E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E] [CubicOver K E]

/-- **`x ∈ K`.** -/
def InK (x : E) : Prop := x ∈ Set.range (algebraMap K E)

/-- **`x` is a conjugate of `y`**: `x = φ^t(y)` for some `t < 3`. -/
def Conj (x y : E) : Prop := ∃ t : Fin 3, x = (frob K E)^[t] y

variable {K}

theorem frob_iter_mul_three (s : ℕ) (x : E) : (frob K E)^[3 * s] x = x := by
  rw [Function.iterate_mul]
  have : (frob K E)^[3] = id := funext fun y ↦ frob_iter_three (K := K) y
  rw [this, Function.iterate_id, id]

theorem iter_eq_aux {x y : E} {s s' : ℕ} (h : (frob K E)^[s] x = (frob K E)^[s'] y) :
    x = (frob K E)^[(s' + 2 * s) % 3] y := by
  have h2 := congrArg ((frob K E)^[2 * s]) h
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show 2 * s + s = 3 * s by ring, frob_iter_mul_three, show 2 * s + s' = s' + 2 * s by ring] at h2
  rw [h2]
  exact (frob_iter_mod_three _ _).symm

/-- `φ^s x = φ^{s'} y` makes `x` a conjugate of `y`. -/
theorem conj_of_iter_eq {x y : E} {s s' : ℕ} (h : (frob K E)^[s] x = (frob K E)^[s'] y) : Conj K x y :=
  ⟨⟨(s' + 2 * s) % 3, Nat.mod_lt _ (by norm_num)⟩, iter_eq_aux h⟩

theorem iter_ne_iter_of_not_conj {x y : E} (h : ¬ Conj K x y) (s s' : ℕ) :
    (frob K E)^[s] x ≠ (frob K E)^[s'] y := fun he ↦ h (conj_of_iter_eq he)

theorem frob_ne_self_of_not_inK {x : E} (hx : ¬ InK K x) : frob K E x ≠ x := frob_ne_self_of_notMem hx

/-- Off `K`, `φ^s x = φ^{s'} x` only for `s ≡ s' (mod 3)`. -/
theorem iter_eq_iter_of_not_inK {x : E} (hx : ¬ InK K x) {s s' : ℕ}
    (h : (frob K E)^[s] x = (frob K E)^[s'] x) : s % 3 = s' % 3 := by
  have ht' : x = (frob K E)^[(s' + 2 * s) % 3] x := iter_eq_aux h
  -- the exponent is `0`
  have h0 : (s' + 2 * s) % 3 = 0 := by
    by_contra hne
    have hlt : (s' + 2 * s) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hk : (s' + 2 * s) % 3
    · exact hne rfl
    · exact frob_ne_self_of_notMem hx ht'.symm
    · exact frob_frob_ne_self_of_notMem hx ht'.symm
  omega

/-! ## (N3), (N5): the line points -/

noncomputable section Line

variable {D : ℕ}

/-- **`R_j = (α_{<j}, c_{≥j})`**: where the claim's line `j` (coordinate `j` free) meets line `j + 1`. -/
def linePt (c α : Fin D → E) (j : ℕ) : Fin D → E := fun b ↦ if b.val < j then α b else c b

variable (K) in
/-- **The points of (N3), (N5)**: `R_0 … R_{D−1}` and the conjugates `φ^t(α)` (`α = R_D`). -/
def linePts (c α : Fin D → E) : Fin D ⊕ Fin 3 → Fin D → E
  | .inl j => linePt c α j
  | .inr t => fun b ↦ (frob K E)^[t] (α b)

/-- The two coordinates of `R_j`'s product that kill `φ(α)` and `φ²(α)`, away from `j − 1` and `j`. -/
def kill1 (j : ℕ) : ℕ := if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 3 else 0

def kill2 (j : ℕ) : ℕ := if j = 0 then 2 else if j = 1 then 3 else if j = 2 then 0 else 1

theorem kill_facts (j : ℕ) :
    kill1 j < 4 ∧ kill2 j < 4 ∧ kill1 j ≠ kill2 j ∧ kill1 j ≠ j ∧ kill2 j ≠ j ∧ kill1 j + 1 ≠ j ∧
      kill2 j + 1 ≠ j := by
  unfold kill1 kill2
  rcases Nat.lt_or_ge j 3 with h | h
  · interval_cases j <;> simp
  · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, ite_false]; omega

/-- **(N3), (N5) by Lemma 4 (b)**: the points `R_0 … R_{D−1}, α, φ(α), φ²(α)` of `E^D` (`D ≥ 4`) are separated
when every `α_b ∉ K` and no `α_b` is a conjugate of `c_b`. -/
theorem separated_linePts (hD : 4 ≤ D) (c α : Fin D → E) (hα : ∀ b, ¬ InK K (α b))
    (hc : ∀ b, ¬ Conj K (α b) (c b)) : Separated (linePts K c α) := by
  classical
  have hne : ∀ b s s', (frob K E)^[s] (α b) ≠ (frob K E)^[s'] (c b) := fun b ↦ iter_ne_iter_of_not_conj (hc b)
  rintro (j | s)
  · -- `R_j`: coordinates `j − 1` (kills `R_{<j}`), `j` (kills `R_{>j}` and `α`), `kill1 j`, `kill2 j`
    obtain ⟨h1l, h2l, h12, h1j, h2j, h1j', h2j'⟩ := kill_facts j.val
    refine ⟨univ.filter fun b : Fin D ↦ b.val = j.val ∨ b.val + 1 = j.val ∨ b.val = kill1 j.val ∨
        b.val = kill2 j.val,
      fun b ↦ if b.val = j.val then α b else if b.val + 1 = j.val then c b else
        if b.val = kill1 j.val then (frob K E)^[1] (α b) else (frob K E)^[2] (α b),
      separates_of_hit _ _ _ _ (fun b hb ↦ ?_) (fun i hi ↦ ?_)⟩
    · simp only [mem_filter, mem_univ, true_and] at hb
      simp only [linePts, linePt]
      rcases hb with hb | hb | hb | hb
      · simp only [hb, lt_irrefl, ite_false, ite_true]
        exact fun h ↦ hne b 0 0 h.symm
      · simp only [show b.val < j.val by omega, show b.val ≠ j.val by omega, hb, ite_true, ite_false]
        exact hne b 0 0
      · have hbj : b.val ≠ j.val := by omega
        have hbj' : b.val + 1 ≠ j.val := by omega
        simp only [hbj, hbj', hb, ite_true, ite_false]
        split_ifs
        · exact frob_ne_self_of_notMem (hα b) ∘ Eq.symm
        · exact fun h ↦ hne b 1 0 h.symm
      · have hbj : b.val ≠ j.val := by omega
        have hbj' : b.val + 1 ≠ j.val := by omega
        have hb1 : b.val ≠ kill1 j.val := by omega
        simp only [hbj, hbj', hb1, ite_false]
        split_ifs
        · exact fun h ↦ frob_frob_ne_self_of_notMem (hα b) h.symm
        · exact fun h ↦ hne b 2 0 h.symm
    · rcases i with j' | t
      · have hjj : j' ≠ j := fun h ↦ hi (by rw [h])
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with hlt | hgt
        · -- `j' < j`: coordinate `j − 1`
          refine ⟨⟨j.val - 1, by omega⟩, by simp only [mem_filter, mem_univ, true_and]; omega, ?_⟩
          simp only [linePts, linePt, show ¬ (j.val - 1 < j'.val) by omega,
            show j.val - 1 ≠ j.val by omega, show j.val - 1 + 1 = j.val by omega, ite_true, ite_false]
        · refine ⟨j, by simp, ?_⟩
          simp only [linePts, linePt, hgt, ite_true]
      · fin_cases t
        · refine ⟨j, by simp, ?_⟩
          simp [linePts]
        · refine ⟨⟨kill1 j.val, by omega⟩, by simp, ?_⟩
          simp [linePts, h1j, h1j']
        · refine ⟨⟨kill2 j.val, by omega⟩, by simp, ?_⟩
          simp [linePts, h2j, h2j', h12.symm]
  · -- `φ^s(α)`: coordinates `D − 1` (kills every `R_j`), `0`, `1` (kill the other conjugates)
    refine ⟨univ.filter fun b : Fin D ↦ b.val = D - 1 ∨ b.val = 0 ∨ b.val = 1,
      fun b ↦ if b.val = D - 1 then c b else if b.val = 0 then (frob K E)^[s + 1] (α b) else
        (frob K E)^[s + 2] (α b),
      separates_of_hit _ _ _ _ (fun b hb ↦ ?_) (fun i hi ↦ ?_)⟩
    · simp only [mem_filter, mem_univ, true_and] at hb
      simp only [linePts]
      rcases hb with hb | hb | hb
      · simp only [hb, ite_true]; exact hne b s 0
      · simp only [hb, show (0 : ℕ) ≠ D - 1 by omega, ite_true, ite_false]
        exact frob_iter_ne_succ (hα b) s
      · simp only [hb, show (1 : ℕ) ≠ D - 1 by omega, show (1 : ℕ) ≠ 0 by omega, ite_false]
        exact frob_iter_ne_succ_succ (hα b) s
    · rcases i with j | t
      · refine ⟨⟨D - 1, by omega⟩, by simp, ?_⟩
        simp only [linePts, linePt, show ¬ (D - 1 < j.val) by omega, ite_true, ite_false]
      · have hts : t ≠ s := fun h ↦ hi (by rw [h])
        have hst : (s.val + 1) % 3 = t.val ∨ (s.val + 2) % 3 = t.val := by
          have := s.isLt; have := t.isLt
          have : t.val ≠ s.val := fun h ↦ hts (Fin.ext h)
          omega
        rcases hst with h | h
        · refine ⟨⟨0, by omega⟩, by simp, ?_⟩
          simp only [linePts, show (0 : ℕ) ≠ D - 1 by omega, ite_true, ite_false]
          rw [← h, frob_iter_mod_three]
        · refine ⟨⟨1, by omega⟩, by simp, ?_⟩
          simp only [linePts, show (1 : ℕ) ≠ D - 1 by omega, show (1 : ℕ) ≠ 0 by omega, ite_false]
          rw [← h, frob_iter_mod_three]

/-- (N3), (N5) as Lemma 4 (b)'s conclusion: the points' `eq` vectors are independent over `E`. -/
theorem linearIndependent_linePts (hD : 4 ≤ D) (c α : Fin D → E) (hα : ∀ b, ¬ InK K (α b))
    (hc : ∀ b, ¬ Conj K (α b) (c b)) : LinearIndependent E (fun i ↦ cubeEq (linePts K c α i)) :=
  linearIndependent_cubeEq (separated_linePts hD c α hα hc)

end Line

/-! ## (N4)'s high bits: the conjugates of `m` points -/

/-- **(N4)'s high bits by Lemma 4 (b)**: the `3m` conjugates `φ^t(z_k)` are separated at `3m − 1` coordinates
where every `z_k` is outside `K` and no `z_k` is a conjugate of another. -/
theorem separated_conjPts {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ} (z : κ → Fin s → E)
    (C : Finset (Fin s)) (hC : 3 * Fintype.card κ ≤ C.card + 1) (hK : ∀ b ∈ C, ∀ k, ¬ InK K (z k b))
    (hd : ∀ b ∈ C, ∀ k k', k ≠ k' → ¬ Conj K (z k b) (z k' b)) :
    Separated (fun q : κ × Fin 3 ↦ fun b ↦ (frob K E)^[q.2] (z q.1 b)) := by
  refine separated_of_distinct _ C (by rw [Fintype.card_prod, Fintype.card_fin]; omega) ?_
  rintro b hb ⟨k, t⟩ ⟨k', t'⟩ hne he
  by_cases hk : k = k'
  · subst hk
    have := iter_eq_iter_of_not_inK (hK b hb k) he
    simp only at this
    have ht : t = t' := Fin.ext (by have := t.isLt; have := t'.isLt; omega)
    exact hne (by rw [ht])
  · exact iter_ne_iter_of_not_conj (hd b hb k k' hk) t t' he

/-! ## Lemma 6's dense groups `0–3` -/

/-- **The four groups `0–3` span `E` over `K`**: `eq((p, q), (x, 0))` for `x ∈ {0,1}²`, with `p`'s two coordinates
outside `K` and every `q_b ≠ 1` (the factor `Π_b (1 − q_b)` nonzero). -/
theorem groups_span {s : ℕ} (p : Fin 2 → E) (q : Fin s → E) (hp : ∀ b, ¬ InK K (p b)) (hq : ∀ b, q b ≠ 1) :
    Function.Surjective (fun V : (Fin 2 → Bool) → K ↦
      ∑ x, algebraMap K E (V x) * cubeEq (Fin.append p q) (Fin.append x (fun _ ↦ false))) := by
  have hC : cubeEq q (fun _ ↦ false) ≠ 0 := by
    unfold cubeEq
    exact Finset.prod_ne_zero_iff.2 fun b _ ↦ by simpa [sub_eq_zero] using (hq b).symm
  have hs := mleK_surjective_of_two (K := K) p (show (0 : Fin 2) ≠ 1 by decide) (hp 0) (hp 1)
  intro e
  obtain ⟨V, hV⟩ := hs (e / cubeEq q (fun _ ↦ false))
  refine ⟨V, ?_⟩
  simp only at hV ⊢
  simp_rw [cubeEq_append, ← mul_assoc, ← Finset.sum_mul]
  rw [show (∑ x, algebraMap K E (V x) * cubeEq p x) = mleK V p from rfl, hV, div_mul_cancel₀ _ hC]

end MaskBad
