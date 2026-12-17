-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H).
import MerkleHide.Avg

/-!
# The weight of the unrevealed chains on a reachable set

On a reachable set `HΩ ×ˢ HY` (weights `μΩ ω · c`), the secrets and answers for which a given state is an input of
an unrevealed chain weigh at most `βin = N (p + L/|S|)` of the set (`sum_hidIn_le`), those for which it is an output
at most `βout = N (L/|S| + 1/F)` (`sum_hidOut_le`); so a step of the hybrid costs on average at most
`βin + βout` (`avg_hybCost`).
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace MerkleHide

variable {S Ω DS DQ DA Row Dg : Type} {N L : ℕ}

/-- `n · m ≤ M` with `m ≠ 0` gives `n ≤ M / m` in `ℝ≥0∞`. -/
theorem natCast_le_inv_mul {n m M : ℕ} (hm : m ≠ 0) (h : n * m ≤ M) :
    (n : ℝ≥0∞) ≤ (m : ℝ≥0∞)⁻¹ * M := by
  have hm' : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm
  calc (n : ℝ≥0∞) = (m : ℝ≥0∞)⁻¹ * (m * n) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hm' (ENNReal.natCast_ne_top m), one_mul]
    _ ≤ (m : ℝ≥0∞)⁻¹ * M := by
        gcongr
        exact_mod_cast (mul_comm m n ▸ h)

/-- A weighted sum over a product with a filter, as a sum over the first factor of the second's counts. -/
theorem sum_product_filter {α β : Type} (A : Finset α) (B : Finset β) (μ : α → ℝ≥0∞) (c : ℝ≥0∞)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ θ ∈ A ×ˢ B with P θ.1 θ.2, μ θ.1 * c = ∑ a ∈ A, μ a * (c * (B.filter (P a)).card) := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

theorem sum_product_const {α β : Type} (A : Finset α) (B : Finset β) (μ : α → ℝ≥0∞) (c : ℝ≥0∞) :
    ∑ θ ∈ A ×ˢ B, μ θ.1 * c = ∑ a ∈ A, μ a * (c * B.card) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

variable [DecidableEq S] [Fintype S] [DecidableEq Dg]

/-- The answers with given digests and given revealed answers. -/
def ysSet (c : Chain S Row Dg L) (dg : Fin N → Dg) (R : Finset (Fin N)) (yr : Ys N L S) : Finset (Ys N L S) :=
  Finset.univ.filter fun ys : Ys N L S ↦ c.digests ys = dg ∧ ∀ i ∈ R, ys i = yr i

/-- **An unrevealed leaf's answer before the last is free in `S`, its last answer free in the digest's fibre.** -/
theorem card_ys_coord [Nonempty S] (c : Chain S Row Dg L) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F) (dg : Fin N → Dg) (R : Finset (Fin N))
    (yr : Ys N L S) (i : Fin N) (hi : i ∉ R) (k : Fin (L + 1)) (v : S) :
    (((ysSet c dg R yr).filter fun ys ↦ ys i k = v).card : ℝ≥0∞) ≤
      (if k = Fin.last L then (F : ℝ≥0∞)⁻¹ else (Fintype.card S : ℝ≥0∞)⁻¹) * (ysSet c dg R yr).card := by
  have hdig : ∀ ys a, (k ≠ Fin.last L ∨ c.out a = dg i) → c.digests ys = dg →
      c.digests (setY ys i k a) = dg := by
    intro ys a ha hys
    funext j
    by_cases hj : j = i
    · subst hj
      rcases ha with ha | ha
      · rw [Chain.digests, setY_ne' ys j k a _ (Ne.symm ha)]
        exact congrFun hys j
      · rw [← ha, Chain.digests]
        by_cases hk : k = Fin.last L
        · subst hk; rw [setY_get]
        · rw [setY_ne' ys j k a _ (Ne.symm hk)]
          exact (congrFun hys j).trans ha.symm |>.trans (by rw [ha])
    · rw [Chain.digests, setY_ne ys i k a j hj]
      exact congrFun hys j
  have hrev : ∀ ys a, (∀ j ∈ R, ys j = yr j) → ∀ j ∈ R, setY ys i k a j = yr j := fun ys a h j hj ↦ by
    rw [setY_ne ys i k a j (fun h ↦ hi (h ▸ hj))]; exact h j hj
  split_ifs with hk
  · subst hk
    refine natCast_le_inv_mul hF.ne' ?_
    rw [← hfib (dg i)]
    refine card_fiber_mul_le _ (fun ys ↦ ys i (Fin.last L)) (fun ys a ↦ setY ys i (Fin.last L) a) _ ?_ ?_
      (fun ys a ↦ setY_get ys i _ a) (fun ys a ↦ setY_set ys i _ a) v
    · intro ys hys
      simp only [ysSet, Finset.mem_filter, Finset.mem_univ, true_and] at hys ⊢
      exact (congrFun hys.1 i)
    · intro ys hys a ha
      simp only [ysSet, Finset.mem_filter, Finset.mem_univ, true_and] at hys ha ⊢
      exact ⟨hdig ys a (Or.inr ha) hys.1, hrev ys a hys.2⟩
  · refine natCast_le_inv_mul Fintype.card_ne_zero ?_
    rw [← Finset.card_univ]
    refine card_fiber_mul_le _ (fun ys ↦ ys i k) (fun ys a ↦ setY ys i k a) _ (fun _ _ ↦ Finset.mem_univ _) ?_
      (fun ys a ↦ setY_get ys i _ a) (fun ys a ↦ setY_set ys i _ a) v
    intro ys hys a _
    simp only [ysSet, Finset.mem_filter, Finset.mem_univ, true_and] at hys ⊢
    exact ⟨hdig ys a (Or.inl hk) hys.1, hrev ys a hys.2⟩

/-- **A union bound** for a weighted sum over a filter by an existential. -/
theorem sum_filter_exists_le {θT ι : Type} (H : Finset θT) (J : Finset ι) (f : θT → ℝ≥0∞) (P : θT → Prop)
    (Q : ι → θT → Prop) [DecidablePred P] [∀ j, DecidablePred (Q j)] (h : ∀ θ ∈ H, P θ → ∃ j ∈ J, Q j θ) :
    ∑ θ ∈ H with P θ, f θ ≤ ∑ j ∈ J, ∑ θ ∈ H with Q j θ, f θ := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun θ hθ ↦ ?_
  split_ifs with hP
  · obtain ⟨j, hj, hQ⟩ := h θ hθ hP
    refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ if Q j θ then f θ else 0) (fun _ _ ↦ zero_le) hj)
    simp [hQ]
  · exact zero_le

variable [Nonempty S]

/-- **The weight on which an unrevealed leaf's answer `k` takes a value** (a function of the secret): at most a
`1/|S|` share, `1/F` for the last answer. -/
theorem sum_coord_le (c : Chain S Row Dg L) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F) (μΩ : Ω → ℝ≥0∞) (w : ℝ≥0∞)
    (HΩ : Finset Ω) (dg : Fin N → Dg) (R : Finset (Fin N)) (yr : Ys N L S) (i : Fin N) (hi : i ∉ R)
    (k : Fin (L + 1)) (v : Ω → S) :
    ∑ θ ∈ HΩ ×ˢ ysSet c dg R yr with θ.2 i k = v θ.1, μΩ θ.1 * w ≤
      (if k = Fin.last L then (F : ℝ≥0∞)⁻¹ else (Fintype.card S : ℝ≥0∞)⁻¹) *
        ∑ θ ∈ HΩ ×ˢ ysSet c dg R yr, μΩ θ.1 * w := by
  rw [sum_product_filter HΩ (ysSet c dg R yr) μΩ w fun ω ys ↦ ys i k = v ω, sum_product_const, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  calc μΩ ω * (w * ((ysSet c dg R yr).filter fun ys ↦ ys i k = v ω).card)
      ≤ μΩ ω * (w * ((if k = Fin.last L then (F : ℝ≥0∞)⁻¹ else (Fintype.card S : ℝ≥0∞)⁻¹) *
          (ysSet c dg R yr).card)) := by
        gcongr
        exact card_ys_coord c F hF hfib dg R yr i hi k (v ω)
    _ = _ := by ring

variable [DecidableEq DA] [DecidableEq DS]

open Classical in
/-- **The weight on which a state is an input of an unrevealed chain**: at most `N (p + L/|S|)`. -/
theorem sum_hidIn_le (X : Setup S Ω DS DQ DA Row Dg N L) {μΩ : Ω → ℝ≥0∞} {p : ℝ≥0∞} (HF : HistFamily X μΩ p)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ X.chain.out y = d).card = F) (w : ℝ≥0∞)
    (HΩ : Finset Ω) (ds : DS) (hH : HF.Hist HΩ ds) (dg : Fin N → Dg) (yr : Ys N L S) (x : S) :
    ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed ds) yr with
        hidIn X.chain (X.row θ.1) θ.2 (X.data.revealed ds) x, μΩ θ.1 * w ≤
      N * (p + L * (Fintype.card S : ℝ≥0∞)⁻¹) *
        ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed ds) yr, μΩ θ.1 * w := by
  classical
  set R := X.data.revealed ds
  set H := HΩ ×ˢ ysSet X.chain dg R yr
  have hunion := sum_filter_exists_le H (Finset.univ.filter (· ∉ R) ×ˢ (Finset.univ : Finset (Fin (L + 1))))
    (fun θ ↦ μΩ θ.1 * w) (fun θ ↦ hidIn X.chain (X.row θ.1) θ.2 R x)
    (fun ik θ ↦ X.chain.inp (X.row θ.1 ik.1) (θ.2 ik.1) ik.2 = x) fun θ _ ⟨i, hi, k, hk⟩ ↦
      ⟨(i, k), by simpa using hi, hk⟩
  refine hunion.trans ?_
  rw [Finset.sum_product]
  have hik : ∀ i ∉ R, ∀ k : Fin (L + 1),
      ∑ θ ∈ H with X.chain.inp (X.row θ.1 i) (θ.2 i) k = x, μΩ θ.1 * w ≤
        (Fin.cases p (fun _ ↦ (Fintype.card S : ℝ≥0∞)⁻¹) k : ℝ≥0∞) * ∑ θ ∈ H, μΩ θ.1 * w := by
    intro i hi k
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · have heq : (H.filter fun θ ↦ X.chain.inp (X.row θ.1 i) (θ.2 i) 0 = x) =
          (HΩ.filter fun ω ↦ X.chain.start (X.row ω i) = x) ×ˢ ysSet X.chain dg R yr := by
        ext θ
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
      rw [heq, sum_product_const, sum_product_const, ← Finset.sum_mul, ← Finset.sum_mul, Fin.cases_zero]
      calc (∑ ω ∈ HΩ with X.chain.start (X.row ω i) = x, μΩ ω) * (w * (ysSet X.chain dg R yr).card)
          ≤ (p * ∑ ω ∈ HΩ, μΩ ω) * (w * (ysSet X.chain dg R yr).card) :=
            mul_le_mul_of_nonneg_right (HF.unpred HΩ ds hH i hi x) zero_le
        _ = _ := mul_assoc _ _ _
    · let v : Ω → S := fun ω ↦
        if h : ∃ y, X.chain.next k' y (X.row ω i) = x then h.choose else x
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun θ hθ ↦ ?_) fun _ _ _ ↦ zero_le)
        ((sum_coord_le X.chain F hF hfib μΩ w HΩ dg R yr i hi k'.castSucc v).trans ?_)
      · rw [Finset.mem_filter] at hθ ⊢
        have h2 : X.chain.next k' (θ.2 i k'.castSucc) (X.row θ.1 i) = x := hθ.2
        refine ⟨hθ.1, ?_⟩
        have h : ∃ y, X.chain.next k' y (X.row θ.1 i) = x := ⟨_, h2⟩
        simp only [v]
        rw [dite_eq_left_of_eq_true (eq_true h)]
        exact hnext k' _ (h2.trans h.choose_spec.symm)
      · simp only [Fin.castSucc_ne_last, ite_false, Fin.cases_succ, H, le_refl]
  calc ∑ i ∈ Finset.univ.filter (· ∉ R), ∑ k : Fin (L + 1),
        ∑ θ ∈ H with X.chain.inp (X.row θ.1 i) (θ.2 i) k = x, μΩ θ.1 * w
      ≤ ∑ _i ∈ Finset.univ.filter (· ∉ R), (p + L * (Fintype.card S : ℝ≥0∞)⁻¹) * ∑ θ ∈ H, μΩ θ.1 * w := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        refine (Finset.sum_le_sum fun k _ ↦ hik i (by simpa using hi) k).trans (le_of_eq ?_)
        rw [← Finset.sum_mul, Fin.sum_univ_succ]
        simp
    _ ≤ ∑ _i : Fin N, (p + L * (Fintype.card S : ℝ≥0∞)⁻¹) * ∑ θ ∈ H, μΩ θ.1 * w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le
    _ = N * (p + L * (Fintype.card S : ℝ≥0∞)⁻¹) * ∑ θ ∈ H, μΩ θ.1 * w := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

open Classical in
/-- **The weight on which a state is an output of an unrevealed chain**: at most `N (L/|S| + 1/F)`. -/
theorem sum_hidOut_le (c : Chain S Row Dg L) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F) (μΩ : Ω → ℝ≥0∞) (w : ℝ≥0∞)
    (HΩ : Finset Ω) (dg : Fin N → Dg) (R : Finset (Fin N)) (yr : Ys N L S) (z : S) :
    ∑ θ ∈ HΩ ×ˢ ysSet c dg R yr with hidOut θ.2 R z, μΩ θ.1 * w ≤
      N * (L * (Fintype.card S : ℝ≥0∞)⁻¹ + (F : ℝ≥0∞)⁻¹) * ∑ θ ∈ HΩ ×ˢ ysSet c dg R yr, μΩ θ.1 * w := by
  classical
  set H := HΩ ×ˢ ysSet c dg R yr
  have hunion := sum_filter_exists_le H (Finset.univ.filter (· ∉ R) ×ˢ (Finset.univ : Finset (Fin (L + 1))))
    (fun θ ↦ μΩ θ.1 * w) (fun θ ↦ hidOut θ.2 R z)
    (fun ik θ ↦ θ.2 ik.1 ik.2 = z) fun θ _ ⟨i, hi, k, hk⟩ ↦ ⟨(i, k), by simpa using hi, hk⟩
  refine hunion.trans ?_
  rw [Finset.sum_product]
  calc ∑ i ∈ Finset.univ.filter (· ∉ R), ∑ k : Fin (L + 1), ∑ θ ∈ H with θ.2 i k = z, μΩ θ.1 * w
      ≤ ∑ _i ∈ Finset.univ.filter (· ∉ R),
          (L * (Fintype.card S : ℝ≥0∞)⁻¹ + (F : ℝ≥0∞)⁻¹) * ∑ θ ∈ H, μΩ θ.1 * w := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        refine (Finset.sum_le_sum fun k _ ↦
          sum_coord_le c F hF hfib μΩ w HΩ dg R yr i (by simpa using hi) k fun _ ↦ z).trans (le_of_eq ?_)
        rw [← Finset.sum_mul, Fin.sum_univ_castSucc]
        simp [Fin.castSucc_ne_last, H]
    _ ≤ ∑ _i : Fin N, (L * (Fintype.card S : ℝ≥0∞)⁻¹ + (F : ℝ≥0∞)⁻¹) * ∑ θ ∈ H, μΩ θ.1 * w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le
    _ = N * (L * (Fintype.card S : ℝ≥0∞)⁻¹ + (F : ℝ≥0∞)⁻¹) * ∑ θ ∈ H, μΩ θ.1 * w := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end MerkleHide
