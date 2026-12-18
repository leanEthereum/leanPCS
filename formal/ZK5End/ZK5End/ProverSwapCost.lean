-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3, `ProverSwap`): the expected costs of a computation that makes no
-- inverse call, and the chain answers' share of `LeafProgOpen.openCost` with no leaf opened. The costs and the counts
-- are WP-H's (`MerkleHide.expCost`, `card_ys_coord`, `sum_mul_prEvent_le`), generic in the state `S`.
import ZK5End.LeafProgOpen

/-!
# The prover's costs with no leaf opened

`LeafProgOpen.close_run_open` with no leaf opened (`R = ∅`) bounds a computation run with every leaf's chain
programmed against its run with none by its expected `openCost`. For a computation that **makes no inverse call**
(`invCost`: an inverse call costs one, `QueryCostAtMost oa invCost 0`), as mumbai's prover, that cost splits
(`openCost_le`) into

* **`startCost row`**: `1` at a forward call at a leaf's first input `start (row i)` (a first-block hit, a function
  of the rows alone), and
* **`yCost row ys W`**: `1` at a forward call at a later chain input `next k (ys i k) (row i)`, plus the chance that
  the fresh answer is a chain answer (`hidOut`): a function of the chain answers `ys`, which the computation never
  reads.

Averaged over the chain answers with given digests (`ysSet`, any constant weight), `yCost` is at most
`βY = N (L/|S|) + N (L/|S| + 1/F)` a call (**`sum_yCost_le`**), so its expected cost along a computation of `Q`
calls is at most `Q · βY` (`expCost_le_fwd`, the average moved inside by `tsum_expCost`).
-/

open OracleComp OracleSpec Common
open scoped ENNReal

set_option autoImplicit false

namespace V5z.ProverSwap

open MerkleHide V5z.LeafProg

noncomputable section

/-! ### Expected costs -/

section Cost

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type} (impl : QueryImpl spec (StateT σ ProbComp))

/-- **The expected cost of a sum** of costs is the sum of the expected costs. -/
theorem expCost_add (ε₁ ε₂ : ι → σ → ℝ≥0∞) (oa : OracleComp spec α) (s : σ) :
    expCost impl (fun t s ↦ ε₁ t s + ε₂ t s) oa s = expCost impl ε₁ oa s + expCost impl ε₂ oa s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    rw [expCost_query_bind, expCost_query_bind, expCost_query_bind]
    simp_rw [ih, mul_add, ENNReal.tsum_add]
    ring

/-- **The expected cost of an average** of costs is the average of the expected costs. -/
theorem tsum_expCost {Θ : Type} (a : Θ → ℝ≥0∞) (ε : Θ → ι → σ → ℝ≥0∞) (oa : OracleComp spec α) (s : σ) :
    ∑' θ, a θ * expCost impl (ε θ) oa s = expCost impl (fun t s ↦ ∑' θ, a θ * ε θ t s) oa s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    simp only [expCost_query_bind]
    simp_rw [mul_add, ENNReal.tsum_add]
    congr 1
    calc ∑' θ, a θ * ∑' p, Pr{let y ← (impl t).run s}[y = p] * expCost impl (ε θ) (k p.1) p.2
        = ∑' p, Pr{let y ← (impl t).run s}[y = p] * ∑' θ, a θ * expCost impl (ε θ) (k p.1) p.2 := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun p ↦ tsum_congr fun θ ↦ ?_
          ring
      _ = _ := tsum_congr fun p ↦ by rw [ih p.1 p.2]

end Cost

/-! ### Computations with no inverse call -/

section Fwd

variable {S : Type}

/-- **An inverse call costs one**, a forward call or a coin nothing. -/
def invCost : (unifSpec + permutationOracleSpec S).Domain → ℕ
  | .inr (.inverse _) => 1
  | _ => 0

variable {σ α : Type} (impl : QueryImpl (unifSpec + permutationOracleSpec S) (StateT σ ProbComp))

/-- **Costs that agree off the inverse calls** have expected costs in the same order along a computation with no
inverse call. -/
theorem expCost_mono_fwd (ε ε' : (unifSpec + permutationOracleSpec S).Domain → σ → ℝ≥0∞)
    (h : ∀ t s, invCost t = 0 → ε t s ≤ ε' t s) (oa : OracleComp (unifSpec + permutationOracleSpec S) α)
    (hoa : QueryCostAtMost oa invCost 0) (s : σ) : expCost impl ε oa s ≤ expCost impl ε' oa s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hoa
    rw [expCost_query_bind, expCost_query_bind]
    refine add_le_add (h t s (Nat.le_zero.1 hoa.1)) (ENNReal.tsum_le_tsum fun p ↦ ?_)
    gcongr
    exact ih p.1 ((hoa.2 p.1).mono (by omega)) p.2

/-- **A cost at most `w t · β` a call off the inverse calls** has an expected cost at most `Q · β` along a
computation of total weight `Q` with no inverse call. -/
theorem expCost_le_fwd (ε : (unifSpec + permutationOracleSpec S).Domain → σ → ℝ≥0∞)
    (w : (unifSpec + permutationOracleSpec S).Domain → ℕ) (β : ℝ≥0∞)
    (h : ∀ t s, invCost t = 0 → ε t s ≤ w t * β) (oa : OracleComp (unifSpec + permutationOracleSpec S) α)
    (hoa : QueryCostAtMost oa invCost 0) (Q : ℕ) (hQ : QueryCostAtMost oa w Q) (s : σ) :
    expCost impl ε oa s ≤ Q * β := by
  induction oa using OracleComp.inductionOn generalizing s Q with
  | pure a => simp
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hoa hQ
    rw [expCost_query_bind]
    calc ε t s + ∑' p, Pr{let y ← (impl t).run s}[y = p] * expCost impl ε (k p.1) p.2
        ≤ w t * β + ∑' p, Pr{let y ← (impl t).run s}[y = p] * ((Q - w t : ℕ) * β) := by
          refine add_le_add (h t s (Nat.le_zero.1 hoa.1)) (ENNReal.tsum_le_tsum fun p ↦ ?_)
          gcongr
          exact ih p.1 ((hoa.2 p.1).mono (by omega)) (Q - w t) (hQ.2 p.1) p.2
      _ ≤ w t * β + (Q - w t : ℕ) * β := by
          rw [ENNReal.tsum_mul_right]
          exact add_le_add le_rfl (mul_le_of_le_one_left' (tsum_prEvent_eq_one _).le)
      _ = Q * β := by
          rw [← add_mul]
          congr 1
          exact_mod_cast Nat.add_sub_cancel' hQ.1

/-- Any computation has total weight `0` under the zero weight. -/
theorem qca_zero {ι : Type} {spec : OracleSpec.{0, 0} ι} (oa : OracleComp spec α) :
    QueryCostAtMost oa (fun _ ↦ 0) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff]
    exact ⟨le_rfl, fun u ↦ ih u⟩

end Fwd

/-! ### The cost with no leaf opened, split -/

section Split

variable {S Row Dg : Type} {N L : ℕ}

variable [DecidableEq S] [Fintype S] [SampleableType S]

open Classical in
/-- **A first-block hit**: `1` at a forward call at a leaf's first input. -/
def startCost (c : Chain S Row Dg L) (row : Fin N → Row) :
    (unifSpec + permutationOracleSpec S).Domain → PermutationEdges S → ℝ≥0∞
  | .inr (.forward x), _ => if ∃ i, c.start (row i) = x then 1 else 0
  | _, _ => 0

open Classical in
/-- **The chain answers' cost**: `1` at a forward call at a later chain input, plus the chance that the fresh answer
(avoiding the edges `E ++ W`) is a chain answer. -/
def yCost (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (W : PermutationEdges S) :
    (unifSpec + permutationOracleSpec S).Domain → PermutationEdges S → ℝ≥0∞
  | .inr (.forward x), E =>
      (if ∃ i, ∃ k : Fin L, c.next k (ys i k.castSucc) (row i) = x then 1 else 0) +
        Pr{let z ← uniformAvoiding ((E ++ W).map Prod.snd)}[hidOut ys ∅ z]
  | _, _ => 0

theorem openChains_empty (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) :
    openChains c row ys ∅ = [] := by
  simp [openChains]

/-- **`openCost` with no leaf opened is at most the first-block hit plus the chain answers' cost**, off the inverse
calls. -/
theorem openCost_le (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (W : PermutationEdges S)
    (t : (unifSpec + permutationOracleSpec S).Domain) (E : PermutationEdges S) (ht : invCost t = 0) :
    openCost c row ys ∅ W t E ≤ startCost c row t E + yCost c row ys W t E := by
  classical
  rcases t with n | (x | y)
  · simp [openCost]
  · simp only [openCost, startCost, yCost, openChains_empty, List.nil_append]
    rw [← add_assoc]
    refine add_le_add ?_ le_rfl
    by_cases hx : hidIn c row ys ∅ x
    · rw [if_pos hx]
      obtain ⟨i, -, k, hk⟩ := hx
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · have h0 : c.start (row i) = x := by simpa [Chain.inp] using hk
        rw [if_pos (show ∃ i, c.start (row i) = x from ⟨i, h0⟩)]
        exact le_self_add
      · have h1 : c.next k' (ys i k'.castSucc) (row i) = x := by simpa [Chain.inp] using hk
        rw [if_pos (show ∃ i, ∃ k : Fin L, c.next k (ys i k.castSucc) (row i) = x from ⟨i, k', h1⟩)]
        exact le_add_self
    · rw [if_neg hx]
      exact zero_le
  · exact absurd (show (1 : ℕ) = 0 from ht) one_ne_zero

omit [SampleableType S] in
/-- An unopened leaf's answer before the last is free in `S`, its last answer free in the digest's fibre: weighted
by a constant. -/
theorem sum_ys_coord [DecidableEq Dg] [Nonempty S] (c : Chain S Row Dg L) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F) (dg : Fin N → Dg) (yr : Ys N L S)
    (w : ℝ≥0∞) (i : Fin N) (k : Fin (L + 1)) (v : S) :
    ∑ y ∈ ysSet c dg ∅ yr with y i k = v, w ≤
      (if k = Fin.last L then (F : ℝ≥0∞)⁻¹ else (Fintype.card S : ℝ≥0∞)⁻¹) * ∑ y ∈ ysSet c dg ∅ yr, w := by
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  gcongr
  exact card_ys_coord c F hF hfib dg ∅ yr i (Finset.notMem_empty i) k v

/-- **The chain answers' share of a call**, `βY = N (L/|S|) + N (L/|S| + 1/F)`. -/
def betaY (S : Type) [Fintype S] (N L : ℕ) (F : ℕ) : ℝ≥0∞ :=
  N * (L * (Fintype.card S : ℝ≥0∞)⁻¹) + N * (L * (Fintype.card S : ℝ≥0∞)⁻¹ + (F : ℝ≥0∞)⁻¹)

open Classical in
/-- **The chain answers' cost averaged** over the answers with given digests is at most `βY` a call. -/
theorem sum_yCost_le [DecidableEq Dg] (c : Chain S Row Dg L)
    (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F) (row : Fin N → Row) (dg : Fin N → Dg)
    (yr : Ys N L S) (w : ℝ≥0∞) (W : PermutationEdges S) (t : (unifSpec + permutationOracleSpec S).Domain)
    (E : PermutationEdges S) :
    ∑ y ∈ ysSet c dg ∅ yr, w * yCost c row y W t E ≤ pCost t * betaY S N L F * ∑ y ∈ ysSet c dg ∅ yr, w := by
  have : Nonempty S := SampleableType.nonempty S
  set H := ysSet c dg ∅ yr with hH
  rcases t with n | (x | y)
  · simp [yCost]
  · simp only [yCost, pCost, Nat.cast_one, one_mul, betaY]
    rw [add_mul, Finset.sum_congr rfl fun y _ ↦ mul_add w _ _, Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · -- the later chain inputs
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      have hunion := sum_filter_exists_le H (Finset.univ ×ˢ (Finset.univ : Finset (Fin L))) (fun _ ↦ w)
        (fun y ↦ ∃ i, ∃ k : Fin L, c.next k (y i k.castSucc) (row i) = x)
        (fun ik y ↦ c.next ik.2 (y ik.1 ik.2.castSucc) (row ik.1) = x) fun y _ ⟨i, k, hk⟩ ↦
          ⟨(i, k), by simp, hk⟩
      refine hunion.trans ?_
      rw [Finset.sum_product]
      have hik : ∀ (i : Fin N) (k : Fin L),
          ∑ y ∈ H with c.next k (y i k.castSucc) (row i) = x, w ≤ (Fintype.card S : ℝ≥0∞)⁻¹ * ∑ y ∈ H, w := by
        intro i k
        let v : S := if h : ∃ a, c.next k a (row i) = x then h.choose else x
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun _ _ _ ↦ zero_le)
          ((sum_ys_coord c F hF hfib dg yr w i k.castSucc v).trans ?_)
        · rw [Finset.mem_filter] at hy ⊢
          refine ⟨hy.1, ?_⟩
          have h : ∃ a, c.next k a (row i) = x := ⟨_, hy.2⟩
          simp only [v]
          rw [dite_eq_left_of_eq_true (eq_true h)]
          exact hnext k _ (hy.2.trans h.choose_spec.symm)
        · simp only [Fin.castSucc_ne_last, ite_false]
          exact le_rfl
      calc ∑ i : Fin N, ∑ k : Fin L, ∑ y ∈ H with c.next k (y i k.castSucc) (row i) = x, w
          ≤ ∑ _i : Fin N, ∑ _k : Fin L, (Fintype.card S : ℝ≥0∞)⁻¹ * ∑ y ∈ H, w :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hik i k
        _ = N * (L * (Fintype.card S : ℝ≥0∞)⁻¹) * ∑ y ∈ H, w := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    · -- a fresh answer on a chain answer
      refine sum_mul_prEvent_le H (fun _ ↦ w) _ (fun y z ↦ hidOut y ∅ z) _ fun z ↦ ?_
      have hunion := sum_filter_exists_le H (Finset.univ ×ˢ (Finset.univ : Finset (Fin (L + 1)))) (fun _ ↦ w)
        (fun y ↦ hidOut y ∅ z) (fun ik y ↦ y ik.1 ik.2 = z) fun y _ ⟨i, _, k, hk⟩ ↦ ⟨(i, k), by simp, hk⟩
      refine hunion.trans ?_
      rw [Finset.sum_product]
      calc ∑ i : Fin N, ∑ k : Fin (L + 1), ∑ y ∈ H with y i k = z, w
          ≤ ∑ _i : Fin N, ∑ k : Fin (L + 1),
              (if k = Fin.last L then (F : ℝ≥0∞)⁻¹ else (Fintype.card S : ℝ≥0∞)⁻¹) * ∑ y ∈ H, w :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ sum_ys_coord c F hF hfib dg yr w i k z
        _ = N * (L * (Fintype.card S : ℝ≥0∞)⁻¹ + (F : ℝ≥0∞)⁻¹) * ∑ y ∈ H, w := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
              Fin.sum_univ_castSucc]
            simp only [Fin.castSucc_ne_last, ite_false, ite_true, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            ring
  · simp [yCost]

end Split

end

end V5z.ProverSwap

/-- info: 'V5z.ProverSwap.sum_yCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.ProverSwap.sum_yCost_le

/-- info: 'V5z.ProverSwap.expCost_le_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.ProverSwap.expCost_le_fwd
