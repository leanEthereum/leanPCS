-- New here: the algebra of Flock's honest rounds (the zerocheck's and the lincheck's).
module

public import Pi1.Complete.Core.Flock.Run
public import Pi1.Flock.Uni.Transcription
public import Spec.Pi1.Prover.Flock

/-!
# The rounds' algebra

The honest prover's round messages (`Spec.Pi1.FlockProver.roundMessage`, `topMessage`) and folds (`foldLow`,
`foldTop`) against the sums they stand for:

* **the zerocheck** (`zcSum r a b c = Σ_x eq(r, x) (a(x) b(x) + c(x))`, the low variable first): the message's
  `G(0)`, `G(1)`, `G_∞` split the sum (`zcSum_cons`), and the sum of the folded tables at `χ` is
  `G(0) + (G(0) + G(1) + G_∞) χ + G_∞ χ²` (`zcSum_fold`);
* **the lincheck** (`linSum u v = Σ_i u(i) v(i)`, the top variable first): likewise (`linSum_split`,
  `linSum_fold`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Finset UniSound

theorem h2 : (2 : E) = 0 := FlockSound.Uni.two_eq_zero_E

/-! ## `eqTable` is `eq_kernel` -/

theorem eqTable_eq (point : List E) : eqTable point = UniStatement.eqKernel point := by
  unfold eqTable UniStatement.eqKernel
  congr 1
  funext out r
  congr 1
  exact Array.map_congr_left fun v _ ↦ by ring

theorem eqTable_getD (point : List E) {i : ℕ} (hi : i < 2 ^ point.length) :
    (eqTable point).getD i 0 = cubeEq point point.length i := by
  rw [eqTable_eq]; exact FlockSound.Uni.eqKernel_getD point hi

theorem eqTable_size (point : List E) : (eqTable point).size = 2 ^ point.length := by
  rw [eqTable_eq]; exact FlockSound.Uni.eqKernel_size point

/-! ## The zerocheck -/

/-- **The zerocheck's sum** over the tables at the eq point `r`. -/
noncomputable def zcSum (r : List E) (a b c : Array E) : E :=
  ∑ x ∈ range (2 ^ r.length), cubeEq r r.length x * (a.getD x 0 * b.getD x 0 + c.getD x 0)

/-- The triple sums of a loop. -/
theorem foldl_triple (f₀ f₁ f₂ : ℕ → E) : ∀ (l : List ℕ) (x₀ x₁ x₂ : E),
    l.foldl (fun (s : E × E × E) y ↦ (s.1 + f₀ y, s.2.1 + f₁ y, s.2.2 + f₂ y)) (x₀, x₁, x₂) =
      (x₀ + (l.map f₀).sum, x₁ + (l.map f₁).sum, x₂ + (l.map f₂).sum)
  | [], _, _, _ => by simp
  | y :: l, x₀, x₁, x₂ => by
    rw [List.foldl_cons, foldl_triple f₀ f₁ f₂ l]
    simp only [List.map_cons, List.sum_cons, add_assoc]

theorem sum_range_list (n : ℕ) (f : ℕ → E) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The loop of three sums (`do`-notation's state). -/
theorem foldl_mprod (f₀ f₁ f₂ : ℕ → E) : ∀ (l : List ℕ) (x₀ x₁ x₂ : E),
    l.foldl (fun (s : MProd E (MProd E E)) y ↦ ⟨s.1 + f₀ y, s.2.1 + f₁ y, s.2.2 + f₂ y⟩) ⟨x₀, x₁, x₂⟩ =
      ⟨x₀ + (l.map f₀).sum, x₁ + (l.map f₁).sum, x₂ + (l.map f₂).sum⟩
  | [], _, _, _ => by simp
  | y :: l, x₀, x₁, x₂ => by
    rw [List.foldl_cons, foldl_mprod f₀ f₁ f₂ l]
    simp only [List.map_cons, List.sum_cons, add_assoc]

/-- **The zerocheck round's message**: `G(0)`, `G(1)`, `G_∞` as sums. -/
theorem roundMessage_eq (a b c w : Array E) :
    roundMessage a b c w =
      (∑ y ∈ range w.size, w.getD y 0 * (a.getD (2 * y) 0 * b.getD (2 * y) 0 + c.getD (2 * y) 0),
        ∑ y ∈ range w.size, w.getD y 0 * (a.getD (2 * y + 1) 0 * b.getD (2 * y + 1) 0 + c.getD (2 * y + 1) 0),
        ∑ y ∈ range w.size, w.getD y 0 *
          ((a.getD (2 * y) 0 + a.getD (2 * y + 1) 0) * (b.getD (2 * y) 0 + b.getD (2 * y + 1) 0))) := by
  unfold roundMessage
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, Array.getElem!_eq_getD, pure_bind, bind_pure_comp]
  simp only [Pi1.Flock.default_E, map_pure]
  rw [foldl_triple]
  simp only [zero_add, sum_range_list]
  rfl

/-- `foldLow` is `UniStatement.foldOnce`. -/
theorem foldLow_eq (t : Array E) (chi : E) : foldLow t chi = UniStatement.foldOnce t chi := by
  unfold foldLow UniStatement.foldOnce
  simp only [Array.getElem!_eq_getD, Pi1.Flock.default_E]

theorem foldLow_size (t : Array E) (chi : E) : (foldLow t chi).size = t.size / 2 := by
  simp [foldLow]

theorem foldLow_getD (t : Array E) (chi : E) {y : ℕ} (hy : y < t.size / 2) :
    (foldLow t chi).getD y 0 = t.getD (2 * y) 0 + chi * (t.getD (2 * y) 0 + t.getD (2 * y + 1) 0) := by
  rw [foldLow_eq]; exact FlockSound.Uni.tx_foldOnce_getD t chi hy

/-- **The zerocheck's sum, split by its low variable**: `(1 + r₀) G(0) + r₀ G(1)`. -/
theorem zcSum_cons (r0 : E) (rest : List E) (a b c : Array E) :
    zcSum (r0 :: rest) a b c = (1 + r0) * (roundMessage a b c (eqTable rest)).1 +
      r0 * (roundMessage a b c (eqTable rest)).2.1 := by
  rw [roundMessage_eq, eqTable_size]
  unfold zcSum
  rw [List.length_cons, pow_succ, mul_comm, FlockSound.Uni.tx_sum_range_two_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.mem_range] at hy
  have t0 : (2 * y).testBit 0 = false := by simp only [Nat.testBit_zero, decide_eq_false_iff_not]; omega
  have t1 : (2 * y + 1).testBit 0 = true := by simp only [Nat.testBit_zero, decide_eq_true_eq]; omega
  rw [FlockSound.Uni.tx_cubeEq_cons, FlockSound.Uni.tx_cubeEq_cons, eqTable_getD rest hy,
    show (2 * y) / 2 = y by omega, show (2 * y + 1) / 2 = y by omega, t0, t1]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  linear_combination (cubeEq rest rest.length y * (a.getD (2 * y + 1) 0 * b.getD (2 * y + 1) 0 +
    c.getD (2 * y + 1) 0)) * h2

/-- **The zerocheck's sum of the folded tables** at `χ`: `G(0) + (G(0) + G(1) + G_∞) χ + G_∞ χ²`. -/
theorem zcSum_fold (rest : List E) (a b c : Array E) (chi : E) (ha : a.size = 2 ^ (rest.length + 1))
    (hb : b.size = 2 ^ (rest.length + 1)) (hc : c.size = 2 ^ (rest.length + 1)) :
    zcSum rest (foldLow a chi) (foldLow b chi) (foldLow c chi) =
      (roundMessage a b c (eqTable rest)).1 +
        ((roundMessage a b c (eqTable rest)).1 + (roundMessage a b c (eqTable rest)).2.1 +
          (roundMessage a b c (eqTable rest)).2.2) * chi + (roundMessage a b c (eqTable rest)).2.2 * chi ^ 2 := by
  rw [roundMessage_eq, eqTable_size]
  unfold zcSum
  simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.mem_range] at hy
  have hy' : y < 2 ^ (rest.length + 1) / 2 := by rw [pow_succ]; omega
  rw [foldLow_getD a chi (ha ▸ hy'), foldLow_getD b chi (hb ▸ hy'), foldLow_getD c chi (hc ▸ hy'),
    eqTable_getD rest hy]
  linear_combination (-(cubeEq rest rest.length y * chi * a.getD (2 * y + 1) 0 * b.getD (2 * y + 1) 0)) * h2

/-! ## The lincheck -/

/-- **The lincheck's sum** `Σ_i u(i) v(i)`. -/
noncomputable def linSum (u v : Array E) : E := ∑ i ∈ range u.size, u.getD i 0 * v.getD i 0

/-- **The lincheck round's message**: `q(0)`, `q(1)`, `q_∞` as sums, the top variable split. -/
theorem topMessage_eq (u v : Array E) :
    topMessage u v =
      (∑ i ∈ range (u.size / 2), u.getD i 0 * v.getD i 0,
        ∑ i ∈ range (u.size / 2), u.getD (u.size / 2 + i) 0 * v.getD (u.size / 2 + i) 0,
        ∑ i ∈ range (u.size / 2), (u.getD i 0 + u.getD (u.size / 2 + i) 0) *
          (v.getD i 0 + v.getD (u.size / 2 + i) 0)) := by
  unfold topMessage
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, Array.getElem!_eq_getD, pure_bind, bind_pure_comp]
  simp only [Pi1.Flock.default_E, map_pure]
  rw [foldl_triple]
  simp only [zero_add, sum_range_list]
  rfl

theorem foldTop_size (t : Array E) (r : E) : (foldTop t r).size = t.size / 2 := by
  simp [foldTop]

theorem foldTop_eq (t : Array E) (r : E) : foldTop t r =
    Array.ofFn (n := t.size / 2) fun i ↦ t.getD i.val 0 + r * (t.getD i.val 0 + t.getD (t.size / 2 + i.val) 0) := by
  unfold foldTop
  simp only [Array.getElem!_eq_getD, Pi1.Flock.default_E]

theorem foldTop_getD (t : Array E) (r : E) {i : ℕ} (hi : i < t.size / 2) :
    (foldTop t r).getD i 0 = t.getD i 0 + r * (t.getD i 0 + t.getD (t.size / 2 + i) 0) := by
  rw [foldTop_eq]
  simp [Array.getD, hi]

/-- **The lincheck's sum, split by its top variable**: `q(0) + q(1)`. -/
theorem linSum_split (u v : Array E) (h : u.size % 2 = 0) :
    linSum u v = (topMessage u v).1 + (topMessage u v).2.1 := by
  rw [topMessage_eq]
  unfold linSum
  conv_lhs => rw [show u.size = u.size / 2 + u.size / 2 by omega, Finset.sum_range_add]

/-- **The lincheck's sum of the folded tables** at `r`: `q(0) + (q(0) + q(1) + q_∞) r + q_∞ r²`. -/
theorem linSum_fold (u v : Array E) (r : E) (hv : v.size = u.size) :
    linSum (foldTop u r) (foldTop v r) =
      (topMessage u v).1 + ((topMessage u v).1 + (topMessage u v).2.1 + (topMessage u v).2.2) * r +
        (topMessage u v).2.2 * r ^ 2 := by
  rw [topMessage_eq]
  unfold linSum
  rw [foldTop_size]
  simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [foldTop_getD u r hi, foldTop_getD v r (hv ▸ hi), hv]
  linear_combination (-(r * u.getD (u.size / 2 + i) 0 * v.getD (u.size / 2 + i) 0)) * h2

end Pi1.Complete.FlockCore

end
