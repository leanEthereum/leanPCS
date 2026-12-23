module

public import Pi2.Piop.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# π2's sumcheck fold: the rounds

`crates/leanvm/rec/src/pi2/verifier.rs`'s `reduce_sumcheck` (S32, `docs/night/s32diet.md` §2): `vars = 2r` rounds of
degree 2, top variable first. Round `0` sends `c_0, c_1, c_2` and **defines** `Θ = c_1 + c_2`; round `i > 0` sends
`c_0, c_2`, its `c_1` the running sum plus `c_2`; so every round's polynomial `g(a) = c_0 + a (c_1 + a c_2)` has
`g(0) + g(1) = c_1 + c_2` the running sum (characteristic two). The challenge `x_i` binds variable `vars − 1 − i`
and the running sum becomes `g(x_i)`. Nothing else is checked: the last running sum is compared with the polynomial at
the point by the last round's check (`Pi2.Piop.Solve`).

**Round-by-round soundness, counting form** (`card_round_le`). For `f` of degree at most two in each variable
(`Deg2`) and `psum f j x` the sum of `f` over the cube of its variables below `j`, those from `j` on at `x`: if the
running sum `s` is not `psum f (j + 1) x` (a bad state), at most **two** challenges `a` make the next state good
(`g(a) = psum f j (x[j ↦ a])`). The first state is bad iff `Θ ≠ Σ_cube f` (`psum_eq_cube`), the last is good iff the
last sum is `f` at the point (`psum_zero`). The error is `2 · vars / |F|` over the rounds. Completeness:
`exists_round` (the honest round keeps the state good, for every challenge).
-/

@[expose] public section

namespace Pi2.Piop

open Finset Polynomial

section Generic

variable {F : Type} [Field F]

/-- **Cube vertex `k`** with the variables from `j` on bound to `x`: variable `i < j` is bit `i` of `k`. -/
def cubePt (j k : ℕ) (x : ℕ → F) : ℕ → F := fun i ↦ if i < j then (if k.testBit i then 1 else 0) else x i

/-- **The partial sum**: `f` summed over the cube of its variables below `j`, those from `j` on at `x`. -/
def psum (f : (ℕ → F) → F) (j : ℕ) (x : ℕ → F) : F := ∑ k ∈ range (2 ^ j), f (cubePt j k x)

/-- With no free variable the partial sum is `f` at the point. -/
theorem psum_zero (f : (ℕ → F) → F) (x : ℕ → F) : psum f 0 x = f x := by
  simp only [psum, pow_zero, sum_range_one]
  exact congrArg f (funext fun i ↦ by simp [cubePt])

/-- The partial sum over all `n` variables is the same at every point (the sum over the cube). -/
theorem psum_eq_cube (f : (ℕ → F) → F) (n : ℕ) (x y : ℕ → F) (hx : ∀ i, n ≤ i → x i = y i) :
    psum f n x = psum f n y := by
  unfold psum
  refine sum_congr rfl fun k _ ↦ congrArg f (funext fun i ↦ ?_)
  unfold cubePt
  by_cases h : i < n
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, hx i (by omega)]

/-- **One variable bound**: the sum over `j + 1` free variables is the sums with variable `j` at `0` and at `1`. -/
theorem psum_succ (f : (ℕ → F) → F) (j : ℕ) (x : ℕ → F) :
    psum f (j + 1) x = psum f j (Function.update x j 0) + psum f j (Function.update x j 1) := by
  unfold psum
  rw [pow_succ, mul_two, sum_range_add]
  congr 1
  · refine sum_congr rfl fun k hk ↦ congrArg f (funext fun i ↦ ?_)
    have hk := mem_range.mp hk
    unfold cubePt
    rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_left (by omega : i < j + 1), ite_eq_left h]
    · rw [ite_eq_left (by omega : i < i + 1), ite_eq_right (lt_irrefl i), Function.update_self,
        Nat.testBit_eq_false_of_lt hk]
      rfl
    · rw [ite_eq_right (by omega : ¬ i < j + 1), ite_eq_right (by omega : ¬ i < j),
        Function.update_of_ne (by omega)]
  · refine sum_congr rfl fun k hk ↦ congrArg f (funext fun i ↦ ?_)
    have hk := mem_range.mp hk
    unfold cubePt
    rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_left (by omega : i < j + 1), ite_eq_left h, Nat.testBit_two_pow_add_gt h]
    · rw [ite_eq_left (by omega : i < i + 1), ite_eq_right (lt_irrefl i), Function.update_self,
        Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hk]
      rfl
    · rw [ite_eq_right (by omega : ¬ i < j + 1), ite_eq_right (by omega : ¬ i < j),
        Function.update_of_ne (by omega)]

/-- A round's polynomial from its coefficients `(c_0, c_1, c_2)`: `c_0 + a (c_1 + a c_2)`, as the verifier
evaluates it. -/
def qeval (c : F × F × F) (a : F) : F := c.1 + a * (c.2.1 + a * c.2.2)

theorem qeval_add (c d : F × F × F) (a : F) : qeval (c + d) a = qeval c a + qeval d a := by
  simp only [qeval, Prod.fst_add, Prod.snd_add]; ring

theorem qeval_zero (a : F) : qeval (0 : F × F × F) a = 0 := by simp [qeval]

theorem qeval_sum {ι : Type} (s : Finset ι) (c : ι → F × F × F) (a : F) :
    qeval (∑ i ∈ s, c i) a = ∑ i ∈ s, qeval (c i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qeval_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, qeval_add, ih]

/-- **Degree at most two in each variable**: on every line along a coordinate, `f` is a round polynomial. -/
def Deg2 (f : (ℕ → F) → F) : Prop :=
  ∀ (x : ℕ → F) (i : ℕ), ∃ c : F × F × F, ∀ a, f (Function.update x i a) = qeval c a

theorem cubePt_update (j k i : ℕ) (hji : j ≤ i) (x : ℕ → F) (a : F) :
    cubePt j k (Function.update x i a) = Function.update (cubePt j k x) i a := by
  funext l
  unfold cubePt
  by_cases hl : l < j
  · rw [ite_eq_left hl, Function.update_of_ne (by omega), ite_eq_left hl]
  · rw [ite_eq_right hl]
    by_cases hli : l = i
    · subst hli; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hli, Function.update_of_ne hli, ite_eq_right hl]

/-- **The partial sums are round polynomials** in a bound variable. -/
theorem psum_deg2 {f : (ℕ → F) → F} (hf : Deg2 f) (j i : ℕ) (hji : j ≤ i) (x : ℕ → F) :
    ∃ c : F × F × F, ∀ a, psum f j (Function.update x i a) = qeval c a := by
  choose cs hcs using fun k ↦ hf (cubePt j k x) i
  refine ⟨∑ k ∈ range (2 ^ j), cs k, fun a ↦ ?_⟩
  rw [qeval_sum]
  unfold psum
  exact sum_congr rfl fun k _ ↦ by rw [cubePt_update j k i hji, hcs]

/-- Two different round polynomials agree at at most two points. -/
theorem card_qeval_eq_le [Fintype F] [DecidableEq F] {c d : F × F × F} (hne : c ≠ d) :
    (univ.filter fun a ↦ qeval c a = qeval d a).card ≤ 2 := by
  set P : F[X] := C (c.1 - d.1) + C (c.2.1 - d.2.1) * X + C (c.2.2 - d.2.2) * X ^ 2 with hP
  have hev : ∀ a, P.eval a = qeval c a - qeval d a := fun a ↦ by
    simp only [hP, eval_add, eval_mul, eval_C, eval_X, eval_pow, qeval]; ring
  have hP0 : P ≠ 0 := by
    intro h
    have h0 := congrArg (fun p ↦ p.coeff 0) h
    have h1 := congrArg (fun p ↦ p.coeff 1) h
    have h2 := congrArg (fun p ↦ p.coeff 2) h
    simp only [hP, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, coeff_X, coeff_zero] at h0 h1 h2
    norm_num at h0 h1 h2
    apply hne
    obtain ⟨c0, c1, c2⟩ := c
    obtain ⟨d0, d1, d2⟩ := d
    simp only at h0 h1 h2
    rw [sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2]
  have hdeg : P.natDegree ≤ 2 := by
    rw [hP]
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · rw [natDegree_C]; omega
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
  refine (card_le_card fun a ha ↦ ?_).trans ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans hdeg))
  rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, hev, (mem_filter.mp ha).2, sub_self]

variable [CharP F 2]

/-- `g(0) + g(1) = c_1 + c_2` in characteristic two. -/
theorem qeval_zero_add_one (c : F × F × F) : qeval c 0 + qeval c 1 = c.2.1 + c.2.2 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [qeval]
  linear_combination c.1 * h2

/-- **One round's soundness, counting form.** A round polynomial `c` with `c_1 + c_2 = s`, where the running sum
`s` is not the partial sum over `j + 1` free variables: at most two challenges `a` make `c(a)` the partial sum with
variable `j` bound to `a`. -/
theorem card_round_le [Fintype F] [DecidableEq F] {f : (ℕ → F) → F} (hf : Deg2 f) (j : ℕ) (x : ℕ → F)
    (c : F × F × F) (s : F) (hc : c.2.1 + c.2.2 = s) (hbad : s ≠ psum f (j + 1) x) :
    (univ.filter fun a ↦ qeval c a = psum f j (Function.update x j a)).card ≤ 2 := by
  obtain ⟨d, hd⟩ := psum_deg2 hf j j le_rfl x
  have hne : c ≠ d := by
    rintro rfl
    apply hbad
    rw [← hc, psum_succ, hd, hd, qeval_zero_add_one]
  refine (card_le_card fun a ha ↦ ?_).trans (card_qeval_eq_le hne)
  rw [mem_filter] at ha ⊢
  exact ⟨ha.1, ha.2.trans (hd a)⟩

/-- **The honest round** (completeness): from a good state, the round polynomial of the partial sums has
`c_1 + c_2` the running sum and keeps the state good at every challenge. -/
theorem exists_round {f : (ℕ → F) → F} (hf : Deg2 f) (j : ℕ) (x : ℕ → F) :
    ∃ c : F × F × F, c.2.1 + c.2.2 = psum f (j + 1) x ∧ ∀ a, qeval c a = psum f j (Function.update x j a) := by
  obtain ⟨d, hd⟩ := psum_deg2 hf j j le_rfl x
  exact ⟨d, by rw [psum_succ, hd, hd, qeval_zero_add_one], fun a ↦ (hd a).symm⟩

end Generic

end Pi2.Piop

end
