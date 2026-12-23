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

/-! ## The deployed rounds (`reduce_sumcheck`'s loop) -/

section Spec

open LeanVM.Parameters LeanVM.Semantics Spec.Pi2

/-- A round's state: its coefficients `(c_0, c_1, c_2)`, the running sum, the point. -/
abbrev RoundState := (E × E × E) × E × Array E

/-- **The state before round `0`**: round `0`'s three coefficients `first`, the running sum `Θ = c_1 + c_2`, the
point all zero. -/
def initState (vars : ℕ) (first : List E) : RoundState :=
  ((first.getD 0 0, first.getD 1 0, first.getD 2 0), first.getD 1 0 + first.getD 2 0, Array.replicate vars 0)

/-- **One round, pure**: round `round > 0`'s message `(c_0, c_2)` makes the coefficients `(c_0, s + c_2, c_2)` (round
`0` keeps the first three); the challenge `x` binds variable `vars − 1 − round`; the running sum becomes `g(x)`. -/
def roundStep (vars round : ℕ) (st : RoundState) (msg : E × E) (x : E) : RoundState :=
  let c := if round > 0 then (msg.1, st.2.1 + msg.2, msg.2) else st.1
  (c, qeval c x, st.2.2.set! (vars - 1 - round) x)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **One round as the verifier runs it**: `c_0, c_2` read (round `> 0`), the challenge drawn, then `roundStep`. -/
def sumcheckRound (vars round : ℕ) (st : RoundState) : ChanM m RoundState := do
  let msg ← if round > 0 then (do let c0 ← nextScalar; let c2 ← nextScalar; pure (c0, c2)) else pure (0, 0)
  let x ← sampleWith π
  pure (roundStep vars round st msg x)

/-- A `forIn` whose body always yields is a `foldlM`. -/
theorem forIn_yield_eq {n : Type → Type} [Monad n] [LawfulMonad n] {α β : Type} (l : List α) (init : β)
    (f : α → β → n (ForInStep β)) (g : α → β → n β) (h : ∀ a b, f a b = ForInStep.yield <$> g a b) :
    forIn l init f = l.foldlM (fun b a ↦ g a b) init := by
  have : f = fun a b ↦ (fun c ↦ ForInStep.yield ((fun _ _ c ↦ c) a b c)) <$> g a b := funext fun a ↦ funext (h a)
  rw [this, List.forIn_yield_eq_foldlM]
  simp

/-- **`sumcheckRounds` round by round** (`reduce_sumcheck`'s loop): round `0`'s three coefficients, then the rounds
folded with `sumcheckRound`; it returns `Θ`, the point and the last running sum. -/
theorem sumcheckRounds_eq [LawfulMonad m] (vars : ℕ) :
    sumcheckRounds π vars = (do
      let first ← nextScalars 3
      let st ← (List.range vars).foldlM (fun st round ↦ sumcheckRound π vars round st) (initState vars first)
      pure (first.getD 1 0 + first.getD 2 0, st.2.2, st.2.1)) := by
  unfold sumcheckRounds
  refine congrArg (nextScalars 3 >>= ·) (funext fun first ↦ ?_)
  simp only
  rw [forIn_yield_eq _ _ _ (fun round st ↦ sumcheckRound π vars round st)]
  · simp only [bind_pure_comp, initState]
  · intro round st
    unfold sumcheckRound roundStep
    by_cases hr : round > 0
    · simp only [hr, ite_true, bind_assoc, pure_bind, map_bind]
      refine congrArg (nextScalar >>= ·) (funext fun c0 ↦ congrArg (nextScalar >>= ·) (funext fun c2 ↦ ?_))
      refine congrArg (sampleWith π >>= ·) (funext fun x ↦ ?_)
      simp [qeval]
    · simp only [hr, ite_false, pure_bind, map_bind]
      refine congrArg (sampleWith π >>= ·) (funext fun x ↦ ?_)
      obtain ⟨⟨c0, c1, c2⟩, s, pt⟩ := st
      simp [qeval]

/-- The point as a function. -/
def pointOf (pt : Array E) : ℕ → E := fun l ↦ pt.getD l 0

theorem pointOf_set (pt : Array E) {i : ℕ} (hi : i < pt.size) (x : E) :
    pointOf (pt.set! i x) = Function.update (pointOf pt) i x := by
  funext l
  simp only [pointOf, Array.getD_eq_getD_getElem?, Function.update, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases hl : l = i
  · subst hl; simp [hi]
  · simp [hl, Ne.symm hl]

/-- **The good state after `i` of `vars` rounds**: the running sum is `f` summed over the cube of the `vars − i`
still free (low) variables, the bound ones at the point. -/
abbrev Good (f : (ℕ → E) → E) (vars i : ℕ) (st : RoundState) : Prop := st.2.1 = psum f (vars - i) (pointOf st.2.2)

theorem pointOf_replicate (vars : ℕ) : pointOf (Array.replicate vars (0 : E)) = fun _ ↦ 0 := by
  funext l
  simp only [pointOf, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- **Before round `0`**: the state is good iff `Θ` is `f`'s sum over the cube (the point zero). -/
theorem good_init_iff (f : (ℕ → E) → E) (vars : ℕ) (first : List E) :
    Good f vars 0 (initState vars first) ↔ first.getD 1 0 + first.getD 2 0 = psum f vars (fun _ ↦ 0) := by
  simp only [Good, Nat.sub_zero, initState, pointOf_replicate]

/-- **After the last round**: the state is good iff the last running sum is `f` at the point. -/
theorem good_last_iff (f : (ℕ → E) → E) (vars : ℕ) (st : RoundState) :
    Good f vars vars st ↔ st.2.1 = f (pointOf st.2.2) := by
  rw [Good, Nat.sub_self, psum_zero]

theorem roundStep_size (vars round : ℕ) (st : RoundState) (msg : E × E) (x : E) :
    (roundStep vars round st msg x).2.2.size = st.2.2.size := by
  simp [roundStep]

/-- Round `0`'s coefficients sum to `Θ`, the running sum. -/
theorem initState_coeffs (vars : ℕ) (first : List E) :
    (initState vars first).1.2.1 + (initState vars first).1.2.2 = (initState vars first).2.1 := rfl

/-- **Round `round`'s soundness, counting form**: from a bad state (round `0`'s coefficients summing to the running
sum, as `initState` has them), at most two challenges give a good state, whatever the message. Over the `vars`
rounds: `2 · vars / |E|`. -/
theorem card_sumcheckRound_le {f : (ℕ → E) → E} (hf : Deg2 f) {vars round : ℕ} (hr : round < vars)
    (st : RoundState) (hsize : st.2.2.size = vars) (h0 : round = 0 → st.1.2.1 + st.1.2.2 = st.2.1)
    (msg : E × E) (hbad : ¬ Good f vars round st) :
    (Finset.univ.filter fun x ↦ Good f vars (round + 1) (roundStep vars round st msg x)).card ≤ 2 := by
  classical
  set j := vars - 1 - round with hj
  have hj1 : vars - round = j + 1 := by omega
  have hj2 : vars - (round + 1) = j := by omega
  set c : E × E × E := if round > 0 then (msg.1, st.2.1 + msg.2, msg.2) else st.1 with hc
  have hcs : c.2.1 + c.2.2 = st.2.1 := by
    by_cases hr0 : round > 0
    · rw [hc, ite_eq_left hr0]
      show st.2.1 + msg.2 + msg.2 = st.2.1
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [hc, ite_eq_right hr0]
      exact h0 (by omega)
  have hb : st.2.1 ≠ psum f (j + 1) (pointOf st.2.2) := by rw [← hj1]; exact hbad
  refine (Finset.card_le_card fun x hx ↦ ?_).trans (card_round_le hf j (pointOf st.2.2) c st.2.1 hcs hb)
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have h := hx.2
  unfold Good roundStep at h
  simp only at h
  rw [hj2, pointOf_set _ (by omega)] at h
  exact h

/-- **Completeness**: from a good state the honest message keeps the state good at every challenge. -/
theorem exists_sumcheckRound {f : (ℕ → E) → E} (hf : Deg2 f) {vars round : ℕ} (hr : round < vars) (hround : 0 < round)
    (st : RoundState) (hsize : st.2.2.size = vars) (hgood : Good f vars round st) :
    ∃ msg : E × E, ∀ x, Good f vars (round + 1) (roundStep vars round st msg x) := by
  obtain ⟨c, hc, hca⟩ := exists_round hf (vars - 1 - round) (pointOf st.2.2)
  refine ⟨(c.1, c.2.2), fun x ↦ ?_⟩
  have hc1 : st.2.1 + c.2.2 = c.2.1 := by
    rw [hgood, show vars - round = vars - 1 - round + 1 by omega, ← hc, add_assoc, CharTwo.add_self_eq_zero,
      add_zero]
  unfold Good roundStep
  simp only [ite_eq_left hround]
  rw [pointOf_set _ (by omega), show vars - (round + 1) = vars - 1 - round by omega, hc1, ← hca]

end Spec

/-- info: 'Pi2.Piop.card_round_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.card_round_le

/-- info: 'Pi2.Piop.exists_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.exists_round

/-- info: 'Pi2.Piop.sumcheckRounds_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.sumcheckRounds_eq

/-- info: 'Pi2.Piop.card_sumcheckRound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.card_sumcheckRound_le

/-- info: 'Pi2.Piop.exists_sumcheckRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.exists_sumcheckRound

/-- info: 'Pi2.Piop.good_init_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.good_init_iff

/-- info: 'Pi2.Piop.good_last_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.good_last_iff

end Pi2.Piop

end
