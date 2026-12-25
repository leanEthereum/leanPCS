module

public import Spec.Pi1.Verifier
public import KeccakVmProofs.UniStatement.FlockFacts
public import KeccakVmProofs.UniStatement.FlockBase

/-!
# The verifier's helpers on `E` are pure

On `E` (`Spec.Pi1.ChannelM m`, any lawful monad `m`), every scalar operation of `Spec.Pi1.Channel` is `pure`
(`const_eq`, `add_eq`, `mul_eq`), so the generic helpers of `Spec/Pi1/Scalar.lean` and `Terminal.lean` that only
compute are `pure` of the pure transcriptions `KeccakVmProofs` reasons about (`UniStatement`'s): `sumList_eq`,
`sumMap_eq`, `eqKernel_eq`, `eqEval_eq`, `dot_eq`, `lagrangeWeights_eq`.
-/

@[expose] public section

namespace Pi1.Flock

open Spec Spec.Pi1 LeanVM.Parameters Finset

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-! ## The operations -/

omit [LawfulMonad m] in
@[simp] theorem const_eq (x : E) : (Channel.const x : ChannelM m E) = pure x := rfl

omit [LawfulMonad m] in
@[simp] theorem add_eq (a b : E) : (Channel.add a b : ChannelM m E) = pure (a + b) := rfl

omit [LawfulMonad m] in
@[simp] theorem mul_eq (a b : E) : (Channel.mul a b : ChannelM m E) = pure (a * b) := rfl

omit [LawfulMonad m] in
@[simp] theorem zero_eq : (Spec.Pi1.zero : ChannelM m E) = pure 0 := rfl

omit [LawfulMonad m] in
@[simp] theorem one_eq : (Spec.Pi1.one : ChannelM m E) = pure 1 := rfl

omit [LawfulMonad m] in
@[simp] theorem square_eq (a : E) : (Spec.Pi1.square a : ChannelM m E) = pure (a * a) := rfl

/-! ## Loops with pure bodies -/

theorem foldlM_pure' {α β : Type} (f : β → α → β) (l : List α) (b : β) :
    l.foldlM (m := ChannelM m) (fun b a ↦ pure (f b a)) b = pure (l.foldl f b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- A `foldlM` of pure steps is the pure `foldl`. -/
theorem foldlM_congr_pure {α β : Type} (f : β → α → ChannelM m β) (g : β → α → β)
    (h : ∀ b a, f b a = pure (g b a)) (l : List α) (b : β) : l.foldlM f b = pure (l.foldl g b) := by
  rw [show f = fun b a ↦ pure (g b a) from funext fun b ↦ funext fun a ↦ h b a, foldlM_pure']

/-- A `mapM` of pure functions is the pure `map`. -/
theorem mapM_congr_pure {α β : Type} (f : α → ChannelM m β) (g : α → β) (h : ∀ a, f a = pure (g a))
    (l : List α) : l.mapM f = pure (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h, ih]

omit [LawfulMonad m] in
/-- An `if` of two `pure`s is the `pure` of the `if`. -/
@[simp] theorem ite_pure {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (pure a : ChannelM m α) else pure b) = pure (if c then a else b) := by
  split <;> rfl

/-- An `if` of two `yield`s is the `yield` of the `if`. -/
@[simp] theorem ite_yield {σ : Type} (c : Prop) [Decidable c] (a b : σ) :
    (if c then ForInStep.yield a else ForInStep.yield b) = ForInStep.yield (if c then a else b) := by
  split <;> rfl

/-- A loop whose body matches on an option and is pure in each case. -/
theorem forIn_option_pure {β σ α : Type} (l : List β) (init : σ) (get : β → σ → Option α) (F : β → σ → α → σ)
    (G : β → σ → σ) :
    forIn (m := ChannelM m) l init (fun b s ↦ match get b s with
        | some q => pure (ForInStep.yield (F b s q))
        | none => pure (ForInStep.yield (G b s))) =
      pure (l.foldl (fun s b ↦ (get b s).elim (G b s) (F b s)) init) := by
  rw [← List.forIn_pure_yield_eq_foldl]
  congr 1
  funext b s
  cases get b s <;> rfl

/-- `forIn_option_pure` for a body equal to such a match. -/
theorem forIn_option_pure' {β σ α : Type} (l : List β) (init : σ) (get : β → σ → Option α) (F : β → σ → α → σ)
    (G : β → σ → σ) (f : β → σ → ChannelM m (ForInStep σ))
    (hf : ∀ b s, f b s = match get b s with
        | some q => pure (ForInStep.yield (F b s q))
        | none => pure (ForInStep.yield (G b s))) :
    forIn l init f = pure (l.foldl (fun s b ↦ (get b s).elim (G b s) (F b s)) init) := by
  rw [← forIn_option_pure]
  congr 1
  funext b s
  exact hf b s

/-! ## The sums -/

/-- `UniStatement.esum`, by `foldl`. -/
theorem esum_def (l : List E) : UniStatement.esum l = l.foldl (· + ·) 0 := rfl

/-- `sumMap` of pure values is the pure sum. -/
@[simp] theorem sumMap_pure {α : Type} (items : List α) (g : α → E) :
    (sumMap items (fun a ↦ pure (g a)) : ChannelM m E) = pure (UniStatement.esum (items.map g)) := by
  simp only [sumMap, zero_eq, pure_bind, esum_def, List.foldl_map]
  exact foldlM_congr_pure _ _ (fun b a ↦ by simp) items 0

/-- `flatMapM` of pure functions is the pure `flatMap`. -/
theorem flatMapM_pure' {α β : Type} (l : List α) (f : α → List β) :
    l.flatMapM (m := ChannelM m) (fun a ↦ pure (f a)) = pure (l.flatMap f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMapM_cons, ih]

/-- `sumList` is the pure `esum`. -/
theorem sumList_eq (l : List E) : (sumList l : ChannelM m E) = pure (UniStatement.esum l) := by
  simp only [sumList, zero_eq, pure_bind]
  exact foldlM_congr_pure _ _ (fun _ _ ↦ rfl) l 0

/-- `sumMap` of a pure `g` is the pure sum of `g`. -/
theorem sumMap_eq {α : Type} (items : List α) (f : α → ChannelM m E) (g : α → E) (h : ∀ a, f a = pure (g a)) :
    (sumMap items f : ChannelM m E) = pure (UniStatement.esum (items.map g)) := by
  simp only [sumMap, zero_eq, pure_bind, esum_def, List.foldl_map]
  exact foldlM_congr_pure _ _ (fun b a ↦ by simp [h]) items 0

/-! ## `eq_eval`, `dot`, `eq_kernel` -/

/-- `eqEval` is the pure `UniStatement.eqEval`. -/
theorem eqEval_eq (left right : List E) :
    (eqEval left right : ChannelM m E) = pure (UniStatement.eqEval left right) := by
  simp only [eqEval, one_eq, pure_bind]
  exact foldlM_congr_pure _ _ (fun _ _ ↦ by simp) _ 1

/-- `dot` is the pure `UniStatement.dot`. -/
theorem dot_eq (left right : List E) : (dot left right : ChannelM m E) = pure (UniStatement.dot left right) := by
  simp only [dot, zero_eq, pure_bind]
  exact foldlM_congr_pure _ _ (fun _ _ ↦ by simp) _ 0

theorem eqKernelStage_foldl (r : E) : ∀ (l : List E) (a b : Array E),
    l.foldl (fun (p : Array E × Array E) v ↦ (p.1.push (v + v * r), p.2.push (v * r))) (a, b) =
      (a ++ (l.map (· * (1 + r))).toArray, b ++ (l.map (· * r)).toArray)
  | [], a, b => by simp
  | v :: l, a, b => by
    rw [List.foldl_cons, eqKernelStage_foldl r l]
    refine Prod.ext (Array.toList_inj.mp ?_) (Array.toList_inj.mp ?_) <;> simp [mul_add]

theorem eqKernelStage_eq (out : Array E) (r : E) :
    (eqKernelStage out r : ChannelM m (Array E)) = pure (out.map (· * (1 + r)) ++ out.map (· * r)) := by
  unfold eqKernelStage
  simp only [mul_eq, add_eq, pure_bind]
  rw [Array.forIn_pure_yield_eq_foldl]
  simp only [pure_bind]
  rw [← Array.foldl_toList]
  simp only [eqKernelStage_foldl, Array.empty_append]
  congr 1
  refine Array.toList_inj.mp ?_
  simp

/-- `eqKernel` is the pure `UniStatement.eqKernel`. -/
theorem eqKernel_eq (point : List E) :
    (eqKernel point : ChannelM m (Array E)) = pure (UniStatement.eqKernel point) := by
  simp only [eqKernel, zero_eq, one_eq, pure_bind, UniStatement.eqKernel]
  exact foldlM_congr_pure _ _ (fun b a ↦ eqKernelStage_eq b a) point #[1]

/-! ## The skip's Lagrange weights -/

/-- The default of `E` is `0`. -/
theorem default_E : (default : E) = 0 := rfl

theorem phi_eq (v : Nat) : Spec.Pi1.phi v = UniStatement.Flock.phi v := rfl

theorem windowDenominator_eq (n : Nat) : Spec.Pi1.windowDenominator n = UniStatement.Flock.windowDenominator n := rfl

/-- The prefix and suffix products after `n` steps of `lagrange_weights`' loop. -/
def preF (d : Nat → E) (n t : Nat) : E := if t ≤ n then ∏ j ∈ range t, d j else 1

/-- The suffix products after `n` steps. -/
def sufF (d : Nat → E) (count n t : Nat) : E := if count - n ≤ t then ∏ j ∈ Ico t count, d j else 1

theorem lagrange_loop (d : Nat → E) (count : Nat) (arr : Array E) (hd : ∀ j < count, arr[j]! = d j) :
    ∀ n ≤ count,
      (List.range n).foldl (fun (r : Array E × Array E) i ↦
          (r.1.set! (i + 1) (r.1[i]! * arr[i]!), r.2.set! (count - 1 - i) (r.2[count - i]! * arr[count - 1 - i]!)))
        (Array.replicate (count + 1) 1, Array.replicate (count + 1) 1) =
      (Array.ofFn (n := count + 1) fun t ↦ preF d n t, Array.ofFn (n := count + 1) fun t ↦ sufF d count n t) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil]
    congr 1 <;> refine Array.ext (by simp) fun t h₁ _ ↦ ?_
    · have : t < count + 1 := by simpa using h₁
      simp only [Array.getElem_replicate, Array.getElem_ofFn, preF]
      split_ifs with h
      · obtain rfl : t = 0 := by omega
        simp
      · rfl
    · simp only [Array.getElem_replicate, Array.getElem_ofFn, sufF]
      split_ifs with h
      · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
      · rfl
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
    have hpre : (Array.ofFn (n := count + 1) fun t ↦ preF d n t)[n]! = ∏ j ∈ range n, d j := by
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
      simp [preF, show n < count + 1 by omega]
    have hsuf : (Array.ofFn (n := count + 1) fun t ↦ sufF d count n t)[count - n]! =
        ∏ j ∈ Ico (count - n) count, d j := by
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
      simp [sufF, show count - n < count + 1 by omega]
    simp only [hpre, hsuf, hd n (by omega), hd (count - 1 - n) (by omega)]
    congr 1 <;> refine Array.ext_getElem? fun t ↦ ?_ <;>
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.getElem?_ofFn, Array.size_ofFn]
    · by_cases ht : n + 1 = t
      · subst ht
        simp [preF, Finset.prod_range_succ, show n + 1 < count + 1 by omega]
      · simp only [ht, ↓reduceIte]
        by_cases hc : t < count + 1
        · simp only [hc, dite_true, preF, Option.some.injEq]
          split_ifs <;> first | rfl | omega
        · simp [hc]
    · by_cases ht : count - 1 - n = t
      · subst ht
        simp only [show count - 1 - n < count + 1 by omega, ite_true, dite_true, sufF,
          show count - (n + 1) ≤ count - 1 - n by omega, Option.some.injEq]
        rw [Finset.prod_eq_prod_Ico_succ_bot (show count - 1 - n < count by omega) (fun j ↦ d j),
          show count - 1 - n + 1 = count - n by omega, mul_comm]
      · simp only [ht, ↓reduceIte]
        by_cases hc : t < count + 1
        · simp only [hc, dite_true, sufF, Option.some.injEq]
          split_ifs <;> first | rfl | omega
        · simp [hc]

/-- `lagrangeWeights` is the pure `UniStatement.Flock.lagrangeWeights`. -/
theorem lagrangeWeights_eq (count : Nat) (point : E) :
    (lagrangeWeights count point : ChannelM m (List E)) =
      pure (UniStatement.Flock.lagrangeWeights count point) := by
  unfold lagrangeWeights
  simp only [const_eq, add_eq, mul_eq, one_eq, pure_bind, Array.mapM_pure, List.forIn_pure_yield_eq_foldl,
    List.mapM_pure]
  rw [lagrange_loop (fun j ↦ point + phi j) count _ (fun j hj ↦ ?_) count le_rfl]
  · refine congrArg pure (List.ext_getElem (by simp [FlockSound.Uni.lagrangeWeights_length]) fun i h₁ h₂ ↦ ?_)
    have hi : i < count := by simpa using h₁
    have hg : (UniStatement.Flock.lagrangeWeights count point)[i] =
        (UniStatement.Flock.lagrangeWeights count point).getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]
    rw [hg, FlockSound.Uni.tx_lagrangeWeights_getD hi]
    simp only [List.getElem_map, List.getElem_range, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_ofFn, show i < count + 1 by omega, show i + 1 < count + 1 by omega, dite_true,
      Option.getD_some, preF, sufF, show i ≤ count by omega, show count - count ≤ i + 1 by omega, ite_true,
      windowDenominator_eq, phi_eq]
    congr 2
    rw [Finset.prod_Ico_eq_prod_range, ← Finset.prod_range_reflect, show count - (i + 1) = count - 1 - i by omega]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    congr 2
    omega
  · rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    simp [hj]

end Pi1.Flock

/-- info: 'Pi1.Flock.sumList_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.sumList_eq

/-- info: 'Pi1.Flock.sumMap_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.sumMap_eq

/-- info: 'Pi1.Flock.eqEval_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.eqEval_eq

/-- info: 'Pi1.Flock.dot_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.dot_eq

/-- info: 'Pi1.Flock.forIn_option_pure'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.forIn_option_pure'

end
