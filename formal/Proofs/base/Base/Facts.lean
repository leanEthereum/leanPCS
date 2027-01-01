-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPcs.Field
public import LeanPcs.Field
public import LeanPcs.Common.FieldLaws
public import LeanPCS.Security.Rpm
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Control.Lawful

/-!
# Generic facts

Lemmas on lists, arrays, folds, monads, probabilities and the fields `K`, `E` that several packages' proofs use, each
stated once here (none mentions a definition of the proofs' packages); the fields' own facts are in `LeanPcs.Field`.
-/

open LeanPCS

@[expose] public section

namespace Base

open Spec.Field Finset LeanPcs.Field

/-- Left folds agree when the step functions agree on the list's members. -/
theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (l : List α) (b : β), (∀ x ∈ l, ∀ b, f b x = g b x) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | x :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h x (List.mem_cons_self ..) b]
    exact foldl_congr_mem f g l _ fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- `forIn` over the range `[:n]` is `forIn` over `List.range n`. -/
theorem forIn_range_id {β : Type} (n : Nat) (init : β) (f : Nat → β → Id (ForInStep β)) :
    forIn [:n] init f = forIn (List.range n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size, List.range_eq_range']

/-- The entry of a list at an index below its length is a member of the list. -/
theorem getD_mem' {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi

/-- An `if` between two `yield`s in `Id` is the `yield` of the `if`. -/
theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

/-- A sum over `range n` is the sum of `List.range n` mapped by `f`. -/
theorem sum_range_eq_list {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, ∑ k ∈ range n, f k = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, sum_range_eq_list f n]
    simp

/-- A left fold of `max` over a list from `b` is at least `b`. -/
theorem le_foldl_max (xs : List Nat) (b : Nat) : b ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => exact le_refl _
  | cons y ys ih => exact (le_max_left b y).trans (ih _)

/-- `>>=` in `Id` is application. -/
theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

/-- Running a lift then `f` runs `x`, then `f`'s run. -/
theorem run_lift_bind {m : Type → Type} [Monad m] [LawfulMonad m] {α β ε : Type} (x : m α) (f : α → ExceptT ε m β) :
    ((monadLift x : ExceptT ε m α) >>= f).run = x >>= fun a ↦ (f a).run := by
  simp only [ExceptT.run_bind, ExceptT.run_monadLift, monadLift_self, bind_map_left]

/-- Running a lift then `k`, read as an option, runs `x`, then `k`'s run read as an option. -/
theorem res_lift {m : Type → Type} [Monad m] [LawfulMonad m] {α β ε : Type} (x : m α) (k : α → ExceptT ε m β) :
    Except.toOption <$> ((monadLift x : ExceptT ε m α) >>= k).run = x >>= fun a ↦ Except.toOption <$> (k a).run := by
  rw [run_lift_bind, map_bind]

/-- Folding `acc + f k` over `List.range n` from `init` gives `init` plus the sum of `f` over `range n`. -/
theorem foldl_add_range {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ (n : ℕ) (init : M), (List.range n).foldl (fun acc k ↦ acc + f k) init = init + ∑ k ∈ range n, f k
  | 0, init => by simp
  | n + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_add_range f n init,
      sum_range_succ, add_assoc]

/-- Folding `p * f b` over `List.range n` from `c` gives `c` times the product of `f` over `range n`. -/
theorem foldl_mul_range' {R : Type} [CommMonoid R] (f : ℕ → R) : ∀ (n : ℕ) (c : R),
    (List.range n).foldl (fun p b ↦ p * f b) c = c * ∏ b ∈ range n, f b
  | 0, c => by simp
  | n + 1, c => by
    rw [List.range_succ, List.foldl_append, foldl_mul_range' f n c, prod_range_succ]
    simp [mul_assoc]

/-- `getD` after `set!` is the new value at the set index in range, else the old one. -/
theorem getD_set! {α : Type} (a : Array α) (i j : Nat) (x d : α) :
    (a.set! i x).getD j d = if i = j ∧ i < a.size then x else a.getD j d := by
  simp only [Array.set!, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; by_cases hi : i < a.size <;> simp [hi]
  · simp [h]

/-- `set!` leaves the other entries unchanged. -/
theorem getD_set!_ne {α : Type} (a : Array α) {i j : Nat} (x d : α) (h : i ≠ j) :
    (a.set! i x).getD j d = a.getD j d := by
  rw [getD_set!, ite_eq_right (fun h' => h h'.1)]

/-- The entry set in range is the new value. -/
theorem getD_set!_eq {α : Type} (a : Array α) {i : Nat} (x d : α) (h : i < a.size) :
    (a.set! i x).getD i d = x := by
  rw [getD_set!, ite_eq_left ⟨rfl, h⟩]

/-- `getD` after `push` is the pushed value at the old size, else the old entry. -/
theorem getD_push {α : Type} (a : Array α) (i : Nat) (x d : α) :
    (a.push x).getD i d = if i = a.size then x else a.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

/-- Entry `p` of an array concatenation. -/
theorem getD_append {α : Type} (a c : Array α) (p : Nat) (d : α) :
    (a ++ c).getD p d = if p < a.size then a.getD p d else c.getD (p - a.size) d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split <;> rfl

/-- `set!` keeps the size. -/
theorem size_set! {α : Type} (a : Array α) (i : Nat) (x : α) : (a.set! i x).size = a.size := by
  simp [Array.set!]

/-- `mapM` in `Id` is `map`. -/
theorem idMapM_list {α β : Type} (f : α → Id β) :
    ∀ l : List α, Id.run (l.mapM f) = l.map fun a ↦ Id.run (f a)
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, List.map_cons, ← idMapM_list f l]; rfl

/-- The powers `2^l` for `l < m`, plus one, sum to `2^m`. -/
theorem sum_two_pow_range (m : ℕ) : ∑ l ∈ range m, 2 ^ l + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, pow_succ]; omega

/-- Squaring `m` times is the power `2^m`. -/
theorem iterate_square {M : Type*} [Monoid M] (x : M) : ∀ m : ℕ, (fun y : M ↦ y * y)^[m] x = x ^ 2 ^ m
  | 0 => by rw [Function.iterate_zero_apply, pow_zero, pow_one]
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_square x m, ← pow_two, ← pow_mul, pow_succ]

/-- `forIn` in `Id` whose every step yields `g` is the left fold of `g`. -/
theorem forIn_id_yield {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (g : β → α → β) (h : ∀ a b, f a b = pure (.yield (g b a))) :
    forIn l init f = pure (l.foldl g init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => rw [List.forIn_cons, h, pure_bind, List.foldl_cons]; exact ih _

/-- `getD` at an index past an array's size is the default. -/
theorem arr_getD_ge {α : Type} (a : Array α) (d : α) {c : ℕ} (hc : a.size ≤ c) : a.getD c d = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hc]

/-- A `throw` skips what follows. -/
theorem throw_bind' {m : Type → Type} [Monad m] [LawfulMonad m] {α β ε : Type} (e : ε)
    (f : α → ExceptT ε m β) : (throw e >>= f : ExceptT ε m β) = throw e := by
  apply ExceptT.ext
  simp only [ExceptT.run_bind, ExceptT.run_throw, pure_bind]

/-- `pure` in `Id` is the value itself. -/
theorem id_pure {α : Type} (a : α) : (pure a : Id α) = a := rfl

/-- `Forall₂ R` holds of two lists numbered by `zipIdx` from the same start, with equal numbers. -/
theorem forall₂_zipIdx {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (hl : List.Forall₂ R l1 l2) :
    ∀ n, List.Forall₂ (fun x y ↦ R x.1 y.1 ∧ x.2 = y.2) (l1.zipIdx n) (l2.zipIdx n) := by
  induction hl with
  | nil => intro n; exact List.Forall₂.nil
  | cons hab _ ih =>
    intro n
    rw [List.zipIdx_cons, List.zipIdx_cons]
    exact List.Forall₂.cons ⟨hab, rfl⟩ (ih (n + 1))

/-- A word of an array of `ofFn`, any default. -/
theorem getD_ofFn' {α : Type} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split_ifs <;> rfl

/-- Folding `acc + f x` over `l` from `a` gives `a` plus the sum of `f` over `l`. -/
theorem foldl_add_eq {M α : Type} [AddCommMonoid M] (f : α → M) :
    ∀ (l : List α) (a : M), l.foldl (fun acc x ↦ acc + f x) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_add_eq f l, List.map_cons, List.sum_cons, add_assoc]

/-- Folding `acc * f k` over `List.range' s m` from `a` gives `a` times the product of `f (s + k)` over
`range m`. -/
theorem foldl_range'_mul {R : Type} [CommMonoid R] (f : ℕ → R) : ∀ (m s : ℕ) (a : R),
    (List.range' s m).foldl (fun acc k ↦ acc * f k) a = a * ∏ k ∈ range m, f (s + k)
  | 0, _, a => by simp
  | m + 1, s, a => by
    rw [List.range'_succ, List.foldl_cons, foldl_range'_mul f m (s + 1), prod_range_succ']
    simp only [add_zero]
    rw [prod_congr rfl fun k _ ↦ show f (s + 1 + k) = f (s + (k + 1)) by rw [add_assoc, add_comm 1 k], mul_assoc,
      mul_comm (f s)]

/-- Arrays of equal size whose entries agree (`getD … 0`) are equal. -/
theorem array_ext_getD {α : Type} [Zero α] {a b : Array α} (hs : a.size = b.size)
    (h : ∀ p < a.size, a.getD p 0 = b.getD p 0) : a = b := by
  refine Array.ext hs fun i h1 h2 ↦ ?_
  have := h i h1
  simpa [Array.getD_eq_getD_getElem?, h1, h2] using this

/-- An entry of `l.zipIdx n` has its first component in `l`. -/
theorem mem_of_mem_zipIdx {α : Type} : ∀ {l : List α} {n : ℕ} {x : α × ℕ}, x ∈ l.zipIdx n → x.1 ∈ l
  | [], _, _, h => by simp at h
  | a :: l, n, x, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx h)

/-- A fold that puts one entry in front of the accumulator for each element adds the list's length. -/
theorem length_foldl_cons {α β : Type} (g : List α → β → α) :
    ∀ (l : List β) (acc : List α), (l.foldl (fun acc x ↦ g acc x :: acc) acc).length = acc.length + l.length
  | [], _ => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, length_foldl_cons g l]
    simp only [List.length_cons]
    omega

/-- A successful `mapM` in `Option` keeps the length. -/
theorem length_mapM_option {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [length_mapM_option hbs]

/-- Bit `z` of a lane read by a shift and a mask is the bit of its number. -/
theorem testBit_lane (w : UInt64) (z : ℕ) (hz : z < 64) :
    (w >>> z.toUInt64 &&& 1 = 1) ↔ w.toNat.testBit z = true := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight]
  have hz' : z.toUInt64.toNat % 64 = z := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
  rw [hz', UInt64.toNat_one, Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (w.toNat >>> z) with h | h <;> simp [h]

/-- An array of a list reads as the list. -/
theorem toArray_getD {α : Type} (l : List α) (d : α) (k : Nat) : l.toArray.getD k d = l.getD k d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The entry `k < n` of `(List.range n).map f` is `f k`. -/
theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- Folding `acc * f x` over `l` from `a` gives `a` times the product of `f` over `l`. -/
theorem foldl_mul_eq {M α : Type} [CommMonoid M] (f : α → M) :
    ∀ (l : List α) (a : M), l.foldl (fun acc x ↦ acc * f x) a = a * (l.map f).prod
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_mul_eq f l, List.map_cons, List.prod_cons, mul_assoc]

/-- Folding `*` over `l` from `a` gives `a` times the product of `l`. -/
theorem foldl_mul_eq_prod {M : Type} [CommMonoid M] (l : List M) (a : M) : l.foldl (· * ·) a = a * l.prod := by
  simpa using foldl_mul_eq id l a

end Base

end
