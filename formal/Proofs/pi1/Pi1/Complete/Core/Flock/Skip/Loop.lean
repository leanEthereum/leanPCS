-- New here: the coset values' loop as sums.
module

public import Pi1.Complete.Core.Flock.Skip.Defs
public import Pi1.Complete.Core.Flock.Skip.Poly

/-!
# The coset values' loop

`cvLoop` (the prover's `cosetValues` with its tables given) as sums (`cvLoop_eq`): entry `i` is
`Σ_(w < N) [word w nonzero] rest[w] · Σ_(j < 8) [byte j nonzero] low[j] (products[…] + table[…][i])`. The loops are
folds in `Id` (`ite_pure_yield`, `List.forIn_pure_yield_eq_foldl`); a fold of `set!`s adds at each index
(`addFold_get`), a fold of guarded such folds sums the guarded terms (`guardFold_get`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore.Skip

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.FlockProver Finset

theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (x y : β) :
    (if c then (pure (ForInStep.yield x) : Id (ForInStep β)) else pure (ForInStep.yield y)) =
      pure (ForInStep.yield (if c then x else y)) := by
  split <;> rfl

/-! ## Folds of `set!` -/

section Folds

variable {α : Type} [AddCommMonoid α] [Inhabited α]

theorem addFold_size (g : Nat → α) (u : Array α) :
    ∀ m, ((List.range m).foldl (fun b k ↦ b.set! k (b[k]! + g k)) u).size = u.size
  | 0 => rfl
  | m + 1 => by
    rw [show List.range (m + 1) = List.range m ++ [m] from List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Array.size_set!, addFold_size g u m]

/-- **A fold of `set!`s adds `g k` at each index `k < m`.** -/
theorem addFold_get (g : Nat → α) (u : Array α) :
    ∀ m, m ≤ u.size → ∀ k, ((List.range m).foldl (fun b k ↦ b.set! k (b[k]! + g k)) u)[k]! =
      if k < m then u[k]! + g k else u[k]!
  | 0, _, k => by simp
  | m + 1, hm, k => by
    rw [show List.range (m + 1) = List.range m ++ [m] from List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    have hs : m < ((List.range m).foldl (fun b k ↦ b.set! k (b[k]! + g k)) u).size := by
      rw [addFold_size]; omega
    by_cases hk : k = m
    · subst hk
      rw [Array.getElem!_set!_self _ _ _ hs, addFold_get g u k (by omega) k]
      simp
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hk), addFold_get g u m (by omega) k]
      by_cases hkm : k < m
      · simp [hkm, show k < m + 1 by omega]
      · simp [hkm, show ¬ k < m + 1 by omega]

/-- **A fold of guarded folds of `set!`s** over an array of `8` entries sums the guarded terms. -/
theorem guardFold_get (cond : Nat → Prop) [DecidablePred cond] (h : Nat → Nat → α) (u : Array α)
    (hu : u.size = 8) : ∀ J, (((List.range J).foldl (fun b j ↦ if cond j then
        (List.range 8).foldl (fun b i ↦ b.set! i (b[i]! + h j i)) b else b) u).size = 8) ∧
      ∀ i < 8, ((List.range J).foldl (fun b j ↦ if cond j then
        (List.range 8).foldl (fun b i ↦ b.set! i (b[i]! + h j i)) b else b) u)[i]! =
        u[i]! + ∑ j ∈ range J, (if cond j then h j i else 0)
  | 0 => ⟨hu, fun i _ ↦ by simp⟩
  | J + 1 => by
    obtain ⟨hs, hg⟩ := guardFold_get cond h u hu J
    rw [show List.range (J + 1) = List.range J ++ [J] from List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · split
      · rw [addFold_size, hs]
      · exact hs
    · rw [Finset.sum_range_succ]
      split
      · rw [addFold_get _ _ 8 (by rw [hs]) i]
        simp only [hi, ↓reduceIte]
        rw [hg i hi, add_assoc]
      · rw [hg i hi, add_zero]

end Folds

/-! ## The loop -/

/-- **A word's inner sum** at the coset node `i`: its nonzero bytes' terms. -/
def uSum (a b c : Array UInt64) (table : Array (Array K)) (products low : Array K) (w i : Nat) : K :=
  ∑ j ∈ range 8, if byteOf a[w]! j + byteOf b[w]! j + byteOf c[w]! j ≠ 0 then
    low[j]! * (products[65536 * i + 256 * byteOf a[w]! j + byteOf b[w]! j]! + (table[byteOf c[w]! j]!)[i]!) else 0

theorem replicate_getElem! {α : Type} [Inhabited α] (x : α) {n i : Nat} (hi : i < n) :
    (Array.replicate n x)[i]! = x := by
  rw [getElem!_pos (Array.replicate n x) i (by simpa using hi), Array.getElem_replicate]

/-- **`cosetValues`' loop as sums.** -/
theorem cvLoop_eq (N : Nat) (a b c : Array UInt64) (table : Array (Array K)) (products low : Array K)
    (rest : Array E) :
    cvLoop N a b c table products low rest = (List.range 8).map fun i ↦ ∑ w ∈ range N,
      if a[w]! ||| b[w]! ||| c[w]! ≠ 0 then scaleK rest[w]! (uSum a b c table products low w i) else 0 := by
  unfold cvLoop
  simp only [List.forIn_pure_yield_eq_foldl, Id.run_pure, pure_bind, ite_pure_yield]
  have houter := guardFold_get (α := E) (fun (w : Nat) ↦ a[w]! ||| b[w]! ||| c[w]! ≠ 0)
    (fun (w i : Nat) ↦ scaleK rest[w]! ((List.range 8).foldl (fun u j ↦
      if byteOf a[w]! j + byteOf b[w]! j + byteOf c[w]! j ≠ 0 then
        (List.range 8).foldl (fun u i ↦ u.set! i (u[i]! + low[j]! *
          (products[65536 * i + 256 * byteOf a[w]! j + byteOf b[w]! j]! + (table[byteOf c[w]! j]!)[i]!))) u
      else u) (Array.replicate 8 0))[i]!) (Array.replicate 8 0) (by simp) N
  have hinner := fun (w : Nat) ↦ guardFold_get (α := K) (fun (j : Nat) ↦ byteOf a[w]! j + byteOf b[w]! j + byteOf c[w]! j ≠ 0)
    (fun (j i : Nat) ↦ low[j]! * (products[65536 * i + 256 * byteOf a[w]! j + byteOf b[w]! j]! + (table[byteOf c[w]! j]!)[i]!))
    (Array.replicate 8 0) (by simp) 8
  apply List.ext_getElem
  · simp only [Array.length_toList, List.length_map, List.length_range]
    exact houter.1
  · intro i h1 h2
    have hi : i < 8 := by simpa using h2
    rw [List.getElem_map, List.getElem_range, Array.getElem_toList, ← getElem!_pos _ i (by
      simpa using h1)]
    erw [houter.2 i hi]
    rw [replicate_getElem! _ hi, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split
    · erw [(hinner w).2 i hi]
      rw [replicate_getElem! _ hi, zero_add]
      rfl
    · rfl

end Pi1.Complete.FlockCore.Skip

end
