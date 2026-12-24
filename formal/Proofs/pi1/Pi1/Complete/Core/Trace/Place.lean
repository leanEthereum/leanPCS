-- New here: the placement's positions.
module

public import Spec.Pi1.Prover.Trace
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Bits

/-!
# The placement

`activePositions rows r` (`domain::active_positions`) lists `rows` positions when `rows ≤ 2^r`
(`length_activePositions`: the set bits of `rows` below `r`, `2^b` positions each), so every row `rowAt` names is an
active row (`rowAt_lt`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace

open Spec.Pi1.Prover

/-- The set bits of `n` below `r`, weighed: `n mod 2^r`. -/
theorem sum_bits (n : ℕ) : ∀ r, ((List.range r).map fun b ↦ if n.testBit b then 2 ^ b else 0).sum = n % 2 ^ r
  | 0 => by simp [Nat.mod_one]
  | r + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_bits n r, Nat.mod_pow_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ r) with h | h <;> simp [Nat.testBit_eq_decide_div_mod_eq, h]

/-- **`rows ≤ 2^r` active positions**. -/
theorem length_activePositions {rows r : ℕ} (h : rows ≤ 2 ^ r) : (activePositions rows r).length = rows := by
  unfold activePositions
  split_ifs with he
  · simp
  · have hlt : rows < 2 ^ r := Nat.lt_of_le_of_ne h he
    rw [List.length_flatMap, List.map_reverse, List.sum_reverse]
    have : ((List.range r).map fun b ↦ (if rows.testBit b then List.range' (2 ^ r - 2 ^ (b + 1)) (2 ^ b)
        else []).length) = (List.range r).map fun b ↦ if rows.testBit b then 2 ^ b else 0 := by
      apply List.map_congr_left; intro b _; split_ifs <;> simp
    rw [this, sum_bits, Nat.mod_eq_of_lt hlt]

/-- Setting an entry keeps the entries below a bound. -/
theorem foldl_set_lt (m : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (a : Array (Option ℕ)), (∀ q ∈ L, q.2 < m) →
      (∀ p k, a.getD p none = some k → k < m) →
      ∀ p k, (L.foldl (fun a x ↦ match x with | (p, k) => a.set! p (some k)) a).getD p none = some k → k < m
  | [], a, _, ha => by simpa using ha
  | (q1, q2) :: L, a, hL, ha => by
    rw [List.foldl_cons]
    refine foldl_set_lt m L _ (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)) ?_
    intro p k hk
    simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hk
    split_ifs at hk
    all_goals first
      | (simp only [Option.getD_some, Option.some.injEq] at hk; exact hk ▸ hL _ List.mem_cons_self)
      | exact ha p k (by rw [Array.getD_eq_getD_getElem?]; exact hk)
      | (simp at hk)

/-- **Every row `rowAt` names is an active row**. -/
theorem rowAt_lt {rows r p k : ℕ} (h : rows ≤ 2 ^ r) (hk : (rowAt rows r).getD p none = some k) : k < rows := by
  rw [← length_activePositions h]
  refine foldl_set_lt _ _ _ (fun q hq ↦ ?_) (fun p k hk ↦ ?_) p k hk
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zipIdx] at hi
    simpa using hi
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hk
    split_ifs at hk <;> simp at hk

end Pi1.Complete.Core.Trace

end

/-- info: 'Pi1.Complete.Core.Trace.rowAt_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.rowAt_lt
