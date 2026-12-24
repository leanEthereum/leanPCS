-- New here: the placed rows are the run's rows, at the active positions.
module

public import Pi1.Complete.Core.Trace.Bus.Run

/-!
# The placement

`activePositions rows r` lists, without repetition, the positions `isActive` names (`mem_activePositions`,
`nodup_activePositions`), and `rowAt` names at the `k`-th of them the `k`-th row (`rowAt_get`). So the tuples of a
placed table's active rows are the tuples of the run's rows, in another order (`placed_perm`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core Pi1.Complete.Core.Trace

/-- The gap's interval: `p` lies in `[2^r − 2^(b+1), 2^r − 2^b)` iff its gap to `2^r` has `⌊log₂ (gap − 1)⌋ = b`. -/
theorem mem_block {r b p : ℕ} (hb : b < r) :
    p ∈ List.range' (2 ^ r - 2 ^ (b + 1)) (2 ^ b) ↔ p < 2 ^ r ∧ 2 ≤ 2 ^ r - p ∧ Nat.log2 (2 ^ r - p - 1) = b := by
  have h1 : 2 ^ (b + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hb
  have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  have h3 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.log2_eq_iff (by omega)]
    constructor <;> omega
  · rintro ⟨hp, hg, hl⟩
    rw [Nat.log2_eq_iff (by omega)] at hl
    refine ⟨p - (2 ^ r - 2 ^ (b + 1)), by omega, by omega⟩

/-- **The active positions** of a table of `rows ≤ 2^r` rows are the positions below `2^r` that `isActive` names. -/
theorem mem_activePositions {rows r p : ℕ} :
    p ∈ activePositions rows r ↔ p < 2 ^ r ∧ isActive p rows r = true := by
  unfold activePositions isActive
  by_cases he : rows = 2 ^ r
  · simp [he]
  · simp only [he, ↓reduceIte, List.mem_flatMap, List.mem_reverse, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨b, hb, hm⟩
      split_ifs at hm with ht
      · obtain ⟨hp, hg, hl⟩ := (mem_block hb).mp hm
        exact ⟨hp, hg, hl ▸ ht⟩
      · simp at hm
    · rintro ⟨hp, hg, ht⟩
      refine ⟨Nat.log2 (2 ^ r - p - 1), ?_, ?_⟩
      · have := (Nat.log2_lt (show 2 ^ r - p - 1 ≠ 0 by omega)).mpr (show 2 ^ r - p - 1 < 2 ^ r by omega)
        exact this
      · simp only [ht, ↓reduceIte]
        exact (mem_block ((Nat.log2_lt (by omega)).mpr (by omega))).mpr ⟨hp, hg, rfl⟩

/-- **The active positions are distinct**. -/
theorem nodup_activePositions (rows r : ℕ) : (activePositions rows r).Nodup := by
  unfold activePositions
  split_ifs with he
  · exact List.nodup_range
  · rw [List.nodup_flatMap]
    refine ⟨fun b _ ↦ ?_, ?_⟩
    · split_ifs
      · exact List.nodup_range'
      · exact List.nodup_nil
    · refine List.Nodup.pairwise_of_forall_ne (List.nodup_reverse.mpr List.nodup_range) ?_
      intro a ha b hb hab
      rw [List.mem_reverse, List.mem_range] at ha hb
      simp only [Function.onFun]
      split_ifs <;> try simp only [List.disjoint_nil_left, List.disjoint_nil_right]
      intro x hx1 hx2
      rw [List.mem_range'] at hx1 hx2
      obtain ⟨i, hi, rfl⟩ := hx1
      obtain ⟨j, hj, hij⟩ := hx2
      have ha1 : 2 ^ (a + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) ha
      have hb1 : 2 ^ (b + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hb
      rcases Nat.lt_or_gt_of_ne hab with hl | hl
      · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hl
        have e1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
        have e2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
        omega
      · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hl
        have e1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
        have e2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
        omega

/-- Setting entries keeps the size. -/
theorem size_foldl_set (L : List (ℕ × ℕ)) :
    ∀ a : Array (Option ℕ), (L.foldl (fun a x ↦ match x with | (p, k) => a.set! p (some k)) a).size = a.size := by
  induction L with
  | nil => intro a; rfl
  | cons x L ih => intro a; obtain ⟨p, k⟩ := x; rw [List.foldl_cons, ih]; simp

/-- An entry no pair names keeps its value. -/
theorem foldl_set_not_mem (q : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (a : Array (Option ℕ)), q ∉ L.map Prod.fst →
      (L.foldl (fun a x ↦ match x with | (p, k) => a.set! p (some k)) a).getD q none = a.getD q none
  | [], a, _ => rfl
  | (p, k) :: L, a, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, foldl_set_not_mem q L _ h.2]
    simp [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Ne.symm h.1]

/-- An entry a pair names, once, holds its value. -/
theorem foldl_set_mem (q k : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (a : Array (Option ℕ)), (L.map Prod.fst).Nodup → (q, k) ∈ L → q < a.size →
      (L.foldl (fun a x ↦ match x with | (p, k) => a.set! p (some k)) a).getD q none = some k
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | (p, j) :: L, a, hn, h, hq => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [foldl_set_not_mem q L _ hn.1]
      simp [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hq]
    · exact foldl_set_mem q k L _ hn.2 h (by simp [hq])

/-- **`rowAt` names the `k`-th active position's row `k`**. -/
theorem rowAt_get {rows r k : ℕ} (hk : k < (activePositions rows r).length) :
    (rowAt rows r).getD (activePositions rows r)[k] none = some k := by
  unfold rowAt
  refine foldl_set_mem _ _ _ _ ?_ ?_ ?_
  · rw [List.zipIdx_map_fst]
    exact nodup_activePositions rows r
  · rw [List.mem_iff_getElem]
    exact ⟨k, by simpa using hk, by simp⟩
  · simp only [Array.size_replicate]
    exact (mem_activePositions.mp (List.getElem_mem hk)).1

end Pi1.Complete.Core.Trace.Bus

end
