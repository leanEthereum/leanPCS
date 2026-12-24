-- New here: the prover's `mleB` (the Rust's `eval_k`) as a fold of its table.
module

public import Pi1.Complete.Core.Rel.Holds
public import Pi1.Rounds.Mle

/-!
# `mleB` is a fold

`Spec.Pi1.Prover.mleB b w` (`eval_k`: the multilinear of `2^n` `B` coefficients at `w`, least significant variable
first) is the table's fold at `w`'s first `n` coordinates (`mleB_eq_foldAll`), hence `Σ_u eq(w, u) b_u`
(`mleB_eq_sum`, by `UniSound.foldAll_eq_sum`).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound Finset

/-- `mleB`'s step: one fold of the table on its low coordinate. -/
def mleStep (cur : Array E) (x : E) : Array E :=
  Array.ofFn (n := cur.size / 2) fun j ↦
    let (lo, hi) := (cur.getD (2 * j.val) 0, cur.getD (2 * j.val + 1) 0)
    lo + x * (lo + hi)

theorem mleB_def (b : Array K) (w : List E) :
    Spec.Pi1.Prover.mleB b w = ((w.take (log2Ceil b.size)).foldl mleStep (b.map ofK)).getD 0 0 := rfl

/-- `log2Ceil (2^n) = n`. -/
theorem log2Ceil_pow (n : ℕ) : log2Ceil (2 ^ n) = n := by
  unfold log2Ceil
  rcases n with _ | n
  · simp
  · have h1 : ¬ 2 ^ (n + 1) ≤ 1 := by
      have := Nat.one_lt_two_pow (show n + 1 ≠ 0 by omega); omega
    simp only [h1, ↓reduceIte]
    have hlog : Nat.log2 (2 ^ (n + 1) - 1) = n := by
      rw [Nat.log2_eq_iff (by have := Nat.one_lt_two_pow (show n + 1 ≠ 0 by omega); omega)]
      constructor
      · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ n)
        rw [pow_succ] at this ⊢; omega
      · omega
    omega

theorem foldl_mleStep_getD : ∀ (l : List E) (c : Array E) (m : ℕ), c.size = 2 ^ m → l.length ≤ m → ∀ i,
    (l.foldl mleStep c).getD i 0 = foldAll (fun i ↦ c.getD i 0) l i
  | [], _, _, _, _, _ => rfl
  | x :: l, c, m, hc, hl, i => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hl; omega⟩
    have hs : (mleStep c x).size = 2 ^ m := by
      simp [mleStep, hc, pow_succ]
    rw [List.foldl_cons, foldl_mleStep_getD l (mleStep c x) m hs (by simp at hl; omega) i]
    show foldAll (fun j ↦ (mleStep c x).getD j 0) l i = foldAll (foldT (fun i ↦ c.getD i 0) x) l i
    congr 1
    funext j
    unfold foldT
    by_cases hj : j < c.size / 2
    · simp [mleStep, Array.getD_eq_getD_getElem?, hj]
    · have h1 : c.size ≤ 2 * j := by rw [hc, pow_succ] at hj ⊢; omega
      have e1 : c.getD (2 * j) 0 = 0 := by simp [Array.getD_eq_getD_getElem?, h1]
      have e2 : c.getD (2 * j + 1) 0 = 0 := by
        simp [Array.getD_eq_getD_getElem?, show c.size ≤ 2 * j + 1 by omega]
      dsimp only
      rw [e1, e2]
      simp [mleStep, Array.getD_eq_getD_getElem?, hj]

/-- **`mleB` is the table's fold** at the point's first `n` coordinates. -/
theorem mleB_eq_foldAll (b : Array K) (n : ℕ) (hb : b.size = 2 ^ n) (w : List E) :
    Spec.Pi1.Prover.mleB b w = foldAll (fun i ↦ ofK (b.getD i 0)) (w.take n) 0 := by
  rw [mleB_def, hb, log2Ceil_pow, foldl_mleStep_getD (w.take n) (b.map ofK) n (by simp [hb]) (by simp) 0]
  congr 1
  funext i
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases b[i]? <;> simp [ofK_zero]

/-- **`mleB` is `Σ_u eq(w, u) b_u`**, at a point of at least `n` coordinates. -/
theorem mleB_eq_sum (b : Array K) (n : ℕ) (hb : b.size = 2 ^ n) (w : List E) (hw : n ≤ w.length) :
    Spec.Pi1.Prover.mleB b w = ∑ u ∈ range (2 ^ n), cubeEq w n u * ofK (b.getD u 0) := by
  rw [mleB_eq_foldAll b n hb, foldAll_eq_sum]
  have hl : (w.take n).length = n := by simp; omega
  rw [hl]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [zero_mul, zero_add]
  congr 1
  unfold cubeEq
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp [List.getD_eq_getElem?_getD, Finset.mem_range.mp hk]

end Pi1.Complete

end

/-- info: 'Pi1.Complete.mleB_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.mleB_eq_sum
