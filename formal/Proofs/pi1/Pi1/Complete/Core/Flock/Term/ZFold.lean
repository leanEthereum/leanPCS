-- New here: `z` folded at the instance point, entry by entry.
module

public import Pi1.Complete.Core.Flock.Algebra
public import Pi1.Flock.Uni.Tower

/-!
# `zFold`, entry by entry

`Spec.Pi1.FlockProver.zFold z eqOuter` (the lincheck's `z` folded at the instance point): entry `c < 2^17` is
`Σ_o eqOuter[o] · bit_(c mod 64)(z[2^11 o + c / 64])` (`zFold_getD`), the loops read as folds (`zFold_eq`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Finset UniSound

/-- Bit `b` of a word, in `E`: as the lincheck's loop reads it (`word >>> b &&& 1 = 1`). -/
def bitE (word : UInt64) (b : ℕ) : E := if word >>> b.toUInt64 &&& 1 = 1 then 1 else 0

/-- `zFold`'s innermost loop: one word's bits. -/
def zBits (w : ℕ) (word : UInt64) (weight : E) (s : Array E) : Array E :=
  (List.range 64).foldl (fun s bit ↦
    if word >>> bit.toUInt64 &&& 1 = 1 then s.modify (64 * w + bit) (· + weight) else s) s

/-- `zFold`'s middle loop: one instance's words. -/
def zWords (z : Array UInt64) (o : ℕ) (weight : E) (s : Array E) : Array E :=
  (List.range (2 ^ (Keccak.logSize - packing))).foldl (fun s w ↦
    if z[2 ^ (Keccak.logSize - packing) * o + w]! ≠ 0 then
      zBits w z[2 ^ (Keccak.logSize - packing) * o + w]! weight s
    else s) s

/-- **`zFold`'s loops as folds.** -/
theorem zFold_eq (z : Array UInt64) (eqOuter : Array E) : zFold z eqOuter =
    (List.range eqOuter.size).foldl (fun s o ↦ zWords z o eqOuter[o]! s) (Array.replicate (2 ^ Keccak.logSize) 0) := by
  unfold zFold
  simp only [Id.run, FlockSound.Uni.ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure,
    bind_pure, zWords, zBits]
  rfl

theorem modify_getD (s : Array E) (j c : ℕ) (f : E → E) (hc : c < s.size) :
    (s.modify j f).getD c 0 = if j = c then f (s.getD c 0) else s.getD c 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split_ifs with h
  · subst h; simp [hc]
  · simp

theorem modify_size' (s : Array E) (j : ℕ) (f : E → E) : (s.modify j f).size = s.size := Array.size_modify

theorem bitE_zero (b : ℕ) : bitE 0 b = 0 := by
  unfold bitE
  rw [ite_eq_right]
  simp

/-- **One word's bits**: entry `c` gains `weight · bit_(c mod 64)(word)` when `c` is in word `w`. -/
theorem zBits_spec (w : ℕ) (word : UInt64) (weight : E) (s : Array E) :
    (zBits w word weight s).size = s.size ∧ ∀ c < s.size,
      (zBits w word weight s).getD c 0 = s.getD c 0 + if c / 64 = w then weight * bitE word (c % 64) else 0 := by
  suffices h : ∀ n ≤ 64, ((List.range n).foldl (fun s bit ↦
      if word >>> bit.toUInt64 &&& 1 = 1 then s.modify (64 * w + bit) (· + weight) else s) s).size = s.size ∧
      ∀ c < s.size, ((List.range n).foldl (fun s bit ↦
        if word >>> bit.toUInt64 &&& 1 = 1 then s.modify (64 * w + bit) (· + weight) else s) s).getD c 0 =
        s.getD c 0 + if c / 64 = w ∧ c % 64 < n then weight * bitE word (c % 64) else 0 by
    obtain ⟨h1, h2⟩ := h 64 le_rfl
    refine ⟨h1, fun c hc ↦ ?_⟩
    rw [zBits, h2 c hc]
    congr 1
    by_cases hw : c / 64 = w
    · rw [ite_eq_left ⟨hw, Nat.mod_lt _ (by norm_num)⟩, ite_eq_left hw]
    · rw [ite_eq_right (fun h ↦ hw h.1), ite_eq_right hw]
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set t := (List.range n).foldl (fun s bit ↦
      if word >>> bit.toUInt64 &&& 1 = 1 then s.modify (64 * w + bit) (· + weight) else s) s
    refine ⟨by split <;> simp [ih1], fun c hc ↦ ?_⟩
    have hct : c < t.size := by rw [ih1]; exact hc
    by_cases hb : word >>> n.toUInt64 &&& 1 = 1
    · rw [ite_eq_left hb, modify_getD _ _ _ _ hct, ih2 c hc]
      by_cases hj : 64 * w + n = c
      · have h1 : c / 64 = w := by omega
        have h2 : c % 64 = n := by omega
        rw [ite_eq_left hj, ite_eq_right (by omega), ite_eq_left ⟨h1, by omega⟩, h2, bitE, ite_eq_left hb]
        ring
      · rw [ite_eq_right hj]
        congr 1
        by_cases h1 : c / 64 = w
        · have h2 : c % 64 ≠ n := by omega
          exact if_congr (by omega) rfl rfl
        · simp [h1]
    · rw [ite_eq_right hb, ih2 c hc]
      congr 1
      by_cases h1 : c / 64 = w ∧ c % 64 = n
      · rw [ite_eq_right (by omega), ite_eq_left ⟨h1.1, by omega⟩, h1.2, bitE, ite_eq_right hb, mul_zero]
      · exact if_congr (by omega) rfl rfl

/-- **One instance's words**: entry `c < 2^17` gains `weight · bit_(c mod 64)(z[2^11 o + c / 64])`. -/
theorem zWords_spec (z : Array UInt64) (o : ℕ) (weight : E) (s : Array E) (hs : s.size = 2 ^ 17) :
    (zWords z o weight s).size = s.size ∧ ∀ c < s.size,
      (zWords z o weight s).getD c 0 = s.getD c 0 + weight * bitE z[2 ^ 11 * o + c / 64]! (c % 64) := by
  have hls : Keccak.logSize - packing = 11 := rfl
  suffices h : ∀ n ≤ 2 ^ 11, ((List.range n).foldl (fun s w ↦
      if z[2 ^ 11 * o + w]! ≠ 0 then zBits w z[2 ^ 11 * o + w]! weight s else s) s).size = s.size ∧
      ∀ c < s.size, ((List.range n).foldl (fun s w ↦
        if z[2 ^ 11 * o + w]! ≠ 0 then zBits w z[2 ^ 11 * o + w]! weight s else s) s).getD c 0 =
        s.getD c 0 + if c / 64 < n then weight * bitE z[2 ^ 11 * o + c / 64]! (c % 64) else 0 by
    obtain ⟨h1, h2⟩ := h (2 ^ 11) le_rfl
    refine ⟨by rw [zWords, hls]; exact h1, fun c hc ↦ ?_⟩
    rw [zWords, hls, h2 c hc, ite_eq_left (by rw [hs] at hc; omega)]
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set t := (List.range n).foldl (fun s w ↦
      if z[2 ^ 11 * o + w]! ≠ 0 then zBits w z[2 ^ 11 * o + w]! weight s else s) s
    have hct : ∀ c < s.size, c < t.size := fun c hc ↦ by rw [ih1]; exact hc
    by_cases hz : z[2 ^ 11 * o + n]! ≠ 0
    · rw [ite_eq_left hz]
      obtain ⟨b1, b2⟩ := zBits_spec n z[2 ^ 11 * o + n]! weight t
      refine ⟨by rw [b1, ih1], fun c hc ↦ ?_⟩
      rw [b2 c (hct c hc), ih2 c hc]
      by_cases h1 : c / 64 = n
      · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega), h1]
        ring
      · rw [ite_eq_right h1, add_zero]
        congr 1
        exact if_congr (by omega) rfl rfl
    · rw [ite_eq_right hz]
      refine ⟨ih1, fun c hc ↦ ?_⟩
      rw [ih2 c hc]
      congr 1
      by_cases h1 : c / 64 = n
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), h1, not_not.mp hz, bitE_zero, mul_zero]
      · exact if_congr (by omega) rfl rfl

/-- **`zFold`'s entries**: entry `c < 2^17` is `Σ_o eqOuter[o] · bit_(c mod 64)(z[2^11 o + c / 64])`. -/
theorem zFold_getD (z : Array UInt64) (eqOuter : Array E) (c : ℕ) (hc : c < 2 ^ 17) :
    (zFold z eqOuter).getD c 0 =
      ∑ o ∈ range eqOuter.size, eqOuter.getD o 0 * bitE z[2 ^ 11 * o + c / 64]! (c % 64) := by
  rw [zFold_eq]
  suffices h : ∀ n, ((List.range n).foldl (fun s o ↦ zWords z o eqOuter[o]! s)
      (Array.replicate (2 ^ Keccak.logSize) 0)).size = 2 ^ 17 ∧
      ((List.range n).foldl (fun s o ↦ zWords z o eqOuter[o]! s)
        (Array.replicate (2 ^ Keccak.logSize) 0)).getD c 0 =
      ∑ o ∈ range n, eqOuter.getD o 0 * bitE z[2 ^ 11 * o + c / 64]! (c % 64) from (h _).2
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [Keccak.logSize], ?_⟩
    simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨b1, b2⟩ := zWords_spec z n eqOuter[n]! _ ih1
    refine ⟨by rw [b1, ih1], ?_⟩
    rw [b2 c (by rw [ih1]; exact hc), ih2, Finset.sum_range_succ, Array.getElem!_eq_getD, Pi1.Flock.default_E]

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.zFold_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.zFold_getD
