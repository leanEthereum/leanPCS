-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. New here (legacy
-- b928045d:formal/legacy/UniSound/UniSound/Ids/LvLink.lean reads rows by their position the same way): `rowPosition`
-- (`Pi1.Stack`, `crates/leanvm/univariate/src/prover`'s placement of a table's executed rows) against the verifier's
-- active rows (`rowActive`, `domain.rs`'s `active_vanishing_from_bits`).
module

public import Pi1.Ids.HeapRead

@[expose] public section

/-!
# The executed rows sit at the active rows

**`active_perm`**: for a count `n ≤ 2^h`, the positions `rowPosition n h x` of the executed rows `x < n` are, up to
order, `C1`'s active rows `{y < 2^h : rowActive n h y}`. By induction on `h`: at the top bit (`rowPosition_succ`) the
rows below `2^h` are the top bit's coset when it is set, and the others are the lower count's rows shifted by `2^h`.
-/

namespace Pi1.Ids

open Pi1.Stack

/-! ## `rowPosition` at its top bit -/

theorem rpWalk_shift (n n' h : ℕ) (v : Bool) : ∀ (bs : List ℕ), (∀ b ∈ bs, b < h) →
    (∀ b ∈ bs, n.testBit b = n'.testBit b) → ∀ y,
      (rpWalk n (h + 1) v bs y).1.getD (2 ^ (h + 1) - 1) = 2 ^ h + (rpWalk n' h v bs y).1.getD (2 ^ h - 1)
  | [], _, _, y => by
    simp only [rpWalk, Option.getD_none]
    have := Nat.one_le_two_pow (n := h)
    rw [pow_succ]; omega
  | b :: bs, hb, hbit, y => by
    have hbh : b < h := hb b List.mem_cons_self
    have ih := rpWalk_shift n n' h v bs (fun b' h' ↦ hb b' (List.mem_cons_of_mem _ h'))
      (fun b' h' ↦ hbit b' (List.mem_cons_of_mem _ h'))
    simp only [rpWalk, hbit b List.mem_cons_self]
    split_ifs
    · simp only [Option.getD_some]
      have : 2 ^ (b + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hbh
      rw [pow_succ 2 h]; omega
    · exact ih _
    · exact ih _

theorem range_succ_reverse (h : ℕ) : (List.range (h + 1)).reverse = h :: (List.range h).reverse := by
  rw [List.range_succ, List.reverse_append]; rfl

theorem testBit_mod_low (n h b : ℕ) (hb : b < h) : (n % 2 ^ h).testBit b = n.testBit b := by
  rw [Nat.testBit_mod_two_pow]; simp [hb]

/-- **`rowPosition` at its top bit**, for an executed row of a count below `2^(h+1)`. -/
theorem rowPosition_succ {n h x : ℕ} (hn : n < 2 ^ (h + 1)) (hx : x < n) :
    rowPosition n (h + 1) x =
      if n.testBit h then (if x < 2 ^ h then x else 2 ^ h + rowPosition (n % 2 ^ h) h (x - 2 ^ h))
      else 2 ^ h + rowPosition (n % 2 ^ h) h x := by
  have hne : n ≠ 2 ^ (h + 1) := by omega
  have hlow : n % 2 ^ h < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)
  have hshift := rpWalk_shift n (n % 2 ^ h) h true (List.range h).reverse
    (fun b hb ↦ List.mem_range.mp (List.mem_reverse.mp hb))
    (fun b hb ↦ (testBit_mod_low n h b (List.mem_range.mp (List.mem_reverse.mp hb))).symm)
  rw [rowPosition_of_ne hne, range_succ_reverse]
  simp only [hx, decide_true, ↓reduceIte, rpWalk]
  by_cases hbit : n.testBit h = true
  · simp only [hbit, ↓reduceIte]
    split_ifs with hxh
    · simp
    · have hge : 2 ^ h ≤ n := by
        by_contra hc
        exact absurd hbit (by rw [Nat.testBit_eq_false_of_lt (by omega)]; simp)
      have hmod : n % 2 ^ h = n - 2 ^ h := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by rw [pow_succ] at hn; omega)]
      have hxl : x - 2 ^ h < n % 2 ^ h := by omega
      rw [hshift, rowPosition_of_ne (by omega)]
      simp only [hxl, decide_true, ↓reduceIte]
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    have hlt : n < 2 ^ h := by
      by_contra hc
      have : n.testBit h = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
        have h1 : n / 2 ^ h = 1 := by
          rw [Nat.div_eq_iff (Nat.two_pow_pos h)]; rw [pow_succ] at hn; constructor <;> omega
        rw [h1]
      exact hbit this
    rw [Nat.mod_eq_of_lt hlt] at hshift ⊢
    rw [hshift, rowPosition_of_ne (by omega)]
    simp only [hx, decide_true, ↓reduceIte]

/-! ## `rowActive` at its top bit -/

theorem any_range_succ (f : ℕ → Bool) (h : ℕ) : (List.range (h + 1)).any f = ((List.range h).any f || f h) := by
  rw [List.range_succ, List.any_append]; simp

theorem shiftRight_two_pow_add {h z b : ℕ} (hb : b ≤ h) : (2 ^ h + z) >>> b = 2 ^ (h - b) + z >>> b := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 2 ^ h = 2 ^ (h - b) * 2 ^ b by rw [← pow_add]; congr 1; omega, Nat.add_comm,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos b), Nat.add_comm]

/-- The upper half's rows are the lower count's. -/
theorem rowActive_upper {n h z : ℕ} (hn : n < 2 ^ (h + 1)) (hz : z < 2 ^ h) :
    rowActive n (h + 1) (2 ^ h + z) = rowActive (n % 2 ^ h) h z := by
  have hlow : n % 2 ^ h < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)
  unfold rowActive
  rw [any_range_succ]
  have e1 : (n == 2 ^ (h + 1)) = false := by simp; omega
  have e2 : (n % 2 ^ h == 2 ^ h) = false := by simp; omega
  have e3 : (n.testBit h && (2 ^ h + z) >>> h == 2 ^ (h + 1 - h) - 2) = false := by
    rw [shiftRight_two_pow_add le_rfl, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hz]
    simp
  rw [e1, e2, e3, Bool.false_or, Bool.false_or, Bool.or_false]
  have hc : ∀ b ∈ List.range h, (n.testBit b && (2 ^ h + z) >>> b == 2 ^ (h + 1 - b) - 2) =
      ((n % 2 ^ h).testBit b && z >>> b == 2 ^ (h - b) - 2) := by
    intro b hb
    have hb' := List.mem_range.mp hb
    rw [testBit_mod_low n h b hb', shiftRight_two_pow_add hb'.le]
    have h2 : 2 ^ (h + 1 - b) = 2 ^ (h - b) + 2 ^ (h - b) := by
      rw [show h + 1 - b = (h - b) + 1 by omega, pow_succ]; ring
    have h3 : 2 ≤ 2 ^ (h - b) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (h - b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    cases n.testBit b
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.true_and, beq_iff_eq]
      omega
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨b, hb, e⟩ ↦ ⟨b, hb, (hc b hb) ▸ e⟩, fun ⟨b, hb, e⟩ ↦ ⟨b, hb, (hc b hb).symm ▸ e⟩⟩

/-- The lower half's rows are all active exactly when the top bit is set. -/
theorem rowActive_lower {n h y : ℕ} (hn : n < 2 ^ (h + 1)) (hy : y < 2 ^ h) :
    rowActive n (h + 1) y = n.testBit h := by
  unfold rowActive
  rw [any_range_succ]
  have e1 : (n == 2 ^ (h + 1)) = false := by simp; omega
  have e3 : ((List.range h).any fun b ↦ n.testBit b && y >>> b == 2 ^ (h + 1 - b) - 2) = false := by
    rw [List.any_eq_false]
    intro b hb
    have hb' := List.mem_range.mp hb
    have hlt : y >>> b < 2 ^ (h - b) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b), ← pow_add]
      rw [show h - b + b = h by omega]; exact hy
    have h2 : 2 ^ (h + 1 - b) = 2 ^ (h - b) + 2 ^ (h - b) := by
      rw [show h + 1 - b = (h - b) + 1 by omega, pow_succ]; ring
    have : 2 ≤ 2 ^ (h - b) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (h - b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro _; omega
  have e4 : (y >>> h == 2 ^ (h + 1 - h) - 2) = true := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hy]; simp
  rw [e1, e3, e4, Bool.false_or, Bool.false_or, Bool.and_true]

/-! ## The executed rows' positions -/

theorem range_two_pow_succ (h : ℕ) :
    List.range (2 ^ (h + 1)) = List.range (2 ^ h) ++ (List.range (2 ^ h)).map (2 ^ h + ·) := by
  rw [pow_succ, mul_two, List.range_add]

theorem not_testBit_lt {n h : ℕ} (hn : n < 2 ^ (h + 1)) (hbit : ¬ n.testBit h = true) : n < 2 ^ h := by
  by_contra hc
  apply hbit
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have h1 : n / 2 ^ h = 1 := by
    rw [Nat.div_eq_iff (Nat.two_pow_pos h)]; rw [pow_succ] at hn; constructor <;> omega
  rw [h1]

/-- **The executed rows sit at the active rows**: `(rowPosition n h x)_{x < n}` is a permutation of `C1`'s active
rows. -/
theorem active_perm (h : ℕ) : ∀ n, n ≤ 2 ^ h →
    ((List.range n).map (rowPosition n h)).Perm ((List.range (2 ^ h)).filter (rowActive n h)) := by
  induction h with
  | zero =>
    intro n hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hn) with rfl | rfl
    · simp [rowActive]
    · have e : rowPosition 1 0 0 = 0 := rowPosition_full 0 0
      simp [rowActive, e]
  | succ h ih =>
    intro n hn
    by_cases hfull : n = 2 ^ (h + 1)
    · subst hfull
      have e1 : (List.range (2 ^ (h + 1))).map (rowPosition (2 ^ (h + 1)) (h + 1)) = List.range (2 ^ (h + 1)) := by
        rw [List.map_congr_left fun x _ ↦ rowPosition_full (h + 1) x, List.map_id']
      have e2 : (List.range (2 ^ (h + 1))).filter (rowActive (2 ^ (h + 1)) (h + 1)) = List.range (2 ^ (h + 1)) :=
        List.filter_eq_self.mpr fun y _ ↦ by simp [rowActive]
      rw [e1, e2]
    · have hlt : n < 2 ^ (h + 1) := lt_of_le_of_ne hn hfull
      have hlow : n % 2 ^ h ≤ 2 ^ h := (Nat.mod_lt _ (Nat.two_pow_pos h)).le
      have ihn := ih (n % 2 ^ h) hlow
      rw [range_two_pow_succ, List.filter_append, List.filter_map]
      have hup : (List.range (2 ^ h)).filter (rowActive n (h + 1) ∘ (2 ^ h + ·)) =
          (List.range (2 ^ h)).filter (rowActive (n % 2 ^ h) h) :=
        List.filter_congr fun z hz ↦ by
          simp only [Function.comp_apply]; exact rowActive_upper hlt (List.mem_range.mp hz)
      rw [hup]
      by_cases hbit : n.testBit h = true
      · have hge : 2 ^ h ≤ n := by
          by_contra hc
          exact absurd hbit (by rw [Nat.testBit_eq_false_of_lt (by omega)]; simp)
        have hmod : n % 2 ^ h = n - 2 ^ h := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by rw [pow_succ] at hlt; omega)]
        have hlo : (List.range (2 ^ h)).filter (rowActive n (h + 1)) = List.range (2 ^ h) :=
          List.filter_eq_self.mpr fun y hy ↦ by rw [rowActive_lower hlt (List.mem_range.mp hy)]; exact hbit
        have hr : List.range n = List.range (2 ^ h) ++ (List.range (n - 2 ^ h)).map (2 ^ h + ·) := by
          rw [← List.range_add]; congr 1; omega
        rw [hlo, hr, List.map_append, List.map_map]
        refine List.Perm.append ?_ ?_
        · have e : (List.range (2 ^ h)).map (rowPosition n (h + 1)) = (List.range (2 ^ h)).map id :=
            List.map_congr_left fun x hx ↦ by
              have hx' := List.mem_range.mp hx
              rw [rowPosition_succ hlt (by omega)]; simp [hbit, hx']
          rw [e, List.map_id]
        · have e : (List.range (n - 2 ^ h)).map (rowPosition n (h + 1) ∘ (2 ^ h + ·)) =
              ((List.range (n % 2 ^ h)).map (rowPosition (n % 2 ^ h) h)).map (2 ^ h + ·) := by
            rw [List.map_map, hmod]
            exact List.map_congr_left fun i hi ↦ by
              have hi' := List.mem_range.mp hi
              have hn' : ¬ (2 ^ h + i < 2 ^ h) := by omega
              simp only [Function.comp_apply]
              rw [rowPosition_succ hlt (by omega)]
              simp [hbit, hn', hmod]
          rw [e]
          exact ihn.map _
      · have hlt' : n < 2 ^ h := not_testBit_lt hlt hbit
        have hlo : (List.range (2 ^ h)).filter (rowActive n (h + 1)) = [] :=
          List.filter_eq_nil_iff.mpr fun y hy ↦ by
            rw [rowActive_lower hlt (List.mem_range.mp hy)]; simpa using hbit
        have e : (List.range n).map (rowPosition n (h + 1)) =
            ((List.range (n % 2 ^ h)).map (rowPosition (n % 2 ^ h) h)).map (2 ^ h + ·) := by
          rw [List.map_map, Nat.mod_eq_of_lt hlt']
          exact List.map_congr_left fun x hx ↦ by
            rw [rowPosition_succ hlt (List.mem_range.mp hx)]
            simp [hbit, Nat.mod_eq_of_lt hlt']
        rw [hlo, List.nil_append, e]
        exact ihn.map _

end Pi1.Ids

end

/-- info: 'Pi1.Ids.active_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.active_perm
