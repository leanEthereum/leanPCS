-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Kc5Circuit.Relation

/-!
# v5c's honest cells satisfy every gate, the padded copies and the pins

v5z/v5c's prover (`crates/membership/quotient/src/v5z/prover.rs`) takes the circuit's cells (`Circuit.cells` of the
secret's inputs) on the used rows and fills every padding row with `X, Y, C` drawn and `V = Y + C + X C`
(`Randomness::derive`: the words `[x, y, c]`, the cells `[x, y, c, y + c + x c]` as `X, Y, C, V`). `cells5 w pad`
is that, `pad k` the `k`-th padding row's `(X, Y, C)`; `wH5` reads it in `E`. **v5c's anchors** `9`, `10` (the
constants one and three) read zero as `Y` and output their constant: their `Y` cells are `0` and their `V` cells `1`,
`3` (today's circuit's `Y` cells are `1`, `3` and its `V` cells `0`).

* `gates_honest5`: every gate holds, the padding rows' included (`padding_sat`);
* `copies_honest5`: the padded wiring keeps the values (a padding cell is fixed; a used cell's successor is a used
  cell of its padded slot, where the honest cells agree, `wH5_slot`, from `Kc3Closed.slot_val`);
* `pins_honest5`: the pins (the anchors' `V` cells) hold the statement's words and the constants;
* `sat_honest5`: the three together.
-/

set_option linter.unusedSectionVars false

namespace Kc5Circuit

open PcsQuotient Kc3Closed Kc3Wiring LeanVM.Parameters

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership

/-- **A padding row's gate holds**: `V = Y + C + X C`. -/
theorem padding_sat (x y c : K) : Kc3.gate (ofK x) (ofK y) (ofK c) (ofK (gateK x y c)) = 0 := gate_ofK x y c

/-- A padding row's cell `j` (`X, Y, C, V`) for its words `(X, Y, C)`. -/
def padCell (p : K × K × K) (j : ℕ) : K :=
  if j = 0 then p.1 else if j = 1 then p.2.1 else if j = 2 then p.2.2 else gateK p.1 p.2.1 p.2.2

/-- **The honest cells of v5c**: the circuit's cells on the used rows but for anchors `9`, `10`'s `Y` (`0`) and `V`
(the constant) cells, padding row `usedR + k` from `pad k`. -/
def cells5 (w : Secret) (pad : ℕ → K × K × K) (c : ℕ) : K :=
  if c < 4 * usedR then
    (if c = 37 ∨ c = 41 then 0 else if c = 39 then 1 else if c = 43 then three
      else ((membership 22).cells (membershipInputs w)).getD c 0)
  else padCell (pad (c / 4 - usedR)) (c % 4)

/-- The honest cells in `E`. -/
noncomputable def wH5 (w : Secret) (pad : ℕ → K × K × K) (c : ℕ) : E := ofK (cells5 w pad c)

/-- No random words: today's honest cells with the random rows zero, which agree with v5c's on the used rows but
for the cells of anchors `9`, `10`. -/
def noRandom : Fin randomWords → K := fun _ => 0

theorem wH5_used (w : Secret) (pad : ℕ → K × K × K) {c : ℕ} (hc : c < 4 * usedR)
    (hn : c ≠ 37 ∧ c ≠ 39 ∧ c ≠ 41 ∧ c ≠ 43) :
    wH5 w pad c = wH w noRandom c := by
  have hu := usedR_le
  unfold wH5 wH cells5 hArr
  rw [if_pos hc, if_neg (by omega), if_neg hn.2.1, if_neg hn.2.2.2,
    randomize_getD _ _ _ _ (by rw [cells_size]; omega) (by rw [rows_size]; omega)
    (by rw [rows_size]; norm_num), rows_size, if_neg (by omega)]

theorem wH5_37 (w : Secret) (pad : ℕ → K × K × K) : wH5 w pad 37 = 0 := by
  have hu := usedR_ge
  unfold wH5 cells5; rw [if_pos (by omega), if_pos (Or.inl rfl)]; exact ofK_zero

theorem wH5_41 (w : Secret) (pad : ℕ → K × K × K) : wH5 w pad 41 = 0 := by
  have hu := usedR_ge
  unfold wH5 cells5; rw [if_pos (by omega), if_pos (Or.inr rfl)]; exact ofK_zero

theorem wH5_39 (w : Secret) (pad : ℕ → K × K × K) : wH5 w pad 39 = 1 := by
  have hu := usedR_ge
  unfold wH5 cells5; rw [if_pos (by omega), if_neg (by norm_num), if_pos rfl]; exact ofK_one

theorem wH5_43 (w : Secret) (pad : ℕ → K × K × K) : wH5 w pad 43 = ofK three := by
  have hu := usedR_ge
  unfold wH5 cells5; rw [if_pos (by omega), if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]

theorem wH5_pad (w : Secret) (pad : ℕ → K × K × K) {r j : ℕ} (hr : usedR ≤ r) (hj : j < 4) :
    wH5 w pad (4 * r + j) = ofK (padCell (pad (r - usedR)) j) := by
  unfold wH5 cells5
  rw [if_neg (by omega), show (4 * r + j) / 4 = r by omega, show (4 * r + j) % 4 = j by omega]

/-- Today's honest `X` cell of an anchor is `0`. -/
theorem wH_anchor_x (w : Secret) {k : ℕ} (hk : k < 11) : wH w noRandom (4 * k) = 0 := by
  have h : slotOfCell (membership 22).rows (4 * k) = some 0 := by
    rw [slot_x k (by omega), closedRow_anchor_x hk]; rfl
  rw [slot_val w noRandom (by omega) h, valS_zero]

/-- Today's honest `Y` cell of anchors `0 … 8` is `0`. -/
theorem wH_anchor_y (w : Secret) {k : ℕ} (hk : k < 9) : wH w noRandom (4 * k + 1) = 0 := by
  have h : slotOfCell (membership 22).rows (4 * k + 1) = some 0 := by
    rw [slot_y k (by omega), closedRow_anchor_y hk]; rfl
  rw [slot_val w noRandom (by omega) h, valS_zero]

/-- **The honest cells hold every gate**, the padding rows' included. -/
theorem gates_honest5 (w : Secret) (pad : ℕ → K × K × K) : GatesIdx (wH5 w pad) := by
  have hu := usedR_ge
  intro r hr
  by_cases hU : r < usedR
  · by_cases h9 : r = 9
    · subst h9
      rw [wH5_used w pad (by omega) (by omega), wH5_37, wH5_used w pad (by omega) (by omega), wH5_39,
        wH_anchor_x w (by norm_num), (pinsC_honest w noRandom).2.1]
      unfold Kc3.gate
      simp only [zero_mul, add_zero]
      exact CharTwo.add_self_eq_zero 1
    by_cases h10 : r = 10
    · subst h10
      rw [wH5_used w pad (by omega) (by omega), wH5_41, wH5_used w pad (by omega) (by omega), wH5_43,
        wH_anchor_x w (by norm_num), (pinsC_honest w noRandom).2.2]
      unfold Kc3.gate
      simp only [zero_mul, add_zero]
      exact CharTwo.add_self_eq_zero _
    · rw [wH5_used w pad (by omega) (by omega), wH5_used w pad (by omega) (by omega),
        wH5_used w pad (by omega) (by omega), wH5_used w pad (by omega) (by omega)]
      exact gates_honest w noRandom r hr
  · have e0 := wH5_pad w pad (j := 0) (not_lt.mp hU) (by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, wH5_pad w pad (not_lt.mp hU) (by norm_num : 1 < 4), wH5_pad w pad (not_lt.mp hU) (by norm_num : 2 < 4),
      wH5_pad w pad (not_lt.mp hU) (by norm_num : 3 < 4)]
    simp only [padCell, if_true, show (1 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 0 by norm_num,
      show (2 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, if_false]
    exact padding_sat _ _ _

/-- The value of a padded slot under the honest cells: `0`, `1`, `3`, or row `r`'s `V` cell. -/
noncomputable def valS5 (w : Secret) (pad : ℕ → K × K × K) (a : ℕ) : E :=
  if a = 0 then 0 else if a = 1 then 1 else if a = 2 then ofK three else wH5 w pad (4 * (a - 3) + 3)

theorem valS5_row (w : Secret) (pad : ℕ → K × K × K) (r : ℕ) : valS5 w pad (3 + r) = wH5 w pad (4 * r + 3) := by
  unfold valS5; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 3 + r - 3 = r by omega]

/-- **A cell of a padded slot holds the slot's value.** -/
theorem wH5_slot (w : Secret) (pad : ℕ → K × K × K) {d a : ℕ} (hd : d < 4 * 2 ^ 22)
    (h : slotOfCell PR d = some a) : wH5 w pad d = valS5 w pad a := by
  have hu := usedR_ge
  by_cases h3 : d % 4 = 3
  · have e : d = 4 * (d / 4) + 3 := by omega
    rw [e, pslot_out] at h
    rw [← Option.some.inj h, valS5_row, ← e]
  by_cases hdU : d < 4 * usedR
  · by_cases hd37 : d = 37
    · subst hd37
      rw [show (37 : ℕ) = 4 * 9 + 1 from rfl, pslot_y_anchor (by norm_num)] at h
      rw [← Option.some.inj h, wH5_37]; unfold valS5; rw [if_pos rfl]
    by_cases hd41 : d = 41
    · subst hd41
      rw [show (41 : ℕ) = 4 * 10 + 1 from rfl, pslot_y_anchor (by norm_num)] at h
      rw [← Option.some.inj h, wH5_41]; unfold valS5; rw [if_pos rfl]
    have hold := h
    rw [pslot_used hdU hd37 hd41] at hold
    rw [wH5_used w pad hdU (by omega), slot_val w noRandom hd hold]
    by_cases a0 : a = 0
    · subst a0; rw [valS_zero]; unfold valS5; rw [if_pos rfl]
    by_cases a1 : a = 1
    · subst a1; rw [valS_one]; unfold valS5; rw [if_neg (by norm_num), if_pos rfl]
    by_cases a2 : a = 2
    · subst a2; rw [valS_two]; unfold valS5; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]
    · obtain ⟨r', rfl⟩ : ∃ r', a = 3 + r' := ⟨a - 3, by omega⟩
      have hr' := slot_read_row hd h3 hold
      have hr11 := slot_read_ge hdU h3 hold
      rw [valS_row, valS5_row, wH5_used w pad (by have := usedR_eq; omega) (by omega)]
  · have hnone := pslot_pad (c := d) (by omega) hd h3
    rw [hnone] at h
    simp at h

/-- **The honest cells hold the padded copies.** -/
theorem copies_honest5 (w : Secret) (pad : ℕ → K × K × K) : CopiesP (wH5 w pad) := by
  intro c hc
  by_cases hU : c < 4 * usedR
  · rcases hsl : slotOfCell PR c with _ | a
    · rw [sigP_free hc hsl]
    · obtain ⟨hlt, hsl'⟩ := sigP_used hU hsl
      rw [wH5_slot w pad (by have := usedR_le; omega) hsl', wH5_slot w pad hc hsl]
  · rw [sigP_fixed (not_lt.mp hU) hc]

/-- **The honest cells hold the pins** of the secret's statement (v5c: the anchors' `V` cells). -/
theorem pins_honest5 (w : Secret) (pad : ℕ → K × K × K) : PinsV w.statement (wH5 w pad) := by
  intro k hk
  have hu := usedR_ge
  have hv := anchorValues_const w.statement
  by_cases h9 : k = 9
  · subst h9; rw [wH5_39, hv.2.1, ofK_one]
  by_cases h10 : k = 10
  · subst h10; rw [wH5_43, hv.2.2]
  · rw [wH5_used w pad (by omega) (by omega)]
    have g := gates_honest w noRandom k (by omega)
    unfold Kc3.gate at g
    rw [wH_anchor_x w hk, wH_anchor_y w (by omega), zero_mul, add_zero, add_zero, add_comm] at g
    have := eq_neg_of_add_eq_zero_left g
    rw [CharTwo.neg_eq] at this
    rw [← this]
    exact pins_honest w noRandom k hk

/-- **Completeness of v5c's circuit**: for a secret of `s`, the honest cells hold every gate, the padded copies and
`s`'s pins, for every padding. -/
theorem sat_honest5 {s : Statement} {w : Secret} (h : Relation s w) (pad : ℕ → K × K × K) :
    GatesIdx (wH5 w pad) ∧ CopiesP (wH5 w pad) ∧ PinsV s (wH5 w pad) := by
  rw [← show w.statement = s from h]
  exact ⟨gates_honest5 w pad, copies_honest5 w pad, pins_honest5 w pad⟩

end Kc5Circuit
