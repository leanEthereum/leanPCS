-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Kc5Circuit.Padded

/-!
# v5z's cells satisfying the circuit spell a secret (`relation_of_sat5`)

For values `w` of the cells whose gates hold on the used rows, which the **padded** wiring keeps (`CopiesP`) and which
hold the pins (`PinsIdx`), today's `Kc3Closed.relation_of_sat` applies to `wT w`: the used cells kept, every padding
cell given the constant today's circuit reads there (`1` at a random row's `X` cell reading one, `0` elsewhere).
`wT w` holds today's gates (a padding row of today's circuit, idle or random, holds its gate at those constants),
today's copies (each of today's slots holds one value: its used cells by `copiesP_used`, its padding cells the
slot's constant; a padding row's output cell is alone in its slot) and the pins. The secret is the one the input rows'
`V` cells spell, and those cells are used, so it is read off `w` itself.
-/

set_option linter.unusedSectionVars false

namespace Kc5Circuit

open PcsQuotient Kc3Closed Kc3Wiring LeanVM.Parameters

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership

/-- A padding cell's value in the transfer: `1` where today's circuit reads one, `0` elsewhere. -/
noncomputable def padVal (c : ℕ) : E := if slotOfCell (membership 22).rows c = some 1 then 1 else 0

/-- **v5z's cells moved to today's circuit**: the used cells kept, the padding cells today's constants. -/
noncomputable def wT (w : ℕ → E) (c : ℕ) : E := if c < 4 * usedR then w c else padVal c

/-- The value a slot of today's circuit holds under `wT w`: `0`, `1`, `3`, or row `r`'s `V` cell. -/
noncomputable def slotVal (w : ℕ → E) (a : ℕ) : E :=
  if a = 0 then 0 else if a = 1 then 1 else if a = 2 then ofK three else wT w (4 * (a - 3) + 3)

theorem slot_src (r j : ℕ) (hr : r < 2 ^ 22) (hj : j < 3) :
    slotOfCell (membership 22).rows (4 * r + j) =
      kSlot (if j = 0 then (closedRow r).x else if j = 1 then (closedRow r).y else (closedRow r).c) :=
  slot_cell r j hr hj

/-- **A padding row's `X`, `Y`, `C` cells read zero, one or nothing** in today's circuit. -/
theorem pad_slot {r j : ℕ} (h1 : usedR ≤ r) (h2 : r < 2 ^ 22) (hj : j < 3) :
    slotOfCell (membership 22).rows (4 * r + j) = none ∨ slotOfCell (membership 22).rows (4 * r + j) = some 0 ∨
      slotOfCell (membership 22).rows (4 * r + j) = some 1 := by
  rw [slot_src r j h2 hj]
  rcases closedRow_pad h1 h2 with h | ⟨k, h⟩
  · rw [h]; interval_cases j <;> simp [idle, kSlot]
  · rw [h]
    generalize RandomShape.of k = sh
    cases sh <;> interval_cases j <;> simp [RandomShape.row, kSlot]

theorem slotVal_row (w : ℕ → E) (r : ℕ) : slotVal w (3 + r) = wT w (4 * r + 3) := by
  unfold slotVal; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 3 + r - 3 = r by omega]

theorem wT_used {w : ℕ → E} {c : ℕ} (h : c < 4 * usedR) : wT w c = w c := by unfold wT; rw [if_pos h]

/-- **Under `wT w`, every cell of a slot of today's circuit holds the slot's value.** -/
theorem wT_slot {w : ℕ → E} (hc : CopiesP w) (hp : PinsC w) {d a : ℕ} (hd : d < 4 * 2 ^ 22)
    (h : slotOfCell (membership 22).rows d = some a) : wT w d = slotVal w a := by
  have hu := usedR_ge
  have hU := usedR_eq
  by_cases h3 : d % 4 = 3
  · have e : d = 4 * (d / 4) + 3 := by omega
    rw [e, slotOfCell_out] at h
    rw [← Option.some.inj h, slotVal_row, ← e]
  by_cases hdU : d < 4 * usedR
  · rw [wT_used hdU]
    have hk : ∀ k, 8 ≤ k → k < 11 → slotOfCell (membership 22).rows d = some (k - 8) →
        w d = w (4 * k + 2) := fun k h8 h11 hs =>
      copiesP_used hc hdU (by omega) hs (anchor_c k h8 h11)
    by_cases a0 : a = 0
    · subst a0
      rw [hk 8 (by norm_num) (by norm_num) h, hp.1]
      unfold slotVal; rw [if_pos rfl]
    by_cases a1 : a = 1
    · subst a1
      rw [hk 9 (by norm_num) (by norm_num) h, hp.2.1]
      unfold slotVal; rw [if_neg (by norm_num), if_pos rfl]
    by_cases a2 : a = 2
    · subst a2
      rw [hk 10 (by norm_num) (by norm_num) h, hp.2.2]
      unfold slotVal; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]
    · obtain ⟨r', rfl⟩ : ∃ r', a = 3 + r' := ⟨a - 3, by omega⟩
      have hr' := slot_read_row hd h3 h
      rw [slotVal_row, wT_used (by omega)]
      exact copiesP_used hc hdU (by omega) h (slotOfCell_out r')
  · unfold wT padVal
    rw [if_neg hdU]
    have e : d = 4 * (d / 4) + d % 4 := by omega
    have hps := pad_slot (r := d / 4) (j := d % 4) (by omega) (by omega) (by omega)
    rw [← e] at hps
    rcases hps with h' | h' | h'
    · rw [h'] at h; cases h
    · rw [h'] at h; obtain rfl := Option.some.inj h
      rw [h', if_neg (by simp)]; unfold slotVal; rw [if_pos rfl]
    · rw [h'] at h; obtain rfl := Option.some.inj h
      rw [h', if_pos rfl]; unfold slotVal; rw [if_neg (by norm_num), if_pos rfl]

/-- **`wT w` holds today's copies.** -/
theorem copiesIdx_wT {w : ℕ → E} (hc : CopiesP w) (hp : PinsC w) : CopiesIdx (wT w) := by
  intro c hcl
  have hsz := rows_size
  have hc' : c < 4 * (membership 22).rows.size := by rw [hsz]; exact hcl
  rcases hsl : slotOfCell (membership 22).rows c with _ | a
  · rw [sigC_eq, sigma_free _ _ cell_slots_lt hc' hsl]
  · obtain ⟨hlt, hsl'⟩ := sigma_slot _ _ cell_slots_lt hc' hsl
    rw [← sigC_eq] at hlt hsl'
    rw [wT_slot hc hp (by rw [hsz] at hlt; exact hlt) hsl', wT_slot hc hp hcl hsl]

theorem padVal_cell {r j : ℕ} (hr : r < 2 ^ 22) (hj : j < 3) :
    padVal (4 * r + j) = if kSlot (if j = 0 then (closedRow r).x else if j = 1 then (closedRow r).y
      else (closedRow r).c) = some 1 then 1 else 0 := by
  unfold padVal; rw [slot_src r j hr hj]

theorem padVal_out (r : ℕ) : padVal (4 * r + 3) = 0 := by
  unfold padVal; rw [slotOfCell_out, if_neg (fun h => by injection h with h; omega)]

/-- **`wT w` holds today's gates**, given `w`'s on the used rows. -/
theorem gatesIdx_wT {w : ℕ → E}
    (hg : ∀ r < usedR, Kc3.gate (w (4 * r)) (w (4 * r + 1)) (w (4 * r + 2)) (w (4 * r + 3)) = 0) :
    GatesIdx (wT w) := by
  intro r hr
  by_cases hU : r < usedR
  · rw [wT_used (by omega), wT_used (by omega), wT_used (by omega), wT_used (by omega)]
    exact hg r hU
  · have e : ∀ j < 4, wT w (4 * r + j) = padVal (4 * r + j) := fun j hj => by
      unfold wT; rw [if_neg (by omega)]
    have e0 := e 0 (by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), padVal_out]
    have p0 := padVal_cell (j := 0) hr (by norm_num)
    simp only [Nat.add_zero] at p0
    rw [p0, padVal_cell hr (by norm_num : 1 < 3), padVal_cell hr (by norm_num : 2 < 3)]
    rcases closedRow_pad (not_lt.mp hU) hr with h | ⟨k, h⟩
    · rw [h]; simp [idle, kSlot, Kc3.gate]
    · rw [h]
      generalize RandomShape.of k = sh
      cases sh <;> simp [RandomShape.row, kSlot, Kc3.gate]

/-- **`wT w` holds the pins.** -/
theorem pinsIdx_wT {s : Statement} {w : ℕ → E} (hp : PinsIdx s w) : PinsIdx s (wT w) := by
  intro k hk
  have hu := usedR_ge
  rw [wT_used (by omega)]
  exact hp k hk

/-- **v5z's cells satisfying its gates (on the used rows), its padded copies and its pins spell a secret of the
statement**: the secret the input rows' `V` cells spell (read `= 1`, as `PcsQuotient.inputBitsOfStack` reads them). -/
theorem relation_of_sat5 {s : Statement} {w : ℕ → E}
    (hg : ∀ r < usedR, Kc3.gate (w (4 * r)) (w (4 * r + 1)) (w (4 * r + 2)) (w (4 * r + 3)) = 0)
    (hc : CopiesP w) (hp : PinsIdx s w) :
    Relation s (secretOfInputs ((membership 22).inputs.toList.map fun r => decide (w (4 * r + 3) = 1))) := by
  have h := relation_of_sat (gatesIdx_wT hg) (copiesIdx_wT hc (pinsC_of hp)) (pinsIdx_wT hp)
  have e : ((membership 22).inputs.toList.map fun r => decide (wT w (4 * r + 3) = 1)) =
      (membership 22).inputs.toList.map fun r => decide (w (4 * r + 3) = 1) := by
    refine List.map_congr_left fun r hr => ?_
    rw [inputs_eq] at hr
    have h1 := inputs_lt r (by simpa using hr)
    have h2 := S_lt_usedR
    rw [wT_used (by omega)]
  rwa [e] at h

end Kc5Circuit
