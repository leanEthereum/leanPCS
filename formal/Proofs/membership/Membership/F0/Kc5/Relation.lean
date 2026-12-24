-- Ported from b928045d:formal/legacy/Kc5Circuit/Kc5Circuit/Relation.lean: leanVM module style, on `Spec.Membership` (the legacy Statement's names),
-- namespaces under `Membership.F0`. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Kc5.Padded

@[expose] public section

/-!
# v5c's cells satisfying the circuit spell a secret (`relation_of_sat5`)

For values `w` of the cells whose gates hold on the used rows, which the **padded** wiring keeps (`CopiesP`) and which
hold the pins (`PinsV`: the anchors' `V` cells, v5c), today's `Kc3Closed.relation_of_sat` applies to `wT w`:

* the used cells kept but for the cells of anchors `9`, `10` that differ (v5c's `Y` cells read zero, today's read the
  constants one and three: `wT` puts `1`, `3` at them, and `0` at the `V` cells, `V = Y + C + X C = 0` on
  `X = 0`, `Y = C = 1` (`3`));
* every padding cell given the constant today's circuit reads there (`1` at a random row's `X` cell reading one, `0`
  elsewhere).

`wT w` holds today's gates (a padding row of today's circuit, idle or random, holds its gate at those constants),
today's copies (each of today's slots holds one value: its used cells by `copiesP_used`, its padding cells the slot's
constant; a padding row's output cell is alone in its slot) and today's pins on the `C` cells: by the anchors' gates
(`anchor_facts`: all of an anchor's `X`, `Y` cells hold the pinned zero, so its gate carries the pin from `V` to
`C`; the zero cycle: `V = z²` on anchor `8`). The secret is the one the input rows' `V` cells spell, and those cells are
used (rows from `11` on), so it is read off `w` itself.
-/

set_option linter.unusedSectionVars false

namespace Membership.F0.Kc5Circuit

open Spec.Membership Kc3Closed Kc3Wiring LeanVM.Parameters

attribute [local irreducible] Spec.Membership.membershipBuilder Kc3Circuit.membershipBuild membershipT

/-- v5c's pins: the anchors' `V` cells hold the statement's words and the constants. -/
def PinsV (s : Statement) (w : ℕ → E) : Prop := ∀ k < 11, w (4 * k + 3) = ofK (anchorValues s.words k)

/-- A padding cell's value in the transfer: `1` where today's circuit reads one, `0` elsewhere. -/
noncomputable def padVal (c : ℕ) : E := if slotOfCell (membershipT 22).rows c = some 1 then 1 else 0

/-- **v5c's cells moved to today's circuit**: the used cells kept but for anchors `9`, `10`'s `Y` and `V` cells
(`1`, `0` and `3`, `0`), the padding cells today's constants. -/
noncomputable def wT (w : ℕ → E) (c : ℕ) : E :=
  if c = 37 then 1 else if c = 41 then ofK three else if c = 39 ∨ c = 43 then 0
  else if c < 4 * usedR then w c else padVal c

/-- The value a slot of today's circuit holds under `wT w`: `0`, `1`, `3`, or row `r`'s `V` cell. -/
noncomputable def slotVal (w : ℕ → E) (a : ℕ) : E :=
  if a = 0 then 0 else if a = 1 then 1 else if a = 2 then ofK three else wT w (4 * (a - 3) + 3)

theorem slot_cell (r j : ℕ) (hr : r < 2 ^ 22) (hj : j < 3) :
    slotOfCell (membershipT 22).rows (4 * r + j) =
      kSlot (if j = 0 then (closedRow r).x else if j = 1 then (closedRow r).y else (closedRow r).c) := by
  interval_cases j
  · exact slot_x r hr
  · exact slot_y r hr
  · exact slot_c r hr

theorem slot_src (r j : ℕ) (hr : r < 2 ^ 22) (hj : j < 3) :
    slotOfCell (membershipT 22).rows (4 * r + j) =
      kSlot (if j = 0 then (closedRow r).x else if j = 1 then (closedRow r).y else (closedRow r).c) :=
  slot_cell r j hr hj

/-- **A padding row's `X`, `Y`, `C` cells read zero, one or nothing** in today's circuit. -/
theorem pad_slot {r j : ℕ} (h1 : usedR ≤ r) (h2 : r < 2 ^ 22) (hj : j < 3) :
    slotOfCell (membershipT 22).rows (4 * r + j) = none ∨ slotOfCell (membershipT 22).rows (4 * r + j) = some 0 ∨
      slotOfCell (membershipT 22).rows (4 * r + j) = some 1 := by
  rw [slot_src r j h2 hj]
  rcases closedRow_pad h1 h2 with h | ⟨k, h⟩
  · rw [h]; interval_cases j <;> simp [idle, kSlot]
  · rw [h]
    generalize RandomShape.of k = sh
    cases sh <;> interval_cases j <;> simp [RandomShape.row, kSlot]

theorem slotVal_row (w : ℕ → E) (r : ℕ) : slotVal w (3 + r) = wT w (4 * r + 3) := by
  unfold slotVal; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 3 + r - 3 = r by omega]

theorem wT_used {w : ℕ → E} {c : ℕ} (h : c < 4 * usedR) (hn : c ≠ 37 ∧ c ≠ 39 ∧ c ≠ 41 ∧ c ≠ 43) :
    wT w c = w c := by
  unfold wT
  rw [ite_eq_right hn.1, ite_eq_right hn.2.2.1, ite_eq_right (by omega), ite_eq_left h]

theorem wT_37 (w : ℕ → E) : wT w 37 = 1 := by unfold wT; rw [ite_eq_left rfl]
theorem wT_41 (w : ℕ → E) : wT w 41 = ofK three := by unfold wT; rw [ite_eq_right (by norm_num), ite_eq_left rfl]
theorem wT_39 (w : ℕ → E) : wT w 39 = 0 := by
  unfold wT; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left (Or.inl rfl)]
theorem wT_43 (w : ℕ → E) : wT w 43 = 0 := by
  unfold wT; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left (Or.inr rfl)]

theorem wT_pad {w : ℕ → E} {c : ℕ} (h : 4 * usedR ≤ c) : wT w c = padVal c := by
  have hu := usedR_ge
  unfold wT
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The anchors' cells under v5c's pins and gates**: `X` and `Y` read zero (the zero cycle holds `z` with
`z² = V₈ = 0`), so the gate carries the pin from `V` to `C`. -/
theorem anchor_facts {s : Statement} {w : ℕ → E}
    (hg : ∀ r < usedR, Kc3.gate (w (4 * r)) (w (4 * r + 1)) (w (4 * r + 2)) (w (4 * r + 3)) = 0)
    (hc : CopiesP w) (hp : PinsV s w) (k : ℕ) (hk : k < 11) :
    w (4 * k) = 0 ∧ w (4 * k + 1) = 0 ∧ w (4 * k + 2) = ofK (anchorValues s.words k) := by
  have hu := usedR_ge
  have hz : w (4 * 8) = 0 := by
    have e1 : w (4 * 8) = w (4 * 8 + 1) :=
      copiesP_slot hc (by omega) (by omega) (pslot_x_anchor (by norm_num)) (pslot_y_anchor (by norm_num))
    have e2 : w (4 * 8) = w (4 * 8 + 2) := by
      refine copiesP_slot hc (by omega) (by omega) (pslot_x_anchor (by norm_num)) ?_
      rw [pslot_used (by omega) (by omega) (by omega)]
      exact anchor_c 8 (by norm_num) (by norm_num)
    have g := hg 8 (by omega)
    have hp8 : w (4 * 8 + 3) = 0 := by
      rw [hp 8 (by norm_num), (anchorValues_const s).1]; exact ofK_zero
    unfold Kc3.gate at g
    rw [hp8, ← e1, ← e2] at g
    rw [zero_add, CharTwo.add_self_eq_zero, zero_add] at g
    exact mul_self_eq_zero.mp g
  have hx : w (4 * k) = 0 := by
    rw [← hz]
    exact copiesP_slot hc (by omega) (by omega) (pslot_x_anchor hk) (pslot_x_anchor (by norm_num))
  have hy : w (4 * k + 1) = 0 := by
    rw [← hz]
    exact copiesP_slot hc (by omega) (by omega) (pslot_y_anchor hk) (pslot_x_anchor (by norm_num))
  refine ⟨hx, hy, ?_⟩
  have g := hg k (by omega)
  unfold Kc3.gate at g
  rw [hx, hy, zero_mul, add_zero, add_zero, add_comm] at g
  rw [← hp k hk]
  have := eq_neg_of_add_eq_zero_left g
  rw [CharTwo.neg_eq] at this
  exact this

theorem pinsC_of_v5 {s : Statement} {w : ℕ → E}
    (hg : ∀ r < usedR, Kc3.gate (w (4 * r)) (w (4 * r + 1)) (w (4 * r + 2)) (w (4 * r + 3)) = 0)
    (hc : CopiesP w) (hp : PinsV s w) : PinsC w := by
  have hv := anchorValues_const s
  refine ⟨?_, ?_, ?_⟩
  · rw [(anchor_facts hg hc hp 8 (by norm_num)).2.2, hv.1]; exact ofK_zero
  · rw [(anchor_facts hg hc hp 9 (by norm_num)).2.2, hv.2.1]; exact ofK_one
  · rw [(anchor_facts hg hc hp 10 (by norm_num)).2.2, hv.2.2]

/-- **Under `wT w`, every cell of a slot of today's circuit holds the slot's value.** -/
theorem wT_slot {w : ℕ → E} (hc : CopiesP w) (hp : PinsC w) {d a : ℕ} (hd : d < 4 * 2 ^ 22)
    (h : slotOfCell (membershipT 22).rows d = some a) : wT w d = slotVal w a := by
  have hu := usedR_ge
  have hU := usedR_eq
  by_cases h3 : d % 4 = 3
  · have e : d = 4 * (d / 4) + 3 := by omega
    rw [e, slotOfCell_out] at h
    rw [← Option.some.inj h, slotVal_row, ← e]
  by_cases hd37 : d = 37
  · subst hd37
    rw [show (37 : ℕ) = 4 * 9 + 1 from rfl, anchor_y 9 (by norm_num) (by norm_num)] at h
    rw [← Option.some.inj h, wT_37]
    unfold slotVal; rw [ite_eq_right (by norm_num), ite_eq_left rfl]
  by_cases hd41 : d = 41
  · subst hd41
    rw [show (41 : ℕ) = 4 * 10 + 1 from rfl, anchor_y 10 (by norm_num) (by norm_num)] at h
    rw [← Option.some.inj h, wT_41]
    unfold slotVal; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
  by_cases hdU : d < 4 * usedR
  · rw [wT_used hdU (by omega)]
    have hk : ∀ k, 8 ≤ k → k < 11 → slotOfCell (membershipT 22).rows d = some (k - 8) →
        w d = w (4 * k + 2) := fun k h8 h11 hs =>
      copiesP_used hc hdU (by omega) hd37 hd41 (by omega) (by omega) hs (anchor_c k h8 h11)
    by_cases a0 : a = 0
    · subst a0
      rw [hk 8 (by norm_num) (by norm_num) h, hp.1]
      unfold slotVal; rw [ite_eq_left rfl]
    by_cases a1 : a = 1
    · subst a1
      rw [hk 9 (by norm_num) (by norm_num) h, hp.2.1]
      unfold slotVal; rw [ite_eq_right (by norm_num), ite_eq_left rfl]
    by_cases a2 : a = 2
    · subst a2
      rw [hk 10 (by norm_num) (by norm_num) h, hp.2.2]
      unfold slotVal; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
    · obtain ⟨r', rfl⟩ : ∃ r', a = 3 + r' := ⟨a - 3, by omega⟩
      have hr' := slot_read_row hd h3 h
      have hr11 := slot_read_ge hdU h3 h
      rw [slotVal_row, wT_used (by omega) (by omega)]
      exact copiesP_used hc hdU (by omega) hd37 hd41 (by omega) (by omega) h (slotOfCell_out r')
  · rw [wT_pad (by omega)]
    unfold padVal
    have e : d = 4 * (d / 4) + d % 4 := by omega
    have hps := pad_slot (r := d / 4) (j := d % 4) (by omega) (by omega) (by omega)
    rw [← e] at hps
    rcases hps with h' | h' | h'
    · rw [h'] at h; cases h
    · rw [h'] at h; obtain rfl := Option.some.inj h
      rw [h', ite_eq_right (by simp)]; unfold slotVal; rw [ite_eq_left rfl]
    · rw [h'] at h; obtain rfl := Option.some.inj h
      rw [h', ite_eq_left rfl]; unfold slotVal; rw [ite_eq_right (by norm_num), ite_eq_left rfl]

/-- **`wT w` holds today's copies.** -/
theorem copiesIdx_wT {w : ℕ → E} (hc : CopiesP w) (hp : PinsC w) : CopiesIdx (wT w) := by
  intro c hcl
  have hsz := rows_size
  have hc' : c < 4 * (membershipT 22).rows.size := by rw [hsz]; exact hcl
  rcases hsl : slotOfCell (membershipT 22).rows c with _ | a
  · rw [sigC_eq, sigma_free _ _ cell_slots_lt hc' hsl]
  · obtain ⟨hlt, hsl'⟩ := sigma_slot _ _ cell_slots_lt hc' hsl
    rw [← sigC_eq] at hlt hsl'
    rw [wT_slot hc hp (by rw [hsz] at hlt; exact hlt) hsl', wT_slot hc hp hcl hsl]

theorem padVal_cell {r j : ℕ} (hr : r < 2 ^ 22) (hj : j < 3) :
    padVal (4 * r + j) = if kSlot (if j = 0 then (closedRow r).x else if j = 1 then (closedRow r).y
      else (closedRow r).c) = some 1 then 1 else 0 := by
  unfold padVal; rw [slot_src r j hr hj]

theorem padVal_out (r : ℕ) : padVal (4 * r + 3) = 0 := by
  unfold padVal; rw [slotOfCell_out, ite_eq_right (fun h => by injection h with h; omega)]

/-- **`wT w` holds today's gates**, given `w`'s on the used rows and the anchors' facts. -/
theorem gatesIdx_wT {s : Statement} {w : ℕ → E}
    (hg : ∀ r < usedR, Kc3.gate (w (4 * r)) (w (4 * r + 1)) (w (4 * r + 2)) (w (4 * r + 3)) = 0)
    (hc : CopiesP w) (hp : PinsV s w) :
    GatesIdx (wT w) := by
  have hu := usedR_ge
  intro r hr
  by_cases hU : r < usedR
  · by_cases h9 : r = 9
    · subst h9
      have f := anchor_facts hg hc hp 9 (by norm_num)
      have hv := (anchorValues_const s).2.1
      rw [wT_used (by omega) (by omega), wT_37, wT_used (by omega) (by omega), wT_39, f.1,
        f.2.2, hv, ofK_one]
      unfold Kc3.gate
      rw [zero_mul, add_zero, zero_add, CharTwo.add_self_eq_zero]
    by_cases h10 : r = 10
    · subst h10
      have f := anchor_facts hg hc hp 10 (by norm_num)
      have hv := (anchorValues_const s).2.2
      rw [wT_used (by omega) (by omega), wT_41, wT_used (by omega) (by omega), wT_43, f.1,
        f.2.2, hv]
      unfold Kc3.gate
      rw [zero_mul, add_zero, zero_add, CharTwo.add_self_eq_zero]
    · rw [wT_used (by omega) (by omega), wT_used (by omega) (by omega), wT_used (by omega) (by omega),
        wT_used (by omega) (by omega)]
      exact hg r hU
  · have e : ∀ j < 4, wT w (4 * r + j) = padVal (4 * r + j) := fun j hj => by
      rw [wT_pad (by omega)]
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

/-- **`wT w` holds the pins** (today's, on the `C` cells), by the anchors' gates. -/
theorem pinsIdx_wT {s : Statement} {w : ℕ → E}
    (hg : ∀ r < usedR, Kc3.gate (w (4 * r)) (w (4 * r + 1)) (w (4 * r + 2)) (w (4 * r + 3)) = 0)
    (hc : CopiesP w) (hp : PinsV s w) : PinsIdx s (wT w) := by
  intro k hk
  have hu := usedR_ge
  rw [wT_used (by omega) (by omega)]
  exact (anchor_facts hg hc hp k hk).2.2

/-- **v5c's cells satisfying its gates (on the used rows), its padded copies and its pins spell a secret of the
statement**: the secret the input rows' `V` cells spell (read `= 1`, `secretOfW`) hashes to `y` and the root. -/
theorem relation_of_sat5 {s : Statement} {w : ℕ → E} (hy : s.y.length = 32) (hr : s.root.length = 32)
    (hg : ∀ r < usedR, Kc3.gate (w (4 * r)) (w (4 * r + 1)) (w (4 * r + 2)) (w (4 * r + 3)) = 0)
    (hc : CopiesP w) (hp : PinsV s w) :
    (secretOfW w).y = s.y ∧ (secretOfW w).root = s.root := by
  have h := relation_of_sat hy hr (gatesIdx_wT hg hc hp) (copiesIdx_wT hc (pinsC_of_v5 hg hc hp))
    (pinsIdx_wT hg hc hp)
  have e : secretOfW (wT w) = secretOfW w := by
    unfold secretOfW vOf
    congr 1
    funext k
    have hu := usedR_ge
    have h2 := S_lt_usedR
    by_cases hk : k < qr.2.inputs.size
    · have hmem : qr.2.inputs.getD k 0 ∈ qr.2.inputs := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
        exact Array.getElem_mem hk
      have h1 := inputs_lt _ hmem
      rw [wT_used (by omega) (by omega)]
    · rw [show qr.2.inputs.getD k 0 = 0 by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]]
      rw [wT_used (by omega) (by omega)]
  rwa [e] at h

end Membership.F0.Kc5Circuit

end
