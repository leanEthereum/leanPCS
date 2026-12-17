-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Kc3Circuit

/-!
# v5z's padding rows and wiring (`half::padded_sigma`)

v5z (`docs/membership/V5Z.md` §1) keeps today's circuit `PcsQuotient.membership 22` and makes every row from its
`usedRows` on (the idle rows and the `16` random rows' places) a **padding row**: its four cells are fixed points of
the wiring, the other cells keep their cyclic order (`crates/membership/quotient/src/half.rs`, `padded_sigma`).

Here the padded wiring is **the Statement's `wiring` of the rows with every padding row free** (`paddedRows`,
`paddedSigma`): a free cell joins no slot (a fixed point), a padding row's `V` cell is alone in its slot (no used row
reads a padding row), and each other slot keeps its used cells in cell order, its output cell first: the Rust's
splice of the padding cells out of today's cycles. `kc5-dump-circuit` checks the two equal on `membership()`.

For the deployed circuit (`usedR = S + 504` rows used, `S` the builder's rows):

* `paddedRows` read row by row (`prows_getD`: `pRow r`, `closedRow r` below `usedR`, free above);
* `sigP` (`paddedSigma` as a function) is `Kc3Wiring`'s cyclic successor in each slot of the padded rows
  (`sigP_eq`), **fixes every padding cell** (`sigP_fixed`), and keeps a used cell used and in its slot of today's
  circuit (`sigP_used`);
* values `σ` keeps (`CopiesP`) are constant on the used cells of each of today's slots (`copiesP_used`).
-/

set_option linter.unusedSectionVars false

namespace Kc5Circuit

open PcsQuotient Kc3Closed Kc3Wiring LeanVM.Parameters

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership

/-! ## The definitions, for any circuit -/

/-- A padding row's sources: its `X`, `Y`, `C` cells read nothing. -/
def freeRow : Row := ⟨.free, .free, .free⟩

/-- **v5z's rows**: the circuit's rows below `usedRows`, every later row free (its cells padding cells). -/
def paddedRows (c : Circuit) : Array Row :=
  Array.ofFn (n := c.rows.size) fun r => if r.val < c.usedRows then c.rows.getD r.val idle else freeRow

/-- **v5z's wiring** (`half::padded_sigma`): the Statement's wiring of `paddedRows`. -/
def paddedSigma (c : Circuit) : Array ℕ := wiring c.logRows (paddedRows c)

theorem paddedRows_size (c : Circuit) : (paddedRows c).size = c.rows.size := by
  unfold paddedRows; rw [Array.size_ofFn]

theorem paddedRows_getD (c : Circuit) (r : ℕ) (hr : r < c.rows.size) :
    (paddedRows c).getD r idle = if r < c.usedRows then c.rows.getD r idle else freeRow := by
  unfold paddedRows
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hr, Option.getD_some,
    Array.getElem?_eq_getElem hr]
  rfl

/-! ## The deployed circuit's padded rows -/

/-- The rows the deployed circuit's gates use: the builder's rows and the `504` packing rows (`3,878,615`). -/
def usedR : ℕ := qr.2.rows.size + 504

theorem usedR_eq : usedR = qr.2.rows.size + 504 := rfl

theorem usedR_le : usedR ≤ 2 ^ 22 - 16 := (le_of_eq usedR_eq).trans size_lt_random

theorem usedR_ge : 11 ≤ usedR := S_ge.trans ((Nat.le_add_right _ 504).trans (le_of_eq usedR_eq.symm))

theorem S_lt_usedR : qr.2.rows.size < usedR := (Nat.lt_add_of_pos_right (by norm_num)).trans_le (le_of_eq usedR_eq.symm)

theorem logRows_eq : (membership 22).logRows = 22 := by rw [membership_eq]; rfl

theorem finish_usedRows (logRows : ℕ) (pub : List (List Src)) (b : Builder) :
    (finish logRows pub b).usedRows = (Kc3Bridge.qrun (pub.mapM packWord) b).2.rows.size := rfl

/-- **The deployed circuit's `usedRows`.** -/
theorem usedRows_eq : (membership 22).usedRows = usedR := by
  rw [membership_eq, finish_usedRows, run_pw, usedR_eq]
  simp only [Array.size_append, List.size_toArray, length_packAll_pw]

/-- Row `r` of the padded rows: today's below `usedR`, free above. -/
def pRow (r : ℕ) : Row := if r < usedR then closedRow r else freeRow

/-- The padded rows of the deployed circuit. -/
abbrev PR : Array Row := paddedRows (membership 22)

theorem prows_size : PR.size = 2 ^ 22 := by
  rw [paddedRows_size, rows_size]

theorem prows_getD (r : ℕ) (hr : r < 2 ^ 22) : PR.getD r idle = pRow r := by
  have hr' : r < (membership 22).rows.size := by rw [rows_size]; exact hr
  rw [paddedRows_getD _ r hr', usedRows_eq, rows_getD r hr]
  rfl

/-- A padding row of today's circuit is idle or a random row. -/
theorem closedRow_pad {r : ℕ} (h1 : usedR ≤ r) (h2 : r < 2 ^ 22) :
    closedRow r = idle ∨ ∃ k, closedRow r = (RandomShape.of k).row := by
  have hu := usedR_ge
  have hU := usedR_eq
  by_cases hR : 2 ^ 22 - 16 ≤ r
  · exact Or.inr ⟨_, closedRow_random (by omega) hR⟩
  · left
    rw [closedRow_pack (by omega) hR (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [length_packAll_pw]; omega)]
    rfl

/-- The slots a source reading rows below `usedR` names are below `2^22 + 3`. -/
theorem kSlot_lt {s : Src} {a : ℕ} (hs : RowBelow usedR s) (h : kSlot s = some a) : a < 2 ^ 22 + 3 := by
  have := usedR_le
  cases s with
  | zero => cases h; omega
  | one => cases h; omega
  | three => cases h; omega
  | free => cases h
  | row r' => cases h; have := hs r' rfl; omega

theorem pslots_lt : ∀ r < PR.size, ∀ a,
    (kSlot (PR.getD r idle).x = some a ∨ kSlot (PR.getD r idle).y = some a ∨
      kSlot (PR.getD r idle).c = some a) → a < PR.size + 3 := by
  intro r hr a ha
  rw [prows_size] at hr ⊢
  rw [prows_getD r hr] at ha
  unfold pRow at ha
  split at ha
  · have hb := closedRow_reads r
    rcases ha with h | h | h
    · exact kSlot_lt hb.1 h
    · exact kSlot_lt hb.2.1 h
    · exact kSlot_lt hb.2.2 h
  · simp [freeRow, kSlot] at ha

theorem pcell_slots_lt : ∀ c < 4 * PR.size, ∀ a, slotOfCell PR c = some a → a < PR.size + 3 := by
  intro c hc a h
  unfold slotOfCell at h
  have hr : c / 4 < PR.size := by omega
  by_cases h0 : c % 4 = 0
  · rw [if_pos h0] at h; exact pslots_lt _ hr a (Or.inl h)
  rw [if_neg h0] at h
  by_cases h1 : c % 4 = 1
  · rw [if_pos h1] at h; exact pslots_lt _ hr a (Or.inr (Or.inl h))
  rw [if_neg h1] at h
  by_cases h2 : c % 4 = 2
  · rw [if_pos h2] at h; exact pslots_lt _ hr a (Or.inr (Or.inr h))
  rw [if_neg h2] at h
  cases h; omega

/-! ## The padded σ -/

/-- The padded wiring as a function (irreducible: unfolding it would evaluate the circuit). -/
irreducible_def sigP (c : ℕ) : ℕ := (paddedSigma (membership 22)).getD c 0

/-- **The padded σ is the joins' of the padded rows.** -/
theorem sigP_eq : sigP = sig ((joins PR PR.size).foldl (fun st p => PcsCircuit.join st p.1 p.2) (joins₀ PR.size)) := by
  funext c
  rw [sigP_def, paddedSigma, logRows_eq, wiring_eq_joins 22 _ prows_size pslots_lt, sig]

theorem pslot_out (r : ℕ) : slotOfCell PR (4 * r + 3) = some (3 + r) := by
  unfold slotOfCell
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (4 * r + 3) / 4 = r by omega]

/-- **A used cell's slot is today's.** -/
theorem pslot_used {c : ℕ} (hc : c < 4 * usedR) : slotOfCell PR c = slotOfCell (membership 22).rows c := by
  have hu := usedR_le
  have hr : c / 4 < 2 ^ 22 := by omega
  have h' : c / 4 < usedR := by omega
  unfold slotOfCell
  rw [prows_getD _ hr, rows_getD _ hr]
  simp only [pRow, if_pos h']

/-- A padding row's `X`, `Y`, `C` cells read nothing. -/
theorem pslot_pad {c : ℕ} (h1 : 4 * usedR ≤ c) (h2 : c < 4 * 2 ^ 22) (h3 : c % 4 ≠ 3) : slotOfCell PR c = none := by
  have hr : c / 4 < 2 ^ 22 := by omega
  have h' : ¬ c / 4 < usedR := by omega
  unfold slotOfCell
  rw [prows_getD _ hr]
  simp only [pRow, if_neg h']
  simp only [freeRow, kSlot]
  split_ifs <;> first | rfl | omega

/-- A cell in row `r`'s slot is `r`'s output cell, or a used cell reading a used row. -/
theorem pslot_row {d r : ℕ} (hd : d < 4 * 2 ^ 22) (h : slotOfCell PR d = some (3 + r)) :
    d = 4 * r + 3 ∨ (d < 4 * usedR ∧ r < usedR) := by
  by_cases h3 : d % 4 = 3
  · have e : d = 4 * (d / 4) + 3 := by omega
    rw [e, pslot_out] at h
    have := Option.some.inj h
    left; omega
  · right
    by_cases hU : d < 4 * usedR
    · refine ⟨hU, ?_⟩
      rw [pslot_used hU] at h
      exact slot_read_row hd h3 h
    · rw [pslot_pad (by omega) hd h3] at h; cases h

theorem sigP_lt {c : ℕ} (hc : c < 4 * 2 ^ 22) : sigP c < 4 * 2 ^ 22 := by
  have hc' : c < 4 * PR.size := by rw [prows_size]; exact hc
  have := sigma_lt _ _ pcell_slots_lt hc'
  rw [← sigP_eq, prows_size] at this
  exact this

/-- **σ fixes every padding cell.** -/
theorem sigP_fixed {c : ℕ} (h1 : 4 * usedR ≤ c) (h2 : c < 4 * 2 ^ 22) : sigP c = c := by
  have hc' : c < 4 * PR.size := by rw [prows_size]; exact h2
  by_cases h3 : c % 4 = 3
  · have e : c = 4 * (c / 4) + 3 := by omega
    have hs : slotOfCell PR c = some (3 + c / 4) := by rw [e, pslot_out]; congr 2; omega
    obtain ⟨hlt, hsl⟩ := sigma_slot _ _ pcell_slots_lt hc' hs
    rw [← sigP_eq] at hlt hsl
    rw [prows_size] at hlt
    rcases pslot_row hlt hsl with h | ⟨-, h⟩
    · omega
    · omega
  · rw [sigP_eq, sigma_free _ _ pcell_slots_lt hc' (pslot_pad h1 h2 h3)]

/-- **σ keeps a used cell used, in its slot of today's circuit.** -/
theorem sigP_used {c a : ℕ} (hc : c < 4 * usedR) (h : slotOfCell (membership 22).rows c = some a) :
    sigP c < 4 * usedR ∧ slotOfCell (membership 22).rows (sigP c) = some a := by
  have hu := usedR_le
  have hc' : c < 4 * PR.size := by rw [prows_size]; omega
  rw [← pslot_used hc] at h
  obtain ⟨hlt, hsl⟩ := sigma_slot _ _ pcell_slots_lt hc' h
  rw [← sigP_eq] at hlt hsl
  rw [prows_size] at hlt
  have hU : sigP c < 4 * usedR := by
    by_contra hU
    by_cases h3 : sigP c % 4 = 3
    · have e : sigP c = 4 * (sigP c / 4) + 3 := by omega
      rw [e, pslot_out] at hsl
      rw [← hsl] at h
      rcases pslot_row (by omega) h with h' | ⟨-, h'⟩ <;> omega
    · rw [pslot_pad (by omega) hlt h3] at hsl; cases hsl
  exact ⟨hU, by rw [← pslot_used hU]; exact hsl⟩

/-- A used cell's σ, when it reads nothing, is itself. -/
theorem sigP_free {c : ℕ} (hc : c < 4 * 2 ^ 22) (h : slotOfCell PR c = none) : sigP c = c := by
  have hc' : c < 4 * PR.size := by rw [prows_size]; exact hc
  rw [sigP_eq, sigma_free _ _ pcell_slots_lt hc' h]

/-! ## Values σ keeps -/

/-- **v5z's copies**: the padded σ keeps the values. -/
def CopiesP (w : ℕ → E) : Prop := ∀ c < 4 * 2 ^ 22, w (sigP c) = w c

theorem copiesP_iter {w : ℕ → E} (hc : CopiesP w) (c : ℕ) (hcl : c < 4 * 2 ^ 22) :
    ∀ k, w (PcsCircuit.iter sigP k c) = w c := by
  intro k
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    show w (PcsCircuit.iter sigP k (sigP c)) = w c
    rw [ih _ (sigP_lt hcl), hc c hcl]

/-- **Two cells of one padded slot hold one value.** -/
theorem copiesP_slot {w : ℕ → E} (hc : CopiesP w) {c d a : ℕ} (hcl : c < 4 * 2 ^ 22) (hdl : d < 4 * 2 ^ 22)
    (h1 : slotOfCell PR c = some a) (h2 : slotOfCell PR d = some a) : w c = w d := by
  have hsz := prows_size
  obtain ⟨k, hk⟩ := slot_reach _ _ pcell_slots_lt (by rw [hsz]; exact hcl) (by rw [hsz]; exact hdl) h1 h2
  rw [← sigP_eq] at hk
  rw [← hk, copiesP_iter hc c hcl k]

/-- **Two used cells of one of today's slots hold one value.** -/
theorem copiesP_used {w : ℕ → E} (hc : CopiesP w) {c d a : ℕ} (hcl : c < 4 * usedR) (hdl : d < 4 * usedR)
    (h1 : slotOfCell (membership 22).rows c = some a) (h2 : slotOfCell (membership 22).rows d = some a) :
    w c = w d := by
  have hu := usedR_le
  rw [← pslot_used hcl] at h1
  rw [← pslot_used hdl] at h2
  exact copiesP_slot hc (by omega) (by omega) h1 h2

end Kc5Circuit
