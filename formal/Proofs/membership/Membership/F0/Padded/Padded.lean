-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Chi.Order

@[expose] public section

/-!
# v5c's padding rows and wiring (`half::padded_sigma`)

v5z/v5c (`docs/membership.md` §2, §3) take the circuit `membershipT 22` and
make every row from its `usedRows` on (the idle rows and the `16` random rows' places) a **padding row**: its four
cells are fixed points of the wiring, the other cells keep their cyclic order
(`crates/membership/quotient/src/half.rs`, `padded_sigma`).

**v5c's anchors** read `(zero, zero, s_k)` for every public word and constant (`membershipT`'s anchors `9` and `10`,
the constants one and three, also read them as `Y`): `pRow r` below `11` is `⟨zero, zero, (closedRow r).c⟩`. So the
only cells whose slot differs from `membershipT`'s are the `Y` cells `37` and `41` of anchors `9` and `10`
(slots `1` and `2` in `membershipT`, slot `0` here).

Here the padded wiring is **the Statement's `wiring` of the padded rows** (`PR`): a free cell joins no slot (a fixed
point), a padding row's `V` cell is alone in its slot (no used row reads a padding row), and each other slot keeps
its used cells in cell order, its output cell first: the Rust's splice of the padding cells out of `membershipT`'s
cycles. `SigmaEq.lean` proves the two equal (`paddedSigma_eq`; on the deployed circuit, `paddedSigma_agree`).

For the deployed circuit (`usedR = S + 504` rows used, `S` the builder's rows):

* `PR` read row by row (`prows_getD`: `pRow r` below `2^22`);
* `sigP` is `ChiWiring`'s cyclic successor in each slot of the padded rows (`sigP_eq`), **fixes every padding cell**
  (`sigP_fixed`), keeps a used cell used and in its padded slot (`sigP_used`), and fixes an anchor's `V` cell
  (`sigP_anchor_out`: nothing reads an anchor);
* values `σ` keeps (`CopiesP`) are constant on the used cells of each padded slot (`copiesP_slot`), and on those of
  `membershipT`'s slots but for the cells `37`, `41` (`copiesP_used`).
-/

namespace Membership.F0.PaddedCircuit

open Spec.Membership ChiClosed ChiWiring Spec.Field LeanPcs.Field

attribute [local irreducible] Spec.Membership.membershipBuilder ChiCircuit.membershipBuild membershipT

/-! ## The definitions -/

/-- A padding row's sources: its `X`, `Y`, `C` cells read nothing. -/
def freeRow : Row := ⟨.free, .free, .free⟩

/-! ## The deployed circuit's padded rows -/

/-- The rows the deployed circuit's gates use: the builder's rows and the `504` packing rows (`3,878,615`). -/
def usedR : ℕ := qr.2.rows.size + 504

/-- `usedR` is the number of built rows plus `504`. -/
theorem usedR_eq : usedR = qr.2.rows.size + 504 := rfl

/-- `usedR` is at most `2^22 - 16`. -/
theorem usedR_le : usedR ≤ 2 ^ 22 - 16 := (le_of_eq usedR_eq).trans size_lt_random

/-- `usedR` is at least `11`. -/
theorem usedR_ge : 11 ≤ usedR := S_ge.trans ((Nat.le_add_right _ 504).trans (le_of_eq usedR_eq.symm))

/-- The built rows are fewer than `usedR`. -/
theorem S_lt_usedR : qr.2.rows.size < usedR := (Nat.lt_add_of_pos_right (by norm_num)).trans_le (le_of_eq usedR_eq.symm)

theorem finish_usedRows (logRows : ℕ) (pub : List (List Src)) (b : Builder) :
    (finishT logRows pub b).usedRows = (ChiBridge.qrun (pub.mapM packWord) b).2.rows.size := rfl

/-- **The deployed circuit's `usedRows`.** -/
theorem usedRows_eq : (membershipT 22).usedRows = usedR := by
  rw [membership_eq, finish_usedRows, run_pw, usedR_eq]
  simp only [Array.size_append, List.size_toArray, length_packAll_pw]

/-- **v5c's anchors**: `(zero, zero, s_k)` (`membershipT`'s `C` source kept), every other used row `membershipT`'s. -/
def v5cRow (r : ℕ) : Row := if r < 11 then ⟨.zero, .zero, (closedRow r).c⟩ else closedRow r

/-- Row `r` of the padded rows: v5c's below `usedR`, free above. -/
def pRow (r : ℕ) : Row := if r < usedR then v5cRow r else freeRow

/-- **v5c's rows**: v5c's circuit rows below `usedR`, every later row free (its cells padding cells). -/
def PR : Array Row := Array.ofFn (n := 2 ^ 22) fun r => pRow r

attribute [irreducible] PR

/-- There are `2^22` padded rows. -/
theorem prows_size : PR.size = 2 ^ 22 := by
  unfold PR; rw [Array.size_ofFn]

/-- Padded row `r < 2^22` is `pRow r`. -/
theorem prows_getD (r : ℕ) (hr : r < 2 ^ 22) : PR.getD r idle = pRow r := by
  unfold PR
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hr, Option.getD_some]

/-- A padding row of `membershipT` is idle or a random row. -/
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

/-! ## v5c's anchors -/

/-- From index `8` on, the sources are the constants `0`, `1`, `3`. -/
theorem sources_ge {k : ℕ} (h8 : 8 ≤ k) :
    sources.getD k .zero = [Src.zero, Src.one, Src.three].getD (k - 8) .zero := by
  unfold sources
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp

/-- Anchors `0 … 8` read zero as `Y` in `membershipT` too (the constants one and three, anchors `9`, `10`, read
themselves). -/
theorem closedRow_anchor_y {k : ℕ} (hk : k < 9) : (closedRow k).y = .zero := by
  rw [closedRow_anchor (by omega)]
  by_cases h8 : k < 8
  · have hc : sources.getD k .zero = .row (qr.2.rows.size + 63 * k + 62) := anchorRow_c k h8
    unfold anchorRow
    simp only [hc]
    rw [ite_eq_right (by simp)]
  · have e : k = 8 := by omega
    subst e
    unfold anchorRow
    simp only [sources_ge (by norm_num : 8 ≤ 8)]
    rfl

theorem closedRow_anchor_x {k : ℕ} (hk : k < 11) : (closedRow k).x = .zero := by
  rw [closedRow_anchor hk]; rfl

theorem pRow_anchor {k : ℕ} (hk : k < 11) : pRow k = ⟨.zero, .zero, (closedRow k).c⟩ := by
  unfold pRow v5cRow
  rw [ite_eq_left (lt_of_lt_of_le hk usedR_ge), ite_eq_left hk]

theorem pRow_ge {r : ℕ} (h1 : 11 ≤ r) (h2 : r < usedR) : pRow r = closedRow r := by
  unfold pRow v5cRow
  rw [ite_eq_left h2, ite_eq_right (by omega)]

/-- v5c's row equals `membershipT`'s but at anchors `9`, `10`'s `Y` source. -/
theorem pRow_eq {r : ℕ} (hr : r < usedR) (h9 : r ≠ 9) (h10 : r ≠ 10) : pRow r = closedRow r := by
  by_cases h : r < 11
  · rw [pRow_anchor h]
    have hx := closedRow_anchor_x h
    have hy := closedRow_anchor_y (k := r) (by omega)
    cases hr' : closedRow r with
    | mk x y c => rw [hr'] at hx hy; simp only at hx hy; rw [hx, hy]
  · exact pRow_ge (by omega) hr

/-- A used padded row reads only rows below `usedR`. -/
theorem v5c_reads {r : ℕ} (hr : r < usedR) :
    RowBelow usedR (pRow r).x ∧ RowBelow usedR (pRow r).y ∧ RowBelow usedR (pRow r).c := by
  have hb := closedRow_reads r
  rw [← usedR_eq] at hb
  by_cases h : r < 11
  · rw [pRow_anchor h]
    exact ⟨rowBelow_const (Or.inl rfl), rowBelow_const (Or.inl rfl), hb.2.2⟩
  · rw [pRow_ge (by omega) hr]; exact hb

theorem pslots_lt : ∀ r < PR.size, ∀ a,
    (kSlot (PR.getD r idle).x = some a ∨ kSlot (PR.getD r idle).y = some a ∨
      kSlot (PR.getD r idle).c = some a) → a < PR.size + 3 := by
  intro r hr a ha
  rw [prows_size] at hr ⊢
  rw [prows_getD r hr] at ha
  by_cases hU : r < usedR
  · have hb := v5c_reads hU
    rcases ha with h | h | h
    · exact kSlot_lt hb.1 h
    · exact kSlot_lt hb.2.1 h
    · exact kSlot_lt hb.2.2 h
  · simp [pRow, hU, freeRow, kSlot] at ha

/-- Every slot of a padded cell is below `PR.size + 3`. -/
theorem pcell_slots_lt : ∀ c < 4 * PR.size, ∀ a, slotOfCell PR c = some a → a < PR.size + 3 := by
  intro c hc a h
  unfold slotOfCell at h
  have hr : c / 4 < PR.size := by omega
  by_cases h0 : c % 4 = 0
  · rw [ite_eq_left h0] at h; exact pslots_lt _ hr a (Or.inl h)
  rw [ite_eq_right h0] at h
  by_cases h1 : c % 4 = 1
  · rw [ite_eq_left h1] at h; exact pslots_lt _ hr a (Or.inr (Or.inl h))
  rw [ite_eq_right h1] at h
  by_cases h2 : c % 4 = 2
  · rw [ite_eq_left h2] at h; exact pslots_lt _ hr a (Or.inr (Or.inr h))
  rw [ite_eq_right h2] at h
  cases h; omega

/-! ## The padded σ -/

/-- The padded wiring (`half::padded_sigma`, v5c) as an array. -/
def paddedSigma : Array ℕ := Spec.Membership.wiring 22 PR

/-- The padded wiring as a function (irreducible: unfolding it would evaluate the circuit). -/
irreducible_def sigP (c : ℕ) : ℕ := paddedSigma.getD c 0

/-- **The padded σ is the joins' of the padded rows.** -/
theorem sigP_eq : sigP = sig ((joins PR PR.size).foldl (fun st p => PcsCircuit.join st p.1 p.2) (joins₀ PR.size)) := by
  funext c
  rw [sigP_def, paddedSigma, wiring_eq_joins 22 _ prows_size pslots_lt, sig]

/-- The slot of padded row `r`'s `V` cell is `3 + r`. -/
theorem pslot_out (r : ℕ) : slotOfCell PR (4 * r + 3) = some (3 + r) := by
  unfold slotOfCell
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (4 * r + 3) / 4 = r by omega]

/-- **A used cell's slot is `membershipT`'s**, but for the `Y` cells `37`, `41` of anchors `9`, `10`. -/
theorem pslot_used {c : ℕ} (hc : c < 4 * usedR) (h37 : c ≠ 37) (h41 : c ≠ 41) :
    slotOfCell PR c = slotOfCell (membershipT 22).rows c := by
  have hu := usedR_le
  have hr : c / 4 < 2 ^ 22 := by omega
  have h' : c / 4 < usedR := by omega
  unfold slotOfCell
  rw [prows_getD _ hr, rows_getD _ hr]
  by_cases hne : c / 4 = 9 ∨ c / 4 = 10
  · -- the cells of anchors `9`, `10`: only the `Y` cell differs
    have hx : pRow (c / 4) = ⟨(closedRow (c / 4)).x, .zero, (closedRow (c / 4)).c⟩ := by
      rw [pRow_anchor (by omega)]
      rw [closedRow_anchor_x (by omega)]
    rw [hx]
    have hy : c % 4 ≠ 1 := by omega
    simp only [ite_eq_right hy]
  · rw [pRow_eq h' (by omega) (by omega)]

/-- Anchors `9`, `10`'s `Y` cells are on the zero slot. -/
theorem pslot_y_anchor {k : ℕ} (hk : k < 11) : slotOfCell PR (4 * k + 1) = some 0 := by
  have hr : k < 2 ^ 22 := by omega
  unfold slotOfCell
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (4 * k + 1) / 4 =
      k by omega, prows_getD _ hr, pRow_anchor hk]
  rfl

/-- Anchors' `X` cells are on the zero slot. -/
theorem pslot_x_anchor {k : ℕ} (hk : k < 11) : slotOfCell PR (4 * k) = some 0 := by
  have hr : k < 2 ^ 22 := by omega
  unfold slotOfCell
  rw [ite_eq_left (by omega), show 4 * k / 4 = k by omega, prows_getD _ hr, pRow_anchor hk]
  rfl

/-- A padding row's `X`, `Y`, `C` cells read nothing. -/
theorem pslot_pad {c : ℕ} (h1 : 4 * usedR ≤ c) (h2 : c < 4 * 2 ^ 22) (h3 : c % 4 ≠ 3) : slotOfCell PR c = none := by
  have hr : c / 4 < 2 ^ 22 := by omega
  have h' : ¬ c / 4 < usedR := by omega
  unfold slotOfCell
  rw [prows_getD _ hr]
  simp only [pRow, ite_eq_right h']
  simp only [freeRow, kSlot]
  split_ifs <;> first | rfl | omega

/-- **Nothing reads an anchor**: a reading cell of a used row reads a row from `11` on. -/
theorem slot_read_ge {d r : ℕ} (hd : d < 4 * usedR) (h3 : d % 4 ≠ 3)
    (h : slotOfCell (membershipT 22).rows d = some (3 + r)) : 11 ≤ r := by
  have hu := usedR_le
  have hr : d / 4 < 2 ^ 22 := by omega
  unfold slotOfCell at h
  rw [rows_getD _ hr] at h
  have key : ∀ s : Src, (∀ r', s = .row r' → 11 ≤ r') → kSlot s = some (3 + r) → 11 ≤ r := by
    intro s hs h
    cases s with
    | zero => simp only [kSlot, Option.some.injEq] at h; omega
    | one => simp only [kSlot, Option.some.injEq] at h; omega
    | three => simp only [kSlot, Option.some.injEq] at h; omega
    | free => simp [kSlot] at h
    | row r'' =>
      simp only [kSlot, Option.some.injEq] at h
      have e : r'' = r := by omega
      subst e
      exact hs r'' rfl
  have hO : ∀ s : Src, (∀ r', s = .row r' → 11 ≤ r' ∧ (d / 4 < 11 ∨ r' < d / 4)) → ∀ r', s = .row r' → 11 ≤ r' :=
    fun s hs r' e => (hs r' e).1
  have hO' : ∀ s : Src, (∀ r', s = .row r' → 11 ≤ r') → ∀ r', s = .row r' → 11 ≤ r' := fun s hs => hs
  rcases closedRow_order (d / 4) with ⟨h11, -, -, hrow⟩ | ⟨hx, hy, hc⟩
  · rw [hrow] at h
    have hk : ∀ r', Src.row (d / 4) = .row r' → 11 ≤ r' := fun r' e => by injection e with e; omega
    by_cases h0 : d % 4 = 0
    · rw [ite_eq_left h0] at h; exact key _ hk h
    rw [ite_eq_right h0] at h
    by_cases h1 : d % 4 = 1
    · rw [ite_eq_left h1] at h; exact key _ hk h
    rw [ite_eq_right h1] at h
    by_cases h2 : d % 4 = 2
    · rw [ite_eq_left h2] at h; exact key _ hk h
    omega
  · by_cases h0 : d % 4 = 0
    · rw [ite_eq_left h0] at h; exact key _ (hO _ hx) h
    rw [ite_eq_right h0] at h
    by_cases h1 : d % 4 = 1
    · rw [ite_eq_left h1] at h; exact key _ (hO _ hy) h
    rw [ite_eq_right h1] at h
    by_cases h2 : d % 4 = 2
    · rw [ite_eq_left h2] at h; exact key _ (hO _ hc) h
    omega

/-- A cell in row `r`'s slot is `r`'s output cell, or a used cell reading a used row (from `11` on). -/
theorem pslot_row {d r : ℕ} (hd : d < 4 * 2 ^ 22) (h : slotOfCell PR d = some (3 + r)) :
    d = 4 * r + 3 ∨ (d < 4 * usedR ∧ r < usedR ∧ 11 ≤ r) := by
  by_cases h3 : d % 4 = 3
  · have e : d = 4 * (d / 4) + 3 := by omega
    rw [e, pslot_out] at h
    have := Option.some.inj h
    left; omega
  · right
    by_cases hU : d < 4 * usedR
    · by_cases h37 : d = 37 ∨ d = 41
      · exfalso
        rcases h37 with rfl | rfl
        · rw [show (37 : ℕ) = 4 * 9 + 1 from rfl, pslot_y_anchor (by norm_num)] at h
          exact absurd (Option.some.inj h) (by omega)
        · rw [show (41 : ℕ) = 4 * 10 + 1 from rfl, pslot_y_anchor (by norm_num)] at h
          exact absurd (Option.some.inj h) (by omega)
      · rw [pslot_used hU (by omega) (by omega)] at h
        have h1 := slot_read_row hd h3 h
        exact ⟨hU, by rw [usedR_eq]; exact h1, slot_read_ge hU h3 h⟩
    · have hnone := pslot_pad (c := d) (by omega) hd h3
      rw [hnone] at h
      simp at h

/-- `sigP` maps cells to cells. -/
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
    rcases pslot_row hlt hsl with h | ⟨-, h, -⟩
    · omega
    · omega
  · rw [sigP_eq, sigma_free _ _ pcell_slots_lt hc' (pslot_pad h1 h2 h3)]

/-- **σ keeps a used cell used, in its padded slot.** -/
theorem sigP_used {c a : ℕ} (hc : c < 4 * usedR) (h : slotOfCell PR c = some a) :
    sigP c < 4 * usedR ∧ slotOfCell PR (sigP c) = some a := by
  have hu := usedR_le
  have hc' : c < 4 * PR.size := by rw [prows_size]; omega
  obtain ⟨hlt, hsl⟩ := sigma_slot _ _ pcell_slots_lt hc' h
  rw [← sigP_eq] at hlt hsl
  rw [prows_size] at hlt
  have hU : sigP c < 4 * usedR := by
    by_contra hU
    by_cases h3 : sigP c % 4 = 3
    · have e : sigP c = 4 * (sigP c / 4) + 3 := by omega
      rw [e, pslot_out] at hsl
      rw [← hsl] at h
      rcases pslot_row (by omega) h with h' | ⟨-, h', -⟩ <;> omega
    · rw [pslot_pad (by omega) hlt h3] at hsl; cases hsl
  exact ⟨hU, hsl⟩

/-- A cell joined to no slot is fixed. -/
theorem sigP_free {c : ℕ} (hc : c < 4 * 2 ^ 22) (h : slotOfCell PR c = none) : sigP c = c := by
  have hc' : c < 4 * PR.size := by rw [prows_size]; exact hc
  rw [sigP_eq, sigma_free _ _ pcell_slots_lt hc' h]

/-- **σ fixes an anchor's `V` cell**: its slot holds no other cell, nothing reads an anchor. -/
theorem sigP_anchor_out {r : ℕ} (hr : r < 11) : sigP (4 * r + 3) = 4 * r + 3 := by
  have hu := usedR_ge
  have hc' : 4 * r + 3 < 4 * PR.size := by rw [prows_size]; omega
  obtain ⟨hlt, hsl⟩ := sigma_slot _ _ pcell_slots_lt hc' (pslot_out r)
  rw [← sigP_eq] at hlt hsl
  rw [prows_size] at hlt
  rcases pslot_row hlt hsl with h | ⟨-, -, h⟩
  · exact h
  · omega

/-! ## Values σ keeps -/

/-- **v5c's copies**: the padded σ keeps the values. -/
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

/-- **Two used cells of one of `membershipT`'s slots hold one value**, but for the `Y` cells `37`, `41`. -/
theorem copiesP_used {w : ℕ → E} (hc : CopiesP w) {c d a : ℕ} (hcl : c < 4 * usedR) (hdl : d < 4 * usedR)
    (hc37 : c ≠ 37) (hc41 : c ≠ 41) (hd37 : d ≠ 37) (hd41 : d ≠ 41)
    (h1 : slotOfCell (membershipT 22).rows c = some a) (h2 : slotOfCell (membershipT 22).rows d = some a) :
    w c = w d := by
  have hu := usedR_le
  rw [← pslot_used hcl hc37 hc41] at h1
  rw [← pslot_used hdl hd37 hd41] at h2
  exact copiesP_slot hc (by omega) (by omega) h1 h2

end Membership.F0.PaddedCircuit

end
