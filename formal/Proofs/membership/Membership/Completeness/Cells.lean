-- Ported from b928045d:formal/legacy/Kc3Circuit/Kc3Circuit/Honest.lean (`gates_honest`, `slot_val`, `copies_honest`,
-- `pins_honest`), b928045d:formal/legacy/Kc5Circuit/Kc5Circuit/Honest.lean (`gates_honest5`, `copies_honest5`,
-- `pins_honest5`, `sat_honest5`) and b928045d:formal/legacy/Kc5Circuit/Kc5Circuit/Deployed.lean (`sat_honest_deployed5`):
-- leanVM module style, over `K`, on the deployed circuit's own cells (`Spec.Membership.cells`, v5c's anchors), not a
-- patch of today's. Their origin, as the legacy headers gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Completeness.Iface
public import Membership.Completeness.Cells.Outputs
public import Membership.Completeness.Cells.Inputs

@[expose] public section

/-!
# The honest cells satisfy the deployed instance (`SatHonest`)

The prover's padded cells (`padCells`: the deployed circuit's cells `Spec.Membership.cells` on the used rows, padding
row `r` the drawn `X, Y, C` and `V = Y + C + X C`):

* **the gates** (`gates_honest`): a used row's `V` cell holds its gate's output on what its `X, Y, C` cells read
  (`Honest.outK_gate`); a padding row's by construction;
* **the copies** (`copies_honest`): a used cell of a slot of the padded rows holds the slot's value (`slot_val`:
  `0`, `1`, `3` or the row's output), the padded wiring keeps a used cell in its slot (`Kc5Circuit.sigP_used`) and
  fixes every padding cell (`Kc5Circuit.sigP_fixed`);
* **the pins** (`pins_honest`): anchor `k`'s `V` cell holds what its `C` cell reads: the constants `0`, `1`, `3`, or
  word `k`'s last packing row's output, Horner's rule on the bits of `y`'s or the root's wires (`horner`), which are
  the bits of the witness's `y` and root (`wire_bit`, `secretOf_eq`), so the statement's word `k` (`honest_word`);
* **`sat_honest : SatHonest`**.
-/

set_option linter.unusedSectionVars false

namespace Membership.Completeness

open Spec.Membership LeanVM.Parameters Membership.F0 Base.Ntt Membership.F0.Kc3Closed Membership.F0.Kc3Fold
  Membership.F0.Kc5Circuit Membership.F0.Kc3Bridge Membership.F0.Kc3Wiring Membership.F0.Kc3Words
  Membership.Completeness.Honest

attribute [local irreducible] Spec.Membership.membershipBuilder Kc3Circuit.membershipBuild membershipT
  Spec.Membership.membership Circuit.outputs Circuit.outputsK

namespace Honest

/-! ## The padded cells -/

theorem padCells_eq (cs padding : Array K) (c : ℕ) : padCells cs padding c =
    if c / 4 < usedR then cs.getD c 0
    else if c % 4 = 0 then padding.getD (3 * (c / 4 - usedR) + 0) 0
    else if c % 4 = 1 then padding.getD (3 * (c / 4 - usedR) + 1) 0
    else if c % 4 = 2 then padding.getD (3 * (c / 4 - usedR) + 2) 0
    else padding.getD (3 * (c / 4 - usedR) + 1) 0 + padding.getD (3 * (c / 4 - usedR) + 2) 0 +
      padding.getD (3 * (c / 4 - usedR) + 0) 0 * padding.getD (3 * (c / 4 - usedR) + 2) 0 := by
  have h : (membership logRows).usedRows = usedR := dUsed
  simp only [padCells, h]

theorem padCells_used (cs padding : Array K) {c : ℕ} (h : c / 4 < usedR) : padCells cs padding c = cs.getD c 0 := by
  rw [padCells_eq, ite_eq_left h]

/-- Padding row `k`'s cell `j`: `X, Y, C` drawn, `V = Y + C + X C`. -/
def padRow (padding : Array K) (k j : ℕ) : K :=
  if j = 0 then padding.getD (3 * k + 0) 0 else if j = 1 then padding.getD (3 * k + 1) 0
  else if j = 2 then padding.getD (3 * k + 2) 0
  else padding.getD (3 * k + 1) 0 + padding.getD (3 * k + 2) 0 + padding.getD (3 * k + 0) 0 * padding.getD (3 * k + 2) 0

theorem padCells_pad (cs padding : Array K) {r : ℕ} (h : usedR ≤ r) (j : ℕ) (hj : j < 4) :
    padCells cs padding (4 * r + j) = padRow padding (r - usedR) j := by
  rw [padCells_eq, show (4 * r + j) / 4 = r by omega, show (4 * r + j) % 4 = j by omega,
    ite_eq_right (show ¬ r < usedR by omega)]
  rfl

theorem padRow_three (padding : Array K) (k : ℕ) :
    padRow padding k 3 = gateK (padRow padding k 0) (padRow padding k 1) (padRow padding k 2) := rfl

/-- A gate on its own output holds. -/
theorem gate_gateK (x y c : K) : Membership.F1.gate x y c (gateK x y c) = 0 := by
  unfold Membership.F1.gate gateK
  rw [show y + c + x * c + y + c + x * c = (y + c + x * c) + (y + c + x * c) by ring]
  exact CharTwo.add_self_eq_zero _

/-! ## The used cells -/

/-- The source role `j < 3` of used row `r` reads. -/
def srcAt (r j : ℕ) : Src := if j = 0 then (v5cRow r).x else if j = 1 then (v5cRow r).y else (v5cRow r).c

theorem srcAt_zero (r : ℕ) : srcAt r 0 = (v5cRow r).x := rfl

theorem srcAt_one (r : ℕ) : srcAt r 1 = (v5cRow r).y := rfl

theorem srcAt_two (r : ℕ) : srcAt r 2 = (v5cRow r).c := rfl

theorem usedR_lt {r : ℕ} (hr : r < usedR) : r < 2 ^ 22 := lt_of_lt_of_le hr (usedR_le.trans (Nat.sub_le _ _))

/-- A used reading cell holds what it reads. -/
theorem cell_src (ins : List Bool) (padding : Array K) {r j : ℕ} (hr : r < usedR) (hj : j < 3) :
    padCells ((membership 22).cellsOf ins) padding (4 * r + j) = readK ((membership 22).outputsK ins) (srcAt r j) := by
  have hr' := usedR_lt hr
  unfold srcAt
  rw [padCells_used _ _ (by omega), cellsOf_src _ _ r j (by rw [drows_size]; exact hr') hj, drows_getD r hr']

/-- A used row's `V` cell holds its output. -/
theorem cell_out (ins : List Bool) (padding : Array K) {r : ℕ} (hr : r < usedR) :
    padCells ((membership 22).cellsOf ins) padding (4 * r + 3) = ((membership 22).outputsK ins).getD r 0 := by
  rw [padCells_used _ _ (by omega), cellsOf_out _ _ r (by rw [drows_size]; exact usedR_lt hr)]

/-- A used row's output is its gate's on what its reading cells read. -/
theorem out_src (ins : List Bool) {r : ℕ} (hr : r < usedR) :
    ((membership 22).outputsK ins).getD r 0 = gateK (readK ((membership 22).outputsK ins) (srcAt r 0))
      (readK ((membership 22).outputsK ins) (srcAt r 1)) (readK ((membership 22).outputsK ins) (srcAt r 2)) := by
  rw [outK_gate ins r hr, srcAt_zero, srcAt_one, srcAt_two]
  unfold gK
  rw [drows_getD r (usedR_lt hr)]

/-! ## The gates -/

/-- **The honest cells hold every gate**, the padding rows' included. -/
theorem gates_honest (ins : List Bool) (padding : Array K) (r : ℕ) :
    Membership.F1.gate (padCells ((membership 22).cellsOf ins) padding (4 * r + ((0 : Fin 4) : ℕ)))
      (padCells ((membership 22).cellsOf ins) padding (4 * r + ((1 : Fin 4) : ℕ)))
      (padCells ((membership 22).cellsOf ins) padding (4 * r + ((2 : Fin 4) : ℕ)))
      (padCells ((membership 22).cellsOf ins) padding (4 * r + ((3 : Fin 4) : ℕ))) = 0 := by
  have f0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have f1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have f2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have f3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [f0, f1, f2, f3]
  by_cases hU : r < usedR
  · rw [cell_src ins padding hU (by norm_num), cell_src ins padding hU (by norm_num),
      cell_src ins padding hU (by norm_num), cell_out ins padding hU, out_src ins hU]
    exact gate_gateK _ _ _
  · rw [padCells_pad _ _ (not_lt.mp hU) 0 (by norm_num), padCells_pad _ _ (not_lt.mp hU) 1 (by norm_num),
      padCells_pad _ _ (not_lt.mp hU) 2 (by norm_num), padCells_pad _ _ (not_lt.mp hU) 3 (by norm_num), padRow_three]
    exact gate_gateK _ _ _

/-! ## The copies -/

/-- The value of a slot of the padded rows: `0`, `1`, `3`, or row `r`'s `V` cell. -/
def slotV (f : ℕ → K) (a : ℕ) : K := if a = 0 then 0 else if a = 1 then 1 else if a = 2 then three else f (4 * (a - 3) + 3)

theorem slotV_zero (f : ℕ → K) : slotV f 0 = 0 := by unfold slotV; rw [ite_eq_left rfl]

theorem slotV_one (f : ℕ → K) : slotV f 1 = 1 := by
  unfold slotV; rw [ite_eq_right (by norm_num), ite_eq_left rfl]

theorem slotV_two (f : ℕ → K) : slotV f 2 = three := by
  unfold slotV; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]

theorem slotV_row (f : ℕ → K) (r : ℕ) : slotV f (3 + r) = f (4 * r + 3) := by
  unfold slotV
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 3 + r - 3 = r by omega]

/-- A used reading cell's slot in the padded rows is what it reads. -/
theorem pslot_src {r j : ℕ} (hr : r < usedR) (hj : j < 3) : slotOfCell PR (4 * r + j) = kSlot (srcAt r j) := by
  have hp : pRow r = v5cRow r := by unfold pRow; rw [ite_eq_left hr]
  unfold slotOfCell srcAt
  rw [show (4 * r + j) / 4 = r by omega, show (4 * r + j) % 4 = j by omega, prows_getD _ (usedR_lt hr), hp]
  interval_cases j <;> rfl

/-- **A used cell of a padded slot holds the slot's value.** -/
theorem slot_val (ins : List Bool) (padding : Array K) {d a : ℕ} (hd : d < 4 * usedR)
    (h : slotOfCell PR d = some a) :
    padCells ((membership 22).cellsOf ins) padding d = slotV (padCells ((membership 22).cellsOf ins) padding) a := by
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 4 ∧ d = 4 * r + j := ⟨d / 4, d % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hr : r < usedR := by omega
  by_cases h3 : j = 3
  · subst h3
    rw [pslot_out] at h
    obtain rfl := Option.some.inj h
    rw [slotV_row]
  · rw [pslot_src hr (by omega)] at h
    rw [cell_src ins padding hr (by omega)]
    have hb := v5c_reads hr
    have hp : pRow r = v5cRow r := by unfold pRow; rw [ite_eq_left hr]
    rw [hp] at hb
    have hs : RowBelow usedR (srcAt r j) := by
      unfold srcAt
      split_ifs
      · exact hb.1
      · exact hb.2.1
      · exact hb.2.2
    generalize srcAt r j = s at h hs
    cases s with
    | zero => obtain rfl := Option.some.inj h; rw [readK_zero, slotV_zero]
    | one => obtain rfl := Option.some.inj h; rw [readK_one, slotV_one]
    | three => obtain rfl := Option.some.inj h; rw [readK_three, slotV_two]
    | free => cases h
    | row r' =>
      obtain rfl := Option.some.inj h
      rw [readK_row, slotV_row, cell_out ins padding (hs r' rfl)]

/-- **The honest cells hold the padded copies.** -/
theorem copies_honest (ins : List Bool) (padding : Array K) {c : ℕ} (hc : c < 4 * 2 ^ 22) :
    padCells ((membership 22).cellsOf ins) padding (sigP c) = padCells ((membership 22).cellsOf ins) padding c := by
  by_cases hU : c < 4 * usedR
  · rcases hsl : slotOfCell PR c with _ | a
    · rw [sigP_free hc hsl]
    · obtain ⟨hlt, hsl'⟩ := sigP_used hU hsl
      rw [slot_val ins padding hlt hsl', slot_val ins padding hU hsl]
  · rw [sigP_fixed (not_lt.mp hU) hc]

/-! ## The packed words -/

/-- Bit `j` of public word `J` on the honest outputs: the bit its wire holds. -/
def wBit (ins : List Bool) (J j : ℕ) : Bool := readBit ((membership 22).outputs ins) ((pw.getD J []).getD j .zero)

theorem ofK_bK (b : Bool) : ofK (bK b) = bE b := by
  cases b
  · exact ofK_zero
  · exact ofK_one

theorem wire_K (ins : List Bool) (J j : ℕ) (hJ : J < 8) (hj : j < 64) :
    readK ((membership 22).outputsK ins) ((pw.getD J []).getD j .zero) = bK (wBit ins J j) := by
  unfold wBit
  refine readK_bit ins le_rfl ?_
  rw [pw_getD J j hJ hj]
  have h := wire_cases _ (wire_index_lt J j hj)
  split
  · exact h _ (List.mem_cons_self ..)
  · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- **The packing rows compute Horner's rule** on the word's bits, from bit `63` down. -/
theorem horner (ins : List Bool) (J : ℕ) (hJ : J < 8) :
    ∀ i < 63, ofK (((membership 22).outputsK ins).getD (qr.2.rows.size + 63 * J + i) 0) =
      ∑ t ∈ Finset.range (i + 2), bE (wBit ins J (62 - i + t)) * X2 ^ t := by
  have hS := size_lt_random
  have h11 := S_ge
  have hrow : ∀ i < 63, ((membership 22).outputsK ins).getD (qr.2.rows.size + 63 * J + i) 0 =
      gateK three (bK (wBit ins J (62 - i))) (readK ((membership 22).outputsK ins)
        (if i = 0 then (pw.getD J []).getD 63 .zero else .row (qr.2.rows.size + 63 * J + i - 1))) := by
    intro i hi
    rw [outK_gate ins _ (by rw [usedR_eq]; omega)]
    unfold gK
    rw [drows_getD _ (by omega), v5cRow, ite_eq_right (show ¬ qr.2.rows.size + 63 * J + i < 11 by omega),
      closedRow_packing J i hJ hi, ← wire_K ins J (62 - i) hJ (by omega)]
    show gateK (readK _ Src.three) (readK _ ((pw.getD J []).getD (62 - i) .zero))
      (readK _ (if i = 0 then (pw.getD J []).getD 63 .zero else .row (qr.2.rows.size + 63 * J + i - 1))) = _
    rw [readK_three]
  intro i
  induction i with
  | zero =>
    intro _
    rw [hrow 0 (by norm_num), ite_eq_left rfl, wire_K ins J 63 hJ (by norm_num)]
    simp only [gateK, ofK_add, ofK_mul, ofK_bK, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
      Nat.add_zero, Nat.zero_add]
    rw [← one_add_three]
    ring
  | succ i ih =>
    intro hi
    rw [hrow (i + 1) hi, ite_eq_right (by omega),
      show qr.2.rows.size + 63 * J + (i + 1) - 1 = qr.2.rows.size + 63 * J + i by omega]
    have hR : ∑ t ∈ Finset.range (i + 1 + 2), bE (wBit ins J (62 - (i + 1) + t)) * X2 ^ t =
        bE (wBit ins J (62 - (i + 1))) + X2 * ∑ t ∈ Finset.range (i + 2), bE (wBit ins J (62 - i + t)) * X2 ^ t := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have e : ∀ t ∈ Finset.range (i + 2), bE (wBit ins J (62 - (i + 1) + (t + 1))) * X2 ^ (t + 1) =
          X2 * (bE (wBit ins J (62 - i + t)) * X2 ^ t) := fun t _ => by
        rw [show 62 - (i + 1) + (t + 1) = 62 - i + t by omega, pow_succ]; ring
      rw [Finset.sum_congr rfl e, pow_zero, mul_one, add_comm]
      simp only [Nat.add_zero]
    rw [hR, gateK, ofK_add, ofK_add, ofK_mul, ofK_bK, readK_row, ih (by omega), ← one_add_three]
    ring

/-- **The last packing row of word `J` holds the number its bits spell.** -/
theorem packed (ins : List Bool) (J : ℕ) (hJ : J < 8) :
    ((membership 22).outputsK ins).getD (qr.2.rows.size + 63 * J + 62) 0 =
      K.ofBits (PcsCircuit.bitsToNat ((List.range 64).map (wBit ins J))) := by
  have hA := horner ins J hJ 62 (by norm_num)
  simp only [show 62 - 62 = 0 from rfl, Nat.zero_add] at hA
  have hp : packVal (wBit ins J) = ofK (((membership 22).outputsK ins).getD (qr.2.rows.size + 63 * J + 62) 0) := by
    rw [hA]; rfl
  rw [packVal_eq] at hp
  exact ((algebraMap K E).injective hp).symm

/-! ## The wires -/

theorem read_srcTr (a : Array Bool) (s : Src) :
    Kc3Circuit.read (fun r => a.getD r false) (srcTr s) = readBit a s := by
  cases s <;> rfl

/-- The honest outputs' bits satisfy the built rows. -/
theorem sat_bits (ins : List Bool) :
    Kc3Circuit.Sat (fun r => ((membership 22).outputs ins).getD r false) (bTr qr.2) := by
  intro r h1 h2
  have h11 : 11 ≤ r := h1
  show ((membership 22).outputs ins).getD r false = _
  rw [bTr_size] at h2
  have hS := size_lt_random
  rw [(bits_facts ins).1 r (by omega), bTr_rows_getD]
  unfold gBits
  rw [drows_getD r (by omega), v5cRow, ite_eq_right (show ¬ r < 11 by omega), closedRow_built (by omega) (by omega) h2]
  simp only [Kc3Circuit.Row.eval, rowTr, read_srcTr, Kc3Circuit.gateBits, gateBits]

/-- The wires of `y` and the root hold the bits of the secret the input rows spell, for bits satisfying the built
rows. -/
theorem wires_gen (v : ℕ → Bool) (hv : Kc3Circuit.Sat v (bTr qr.2)) (k : ℕ) (hk : k < 256) :
    Kc3Circuit.read v (srcTr (qr.1.1.getD k .zero)) =
        PcsCircuit.bitOf (PcsCircuit.secretOfBits fun k => v (qr.2.inputs.getD k 0)).y k ∧
      Kc3Circuit.read v (srcTr (qr.1.2.getD k .zero)) =
        PcsCircuit.bitOf (PcsCircuit.secretOfBits fun k => v (qr.2.inputs.getD k 0)).root k :=
  builder_facts.2.2.2.2 _ (secretOfBits_wellFormed _) v hv (secretInputs_ofBits v qr.2.inputs) k hk

/-- The secret the honest input rows spell. -/
def secretOf (ins : List Bool) : PcsCircuit.Secret :=
  PcsCircuit.secretOfBits fun k => ((membership 22).outputs ins).getD (qr.2.inputs.getD k 0) false

/-- **A wire of the public words holds the bit of the secret's `y` or root.** -/
theorem wire_bit (ins : List Bool) (J j : ℕ) (hJ : J < 8) (hj : j < 64) :
    wBit ins J j = PcsCircuit.bitOf (if J < 4 then (secretOf ins).y else (secretOf ins).root)
      (8 * (8 * (J % 4) + 7 - j / 8) + j % 8) := by
  have hw := wires_gen (fun r => ((membership 22).outputs ins).getD r false) (sat_bits ins) _ (wire_index_lt J j hj)
  unfold wBit
  rw [pw_getD J j hJ hj, ← read_srcTr]
  split
  · exact hw.1
  · exact hw.2

/-- **An input row holds its input bit.** -/
theorem input_bit (ins : List Bool) (hl : ins.length = 8480) (k : ℕ) (hk : k < 8480) :
    ((membership 22).outputs ins).getD (qr.2.inputs.getD k 0) false = ins.getD k false := by
  have hm : qr.2.inputs.getD k 0 ∈ qr.2.inputs := by
    simp [Array.getD_eq_getD_getElem?, inputs_size, hk]
  obtain ⟨h1, h2⟩ := inputs_lt _ hm
  have hS := size_lt_random
  have hrow : (membership 22).rows.getD (qr.2.inputs.getD k 0) idle =
      ⟨.row (qr.2.inputs.getD k 0), .row (qr.2.inputs.getD k 0), .row (qr.2.inputs.getD k 0)⟩ := by
    rw [drows_getD _ (by omega), v5cRow, ite_eq_right (by omega), closedRow_built (by omega) (by omega) h2]
    rcases builder_row _ h1 h2 with ⟨-, h⟩ | ⟨hn, -⟩
    · exact h
    · exact absurd hm hn
  have hreads : DReads (qr.2.inputs.getD k 0) (qr.2.inputs.getD k 0) := by
    unfold DReads
    rw [hrow]
    exact Or.inl rfl
  rw [(bits_facts ins).2.1 _ (by omega) hreads, inputsSet_input ins hl k hk]

/-- **The honest input rows spell the witness.** -/
theorem secretOf_eq {st : Statement} {w : Witness} (h : Relation st w) :
    secretOf (membershipInputs w) = ⟨w.x, w.siblings, w.directions⟩ := by
  rw [← secretOfBits_inputs h]
  unfold secretOf
  exact secretOfBits_congr fun k hk => input_bit _ (membershipInputs_length w) k hk

/-- **Packed word `J` is the statement's word `J`.** -/
theorem honest_word {st : Statement} {w : Witness} (h : Relation st w) (J : ℕ) (hJ : J < 8) :
    ((membership 22).outputsK (membershipInputs w)).getD (qr.2.rows.size + 63 * J + 62) 0 = st.words.getD J 0 := by
  rw [packed _ J hJ, words_getD st J hJ]
  have hsec := secretOf_eq h
  have hy : st.y = (secretOf (membershipInputs w)).y := by rw [hsec, secret_y h]
  have hr : st.root = (secretOf (membershipInputs w)).root := by rw [hsec, secret_root h]
  have hyl : st.y.length = 32 := by rw [hy]; exact PcsCircuit.H_length _
  have hrl : st.root.length = 32 := by rw [hr]; exact Kc3Circuit.path_length _ _ (PcsCircuit.H_length _) _
  have hlen : (((if J < 4 then st.y else st.root).drop (8 * (J % 4))).take 8).length = 8 := by
    have : (if J < 4 then st.y else st.root).length = 32 := by split <;> assumption
    simp only [List.length_take, List.length_drop, this]
    omega
  refine congrArg K.ofBits ?_
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 64
  · rw [PcsCircuit.bitsToNat_testBit, beNat_testBit _ hlen t ht, take_drop_getD _ (8 * (J % 4)) (7 - t / 8) (by omega),
      mapRange_getD _ _ _ _ ht, wire_bit _ J t hJ ht, ← hy, ← hr,
      ← bitOf_eq _ (8 * (J % 4) + (7 - t / 8)) (t % 8) (Nat.mod_lt _ (by norm_num)),
      show 8 * (8 * (J % 4) + 7 - t / 8) + t % 8 = 8 * (8 * (J % 4) + (7 - t / 8)) + t % 8 by omega]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt64 _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (beNat_lt (le_of_eq hlen))
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ## The pins -/

/-- An anchor's output is what its `C` cell reads. -/
theorem out_anchor (ins : List Bool) {k : ℕ} (hk : k < 11) :
    ((membership 22).outputsK ins).getD k 0 = readK ((membership 22).outputsK ins) (closedRow k).c := by
  have hu := usedR_ge
  rw [out_src ins (show k < usedR by omega), srcAt_zero, srcAt_one, srcAt_two, v5cRow, ite_eq_left hk]
  show gateK (readK _ Src.zero) (readK _ Src.zero) (readK _ (closedRow k).c) = _
  rw [readK_zero, gateK]
  ring

/-- **The honest cells hold the statement's pins** (the anchors' `V` cells). -/
theorem pins_honest {st : Statement} {w : Witness} (h : Relation st w) (padding : Array K) {k : ℕ} (hk : k < 11) :
    padCells ((membership 22).cellsOf (membershipInputs w)) padding (4 * k + 3) = anchorValues st.words k := by
  have hu := usedR_ge
  rw [cell_out _ padding (by omega), out_anchor _ hk, closedRow_anchor hk]
  have hv := anchorValues_const st
  by_cases h8 : k < 8
  · rw [anchorRow_c k h8, show anchorValues st.words k = st.words.getD k 0 by
      unfold anchorValues; rw [ite_eq_left (show k < publicWords from h8)]]
    rw [readK_row]
    exact honest_word h k h8
  · rw [show (anchorRow k).c = sources.getD k .zero from rfl, sources_ge (show 8 ≤ k by omega)]
    rcases (by omega : k = 8 ∨ k = 9 ∨ k = 10) with rfl | rfl | rfl
    · rw [hv.1, show [Src.zero, Src.one, Src.three].getD (8 - 8) Src.zero = .zero from rfl, readK_zero]
    · rw [hv.2.1, show [Src.zero, Src.one, Src.three].getD (9 - 8) Src.zero = .one from rfl, readK_one]
    · rw [hv.2.2, show [Src.zero, Src.one, Src.three].getD (10 - 8) Src.zero = .three from rfl, readK_three]

end Honest

/-! ## The deployed instance -/

/-- **The honest cells satisfy the deployed instance**: for a witness of a statement and any padding words, the
padded cells of the circuit's cells hold every gate, the padded wiring's copies and the pins at the statement's
pinned values. -/
theorem sat_honest : SatHonest := by
  intro st w h padding
  refine ⟨fun r => ?_, fun c => ?_, fun k => ?_⟩
  · show Membership.F1.gate (padCells (cells (membership logRows) w) padding (idx (r, 0)))
      (padCells (cells (membership logRows) w) padding (idx (r, 1)))
      (padCells (cells (membership logRows) w) padding (idx (r, 2)))
      (padCells (cells (membership logRows) w) padding (idx (r, 3))) = 0
    rw [idx_eq, idx_eq, idx_eq, idx_eq]
    exact Honest.gates_honest (membershipInputs w) padding (rowIdx r)
  · have e : idx (deployedParams.wiring.σ c) = sigP (idx c) := Kc5Deployed.idx_sigma5 c
    show padCells (cells (membership logRows) w) padding (idx (deployedParams.wiring.σ c)) =
      padCells (cells (membership logRows) w) padding (idx c)
    rw [e]
    exact Honest.copies_honest (membershipInputs w) padding (idx_lt c)
  · show padCells (cells (membership logRows) w) padding (idx (Membership.F0.wiring.pinCell k)) = anchorValues st.words k.val
    rw [idx_pinCell]
    exact Honest.pins_honest h padding k.isLt

end Membership.Completeness

/-- info: 'Membership.Completeness.sat_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.sat_honest

end
