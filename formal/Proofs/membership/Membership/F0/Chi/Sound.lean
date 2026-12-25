-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Chi.Cells
public import Membership.F0.Chi.Words

@[expose] public section

/-!
# Cells satisfying the relation spell a secret of the statement

For values `w` of the cells of `membershipT 22` whose gates (`GatesIdx`), copies (`CopiesIdx`) and pins
(`PinsIdx s`) hold:

1. every built row's `V` cell holds a bit, the gate's output on bits of what it reads (`built_bit`; an input row
   reads its own output, so `v² = v`): the bits `vOf w` satisfy `ChiCircuit`'s rows (`sat_vOf`), and so the wires of
   `y` and of the root hold the bits of `Secret.y` and `Secret.root` of the secret the input bits spell
   (`builder_facts`);
2. the packing rows hold Horner's rule on those wires (`pack_acc`), so the anchors' pins say that the packed words,
   the numbers the wires spell, are the statement's words (`word_bit`), bit for bit the bytes of `y` and of the root;
3. hence **`relation_of_sat`**: the secret the input rows' `V` cells spell (read `= 1`, `secretOfW`) hashes to the
   statement's `y` and root.
-/

namespace Membership.F0.ChiClosed

open Spec.Membership ChiBridge ChiWords Spec.Field

attribute [local irreducible] Spec.Membership.membershipBuilder ChiCircuit.membershipBuild membershipT

variable {w : ℕ → E} {s : Statement}

/-- The bits the `V` cells hold (`= 1`). -/
def vOf (w : ℕ → E) (r : ℕ) : Bool := decide (w (4 * r + 3) = 1)

/-- A bit cell. -/
def IsBit (a : E) : Prop := a = 0 ∨ a = 1

theorem valE_bit {src : Src} (h : src = .zero ∨ src = .one ∨ ∃ r', src = .row r' ∧ IsBit (w (4 * r' + 3))) :
    valE w src = bE (ChiCircuit.read (vOf w) (srcTr src)) := by
  rcases h with rfl | rfl | ⟨r', rfl, hb⟩
  · simp [valE, bE, srcTr, ChiCircuit.read]
  · simp [valE, bE, srcTr, ChiCircuit.read]
  · simp only [valE, srcTr, ChiCircuit.read, vOf]
    exact bE_bit _ hb

theorem srcs_not_free {r : ℕ} {src : Src} (h : src = .zero ∨ src = .one ∨ ∃ r', src = .row r' ∧ 11 ≤ r' ∧ r' < r) :
    src ≠ .free := by
  rcases h with rfl | rfl | ⟨r', rfl, -⟩ <;> simp

theorem S_lt_random : qr.2.rows.size ≤ 2 ^ 22 - 16 := le_trans (Nat.le_add_right _ _) size_lt_random

/-- **A built row's `V` cell holds a bit**, the gate's output on bits of what it reads. -/
theorem built_bit (hg : GatesIdx w) (hc : CopiesIdx w) (hp : PinsC w) :
    ∀ r, 11 ≤ r → r < qr.2.rows.size → IsBit (w (4 * r + 3)) ∧
      vOf w r = ChiCircuit.Row.eval (vOf w) ((bTr qr.2).rows.getD r .idle) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro h1 h2
  have hS := S_lt_random
  have hcr := closedRow_built (r := r) (by omega) (by omega) h2
  have hr : r < 2 ^ 22 := by omega
  rw [bTr_rows_getD]
  rcases builder_row r h1 h2 with ⟨-, hrow⟩ | ⟨-, hs⟩
  · -- an input row: `V = V + V + V V`
    rw [hrow] at hcr ⊢
    have ho := out_eq hg hc hp r hr (by rw [hcr]; simp) (by rw [hcr]; simp) (by rw [hcr]; simp)
    simp only [hcr, valE] at ho
    have hb := bit_of_input (w (4 * r + 3))
      (by linear_combination (-1 : E) * ho + w (4 * r + 3) * LeanPcs.Field.two_eq_zero_E)
    refine ⟨hb, ?_⟩
    simp only [rowTr, srcTr, ChiCircuit.Row.eval, ChiCircuit.read, ChiCircuit.gateBits]
    cases vOf w r <;> rfl
  · have hb : ∀ src ∈ [(qr.2.rows.getD r idle).x, (qr.2.rows.getD r idle).y, (qr.2.rows.getD r idle).c],
        valE w src = bE (ChiCircuit.read (vOf w) (srcTr src)) := by
      intro src hsrc
      refine valE_bit ?_
      rcases hs src hsrc with h | h | ⟨r', rfl, h1', h2'⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨r', rfl, (ih r' h2' h1' (by omega)).1⟩)
    have m0 : (qr.2.rows.getD r idle).x ∈ [(qr.2.rows.getD r idle).x, (qr.2.rows.getD r idle).y,
      (qr.2.rows.getD r idle).c] := List.mem_cons_self ..
    have m1 : (qr.2.rows.getD r idle).y ∈ [(qr.2.rows.getD r idle).x, (qr.2.rows.getD r idle).y,
      (qr.2.rows.getD r idle).c] := List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have m2 : (qr.2.rows.getD r idle).c ∈ [(qr.2.rows.getD r idle).x, (qr.2.rows.getD r idle).y,
      (qr.2.rows.getD r idle).c] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have ho := out_eq hg hc hp r hr (by rw [hcr]; exact srcs_not_free (hs _ m0))
      (by rw [hcr]; exact srcs_not_free (hs _ m1)) (by rw [hcr]; exact srcs_not_free (hs _ m2))
    rw [hcr, hb _ m0, hb _ m1, hb _ m2, gate_bE] at ho
    refine ⟨by rw [ho]; unfold IsBit bE; split <;> simp, ?_⟩
    simp only [vOf, ho, decide_bE, rowTr, ChiCircuit.Row.eval]
    rfl

/-- **The bits of the `V` cells satisfy the built rows.** -/
theorem sat_vOf (hg : GatesIdx w) (hc : CopiesIdx w) (hp : PinsC w) : ChiCircuit.Sat (vOf w) (bTr qr.2) :=
  fun r h1 h2 => (built_bit hg hc hp r h1 (by rw [bTr_size] at h2; exact h2)).2

/-! ## The wires and the packing rows -/

theorem valE_three : valE w .three = ofK three := rfl

theorem valE_row (r : ℕ) : valE w (.row r) = w (4 * r + 3) := rfl

/-- Bit `j` of public word `J`, the bit its wire holds. -/
def bJ (w : ℕ → E) (J j : ℕ) : Bool := ChiCircuit.read (vOf w) (srcTr ((pw.getD J []).getD j .zero))

theorem valE_wire (hg : GatesIdx w) (hc : CopiesIdx w) (hp : PinsC w) (J j : ℕ) (hJ : J < 8) (hj : j < 64) :
    valE w ((pw.getD J []).getD j .zero) = bE (bJ w J j) := by
  unfold bJ
  refine valE_bit ?_
  rw [pw_getD J j hJ hj]
  have key : ∀ src : Src, (src = .zero ∨ src = .one ∨ ∃ r', src = .row r' ∧ 11 ≤ r' ∧ r' < qr.2.rows.size) →
      src = .zero ∨ src = .one ∨ ∃ r', src = .row r' ∧ IsBit (w (4 * r' + 3)) := by
    intro src hs
    rcases hs with h | h | ⟨r', rfl, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨r', rfl, (built_bit hg hc hp r' h1 h2).1⟩)
  split
  · exact key _ (wire_cases _ (by omega) _ (List.mem_cons_self ..))
  · exact key _ (wire_cases _ (wire_index_lt J j hJ hj) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem src_not_free_wire (J j : ℕ) (hJ : J < 8) (hj : j < 64) : (pw.getD J []).getD j .zero ≠ .free := by
  rw [pw_getD J j hJ hj]
  split
  · exact srcs_not_free (r := qr.2.rows.size) (wire_cases _ (by omega) _ (List.mem_cons_self ..))
  · exact srcs_not_free (r := qr.2.rows.size)
      (wire_cases _ (wire_index_lt J j hJ hj) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- Packing row `i` of word `J`. -/
theorem closedRow_packing (J i : ℕ) (hJ : J < 8) (hi : i < 63) :
    closedRow (qr.2.rows.size + 63 * J + i) = ⟨.three, (pw.getD J []).getD (62 - i) .zero,
      if i = 0 then (pw.getD J []).getD 63 .zero else .row (qr.2.rows.size + 63 * J + i - 1)⟩ := by
  have h11 := S_ge
  have hS := size_lt_random
  rw [closedRow_pack (by omega) (by omega) (by omega),
    show qr.2.rows.size + 63 * J + i - qr.2.rows.size = 63 * J + i by omega,
    packAll_getD pw _ J i pw_length (by rw [pw_len]; exact hJ) hi]

/-- **The packing rows compute Horner's rule** on the word's bits, from bit `63` down. -/
theorem pack_acc (hg : GatesIdx w) (hc : CopiesIdx w) (hp : PinsC w) (J : ℕ) (hJ : J < 8) :
    ∀ i < 63, w (4 * (qr.2.rows.size + 63 * J + i) + 3) =
      ∑ t ∈ Finset.range (i + 2), bE (bJ w J (62 - i + t)) * X2 ^ t := by
  have hS := size_lt_random
  intro i
  induction i with
  | zero =>
    intro _
    have hcr := closedRow_packing J 0 hJ (by norm_num)
    simp only [ite_true, Nat.sub_zero, Nat.add_zero] at hcr
    simp only [Nat.add_zero, Nat.sub_zero]
    have ho := out_eq hg hc hp (qr.2.rows.size + 63 * J) (by omega) (by rw [hcr]; simp)
      (by rw [hcr]; exact src_not_free_wire J _ hJ (by norm_num))
      (by rw [hcr]; exact src_not_free_wire J _ hJ (by norm_num))
    rw [hcr] at ho
    dsimp only at ho
    rw [valE_three] at ho
    rw [ho, valE_wire hg hc hp J 62 hJ (by norm_num), valE_wire hg hc hp J 63 hJ (by norm_num),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [← one_add_three]
    ring
  | succ i ih =>
    intro hi
    have hcr := closedRow_packing J (i + 1) hJ hi
    simp only [Nat.add_one_ne_zero, ite_false] at hcr
    have ho := out_eq hg hc hp (qr.2.rows.size + 63 * J + (i + 1)) (by omega) (by rw [hcr]; simp)
      (by rw [hcr]; exact src_not_free_wire J _ hJ (by omega)) (by rw [hcr]; simp)
    rw [hcr] at ho
    dsimp only at ho
    rw [valE_three, valE_row] at ho
    rw [ho, valE_wire hg hc hp J (62 - (i + 1)) hJ (by omega), show qr.2.rows.size + 63 * J + (i + 1) - 1 =
      qr.2.rows.size + 63 * J + i by omega, ih (by omega)]
    have hR : ∑ t ∈ Finset.range (i + 1 + 2), bE (bJ w J (62 - (i + 1) + t)) * X2 ^ t =
        bE (bJ w J (62 - (i + 1))) + X2 * ∑ t ∈ Finset.range (i + 2), bE (bJ w J (62 - i + t)) * X2 ^ t := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have e : ∀ t ∈ Finset.range (i + 2), bE (bJ w J (62 - (i + 1) + (t + 1))) * X2 ^ (t + 1) =
          X2 * (bE (bJ w J (62 - i + t)) * X2 ^ t) := fun t _ => by
        rw [show 62 - (i + 1) + (t + 1) = 62 - i + t by omega, pow_succ]; ring
      rw [Finset.sum_congr rfl e, pow_zero, mul_one, add_comm]
      simp only [Nat.add_zero]
    rw [hR, ← one_add_three]
    ring

/-! ## The packed words are the statement's -/

/-- Word `J` of the statement is the big-endian bytes `8 J … 8 J + 7` of its message `y ‖ root`. -/
theorem words_getD (st : Statement) (J : ℕ) (hJ : J < 8) :
    st.words.getD J 0 = K.ofBits (Spec.beNat ((st.msg.drop (8 * J)).take 8)) := by
  unfold Statement.words Spec.wordsOf Spec.wordOfBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hJ]
  rfl

/-- Anchor `J < 8` reads in `C` the last packing row of word `J`. -/
theorem anchorRow_c (J : ℕ) (hJ : J < 8) : (anchorRow J).c = .row (qr.2.rows.size + 63 * J + 62) := by
  unfold anchorRow sources
  simp only
  rw [List.getD_append _ _ _ _ (by simpa using hJ), List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hJ, Option.map_some, Option.getD_some]

/-- **The packed word `J` is the statement's word `J`.** -/
theorem packed_word (hg : GatesIdx w) (hc : CopiesIdx w) (hp : PinsIdx s w) (J : ℕ) (hJ : J < 8) :
    K.ofBits (PcsCircuit.bitsToNat ((List.range 64).map (bJ w J))) = s.words.getD J 0 := by
  have hS := size_lt_random
  have hA := pack_acc hg hc (pinsC_of hp) J hJ 62 (by norm_num)
  simp only [show 62 - 62 = 0 from rfl, Nat.zero_add] at hA
  have hpack : packVal (bJ w J) = w (4 * (qr.2.rows.size + 63 * J + 62) + 3) := by rw [hA]; rfl
  rw [packVal_eq] at hpack
  have hJr : J < 2 ^ 22 := by omega
  have hcell := read_cell hc (pinsC_of hp) (c := 4 * J + 2) (by omega)
    (by rw [slot_c J hJr, closedRow_anchor (by omega), anchorRow_c J hJ])
    (by simp) (fun r' h => by cases h; omega)
  rw [valE_row, ← hpack, hp J (by omega)] at hcell
  have hv : anchorValues s.words J = s.words.getD J 0 := by
    unfold anchorValues; rw [ite_eq_left (by show J < 8; exact hJ)]
  rw [hv] at hcell
  exact ((algebraMap K E).injective hcell).symm

/-- **Bit `j` of public word `J` is the statement's**: bit `j % 8` of byte `8 J + 7 − j / 8` of its message
`y ‖ root`. -/
theorem take_drop_getD (B : List UInt8) (o i : ℕ) (hi : i < 8) :
    ((B.drop o).take 8).getD i 0 = B.getD (o + i) 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem word_bit (hm : s.msg.length = 64) (hg : GatesIdx w) (hc : CopiesIdx w)
    (hp : PinsIdx s w) (J j : ℕ) (hJ : J < 8) (hj : j < 64) :
    bJ w J j = (s.msg.getD (8 * J + (7 - j / 8)) 0).toNat.testBit (j % 8) := by
  have h := packed_word hg hc hp J hJ
  rw [words_getD s J hJ] at h
  have hlen : ((s.msg.drop (8 * J)).take 8).length = 8 := by
    simp only [List.length_take, List.length_drop, hm]
    omega
  have hN := ofBits_inj (bitsToNat_lt64 (bJ w J)) (beNat_lt (le_of_eq hlen)) h
  have e : (PcsCircuit.bitsToNat ((List.range 64).map (bJ w J))).testBit j = _ := congrArg (fun n => n.testBit j) hN
  rw [PcsCircuit.bitsToNat_testBit, beNat_testBit _ hlen _ hj, take_drop_getD _ _ _ (by omega)] at e
  rw [← e]
  simp [List.getD_eq_getElem?_getD, hj]

/-! ## The relation -/

/-- The secret the input rows' bits spell, in `PcsCircuit`'s layout. -/
def secretOfW (w : ℕ → E) : PcsCircuit.Secret :=
  PcsCircuit.secretOfBits fun k => vOf w (qr.2.inputs.getD k 0)

theorem wire_bits (hg : GatesIdx w) (hc : CopiesIdx w) (hp : PinsC w) (k : ℕ) (hk : k < 320) :
    (k < 192 → ChiCircuit.read (vOf w) (srcTr (qr.1.1.getD k .zero)) = PcsCircuit.bitOf (secretOfW w).y k) ∧
      ChiCircuit.read (vOf w) (srcTr (qr.1.2.getD k .zero)) = PcsCircuit.bitOf (secretOfW w).root k :=
  builder_facts.2.2.2.2 (secretOfW w) (secretOfBits_wellFormed _) (vOf w) (sat_vOf hg hc hp)
    (secretInputs_ofBits _ _) k hk

theorem list_eq_of_bits {n : ℕ} {a b : List UInt8} (ha : a.length = n) (hb : b.length = n)
    (h : ∀ p < n, ∀ t < 8, (a.getD p 0).toNat.testBit t = (b.getD p 0).toNat.testBit t) : a = b := by
  refine List.ext_getElem (ha.trans hb.symm) fun p h1 h2 => ?_
  have hp : p < n := by omega
  have ga : a.getD p 0 = a[p] := by simp [List.getD_eq_getElem?_getD, h1]
  have gb : b.getD p 0 = b[p] := by simp [List.getD_eq_getElem?_getD, h2]
  rw [← ga, ← gb]
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 8
  · exact h p hp t ht
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- **Bit `q` of the message `y ‖ root`, as the circuit's wires read it**: its first `192` bits `y`'s wires, the
rest the root's. -/
theorem msg_bit (hm : s.msg.length = 64) (hg : GatesIdx w) (hc : CopiesIdx w) (hp : PinsIdx s w) (q : ℕ)
    (hq : q < 512) :
    ChiCircuit.read (vOf w) (srcTr (if q < 192 then qr.1.1.getD q .zero else qr.1.2.getD (q - 192) .zero)) =
      (s.msg.getD (q / 8) 0).toNat.testBit (q % 8) := by
  have hw := word_bit hm hg hc hp (q / 64) (8 * (7 - q / 8 % 8) + q % 8) (by omega) (by omega)
  unfold bJ at hw
  rw [pw_getD _ _ (by omega) (by omega)] at hw
  rw [show 8 * (8 * (q / 64) + 7 - (8 * (7 - q / 8 % 8) + q % 8) / 8) + (8 * (7 - q / 8 % 8) + q % 8) % 8 = q by
      omega, show 8 * (q / 64) + (7 - (8 * (7 - q / 8 % 8) + q % 8) / 8) = q / 8 by omega,
    show (8 * (7 - q / 8 % 8) + q % 8) % 8 = q % 8 by omega] at hw
  exact hw

/-- Bit `8p + t` of the bytes is bit `t` of byte `p`. -/
theorem bitOf_eq (bytes : List UInt8) (p t : ℕ) (ht : t < 8) :
    PcsCircuit.bitOf bytes (8 * p + t) = (bytes.getD p 0).toNat.testBit t := by
  unfold PcsCircuit.bitOf
  rw [show (8 * p + t) / 8 = p by omega, show (8 * p + t) % 8 = t by omega]

/-- The builder has `10528` inputs. -/
theorem inputs_size : qr.2.inputs.size = 10528 := by
  rw [builder_facts.2.2.1]; rfl

/-- **Cells satisfying the gates, the copies and the pins spell a secret of the statement**: the secret the input
rows' `V` cells spell, read `= 1` (`secretOfW`), hashes to the statement's `y` and root. -/
theorem relation_of_sat (hy : s.y.length = 24) (hr : s.root.length = 40) (hg : GatesIdx w) (hc : CopiesIdx w)
    (hp : PinsIdx s w) : (secretOfW w).y = s.y ∧ (secretOfW w).root = s.root := by
  have hm : s.msg.length = 64 := by simp [Statement.msg, hy, hr]
  constructor
  · have hl : (secretOfW w).y.length = 24 := by
      simp [PcsCircuit.Secret.y, Spec.Membership.yOf, PcsCircuit.h40_length]
    refine list_eq_of_bits hl hy fun p hp24 t ht => ?_
    have hb := msg_bit hm hg hc hp (8 * p + t) (by omega)
    rw [ite_eq_left (show 8 * p + t < 192 by omega), show (8 * p + t) / 8 = p by omega,
      show (8 * p + t) % 8 = t by omega, Statement.msg, List.getD_append _ _ _ _ (by omega)] at hb
    rw [← bitOf_eq _ p t ht, ← (wire_bits hg hc (pinsC_of hp) (8 * p + t) (by omega)).1 (by omega), hb]
  · refine list_eq_of_bits (ChiCircuit.path_length _ _ (PcsCircuit.h40_length _ _) _) hr fun p hp40 t ht => ?_
    have hb := msg_bit hm hg hc hp (192 + 8 * p + t) (by omega)
    rw [ite_eq_right (show ¬ 192 + 8 * p + t < 192 by omega), show (192 + 8 * p + t) / 8 = 24 + p by omega,
      show (192 + 8 * p + t) % 8 = t by omega, show 192 + 8 * p + t - 192 = 8 * p + t by omega, Statement.msg,
      List.getD_append_right _ _ _ _ (by omega), hy, show 24 + p - 24 = p by omega] at hb
    rw [← bitOf_eq _ p t ht, ← (wire_bits hg hc (pinsC_of hp) (8 * p + t) (by omega)).2, hb]

end Membership.F0.ChiClosed

end
