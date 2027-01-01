-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Wire.Check
public import Mldsa.Link.Sat
public import LeanPCS.Spec.Mldsa.Circuit.Signature
public import Membership.F0.Chi.Words
import Mathlib.Tactic.LinearCombination
import Mldsa.Link.Konst
import Base.Evm.Words

/-!
# From cells satisfying v5p's relation to a valuation of the builder's sources

For cells satisfying v5p's relation on a wiring `σ` (`Spec.Plain.Satisfies σ words cells`: the gate on every row,
every copy of `σ`, the pins), the valuation `valOf cells` (`Spec.Mldsa.Circuit.valOf`) reads row `r` as its `V` cell,
`cells (4 r + 3)`, and the constants `0`, `1`, `3` as themselves. When `wireCheck σ g pub` holds (`Mldsa.Wire.Check`):

* **`cert_cells`**: every cell holds its certified representative's value (by the copies, `D` steps along `σ`);
* **`anchor_consts`**: the anchors `5, 6, 7`'s `C` cells hold `0`, `1`, `3` (their gates and pins);
* **`wire_sound`**: `valOf cells` satisfies `g` (`Mldsa.Link.GSat`: the constants, every gadget row's gate on its
  sources' values, every asserted pair equal), and each packed public word is the pinned word:
  `Σ_{j < 64} val(pub[k][j]) g^j = words[k]` (`packedWord`; the anchors' gates and the packing rows' Horner steps,
  `horner`, by `Mldsa.Link.horner_sum`);
* **`packedWord_bytes`**: when the packed bits are `public_words` of a message's wires read as the bits of `40` bytes
  `m`, the packed words are `Spec.wordsOf 5 m`, the statement's words (`Spec.Membership.Statement.words`);
* **`deployed_sound`**: for the circuit for OpenSSL's key, given the evaluated `deployedWireCheck () = true`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Wire

open Spec.Field Spec.Membership Spec.Mldsa.Circuit LeanPcs.Common

/-! ## Packed words -/

/-- **A packed public word**: `Σ_{j < 64} val(bits[j]) g^j`, `g = x` (`Spec.Membership.packWord`'s Horner rule). -/
def packedWord (val : Src → K) (bits : List Src) : K :=
  ∑ j ∈ Finset.range 64, val (bits.getD j .zero) * g ^ j

/-! ## Reading the check -/

/-- The cells: `4 · 2^22`. -/
theorem cellCount_eq : cellCount = 4 * 2 ^ 22 := rfl

/-- `allBelow n p`: `p i` for every `i < n`. -/
theorem allBelow_true {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    unfold allBelow at h
    rw [Nat.all_succ, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.1 i hi
    · exact h.2

/-- `K` has characteristic two. -/
theorem two_K : (2 : K) = 0 := CharTwo.two_eq_zero

/-- In characteristic two, `a + b = 0` is `a = b`. -/
theorem eq_of_add_eq_zero {a b : K} (h : a + b = 0) : a = b := by
  linear_combination h - b * two_K

/-- **Every cell holds its representative's value**: by the copies, `D c` steps along `σ` from `c` reach `R c`. -/
theorem cert_cells {sigma R D : Array ℕ} {cells : ℕ → K} (hc : certOk sigma R D = true)
    (hcopy : ∀ c < cellCount, cells (sigma.getD c 0) = cells c) :
    ∀ c < cellCount, cells (R.getD c 0) = cells c := by
  have key : ∀ n, ∀ c < cellCount, D.getD c 0 = n → cells (R.getD c 0) = cells c := by
    intro n
    induction n with
    | zero =>
      intro c hc0 hd
      have h := allBelow_true hc c hc0
      simp only [hd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rw [h.2]
    | succ n ih =>
      intro c hc0 hd
      have h := allBelow_true hc c hc0
      simp only [hd, Nat.add_one_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨hs, hr, hdd⟩ := h
      rw [← hr, ih _ hs (by omega), hcopy c hc0]
  exact fun c hc0 => key _ c hc0 rfl

/-- Two cells with one representative hold one value. -/
theorem same_cells {R : Array ℕ} {cells : ℕ → K} (hR : ∀ c < cellCount, cells (R.getD c 0) = cells c)
    {a b : ℕ} (h : same R a b = true) : cells a = cells b ∧ a < cellCount ∧ b < cellCount := by
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, he⟩ := h
  exact ⟨by rw [← hR a ha, he, hR b hb], ha, hb⟩

/-- **The gate** of a row whose `V` cell is a cell, in characteristic two: `V = Y + C + X·C`. -/
theorem gate_eq {sigma : Array ℕ} {words : List K} {cells : ℕ → K} (hs : Spec.Plain.Satisfies sigma words cells)
    {r : ℕ} (hr : 4 * r + 3 < cellCount) :
    cells (4 * r + 3) = gateK (cells (4 * r)) (cells (4 * r + 1)) (cells (4 * r + 2)) := by
  exact eq_of_add_eq_zero (hs.1 r (by rw [cellCount_eq] at hr; exact (by omega : r < 2 ^ 22)))

/-- **The anchors' constants**: anchor `5` is `(0, 0, 0)` pinned at `0`, so its cells (one value, `anchorsOk`) are
`z` with `z + z + z² = 0`, `z = 0`; anchors `6`, `7` then read `0, 0` and are pinned at `1`, `3`: their `C` cells
hold `1`, `3`. -/
theorem anchor_consts {sigma R : Array ℕ} {words : List K} {cells : ℕ → K}
    (hs : Spec.Plain.Satisfies sigma words cells) (hR : ∀ c < cellCount, cells (R.getD c 0) = cells c)
    (ha : anchorsOk R = true) : cells 22 = 0 ∧ cells 26 = 1 ∧ cells 30 = three := by
  simp only [anchorsOk, Bool.and_eq_true] at ha
  obtain ⟨⟨⟨⟨⟨h20, h21⟩, h24⟩, h25⟩, h28⟩, h29⟩ := ha
  have e20 := (same_cells hR h20).1
  have e21 := (same_cells hR h21).1
  have e24 := (same_cells hR h24).1
  have e25 := (same_cells hR h25).1
  have e28 := (same_cells hR h28).1
  have e29 := (same_cells hR h29).1
  have g5 : cells 23 = gateK (cells 20) (cells 21) (cells 22) := gate_eq hs (r := 5) (by decide)
  have g6 : cells 27 = gateK (cells 24) (cells 25) (cells 26) := gate_eq hs (r := 6) (by decide)
  have g7 : cells 31 = gateK (cells 28) (cells 29) (cells 30) := gate_eq hs (r := 7) (by decide)
  have p5 : cells 23 = 0 := (hs.2.2 5 (by decide)).trans (by simp [anchorValues, publicWords])
  have p6 : cells 27 = 1 := (hs.2.2 6 (by decide)).trans (by simp [anchorValues, publicWords])
  have p7 : cells 31 = three := (hs.2.2 7 (by decide)).trans (by simp [anchorValues, publicWords])
  unfold gateK at g5 g6 g7
  rw [e20, e21, p5] at g5
  have z : cells 22 = 0 := by
    have hz : cells 22 * cells 22 = 0 := by linear_combination (-1 : K) * g5 - cells 22 * two_K
    exact mul_self_eq_zero.mp hz
  rw [e24, e25, z, p6] at g6
  rw [e28, e29, z, p7] at g7
  refine ⟨z, ?_, ?_⟩
  · linear_combination -g6
  · linear_combination -g7

/-- A source's reference cell, a cell, holds its value, given the anchors' constants. -/
theorem refCell_val {wires : Array ℕ} {cells : ℕ → K} (hk : cells 22 = 0 ∧ cells 26 = 1 ∧ cells 30 = three) {s : Src}
    (hb : refCell wires s < cellCount) : cells (refCell wires s) = valOfWith wires cells s := by
  cases s with
  | zero => exact hk.1
  | one => exact hk.2.1
  | three => exact hk.2.2
  | row r | wire _ => rfl
  | free => exact absurd hb (lt_irrefl _)

/-- A cell on a source's representative holds the source's value (`refCell`), given the anchors' constants. -/
theorem read_val {wires R : Array ℕ} {cells : ℕ → K} (hR : ∀ c < cellCount, cells (R.getD c 0) = cells c)
    (hk : cells 22 = 0 ∧ cells 26 = 1 ∧ cells 30 = three) {a : ℕ} {s : Src} (h : same R a (refCell wires s) = true) :
    cells a = valOfWith wires cells s := by
  obtain ⟨e, _, hb⟩ := same_cells hR h
  rw [e, refCell_val hk hb]

/-! ## The packing -/

/-- **Horner's rule from the top bit**: `a 0 = b 62 + b 63 + 3 b 63` and `a (j + 1) = b (61 − j) + a j + 3 a j`
(the rows `(3, bit, acc)`) give `a j = Σ_{i < j + 2} b (62 − j + i) g^i`, `3 = g + 1`. -/
theorem horner (a b : ℕ → K) (h0 : a 0 = b 62 + b 63 + three * b 63)
    (hs : ∀ j, j + 1 < 63 → a (j + 1) = b (61 - j) + a j + three * a j) :
    ∀ j < 63, a j = ∑ i ∈ Finset.range (j + 2), b (62 - j + i) * g ^ i := by
  have h3 : three = g + 1 := Mldsa.Link.three_K
  intro j
  induction j with
  | zero =>
    intro _
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h3]
    simp only [Nat.sub_zero, Nat.add_zero, pow_zero, mul_one, pow_one]
    linear_combination b 63 * two_K
  | succ j ih =>
    intro hj
    rw [hs j hj, ih (by omega), h3, show 62 - (j + 1) = 61 - j by omega, ← Mldsa.Link.horner_sum b (61 - j) (j + 1),
      show 61 - j + 1 = 62 - j by omega]
    linear_combination (∑ i ∈ Finset.range (j + 2), b (62 - j + i) * g ^ i) * two_K

/-- **A packed word is its pin**: anchor `k < 5` reads `(0, 0, s_k)`, `s_k` the last of word `k`'s packing rows, whose
Horner steps (`packOk`) give `Σ_{j < 64} val(pub[k][j]) g^j`. -/
theorem packed_word {sigma R : Array ℕ} {words : List K} {cells : ℕ → K} {g : Gb} {pub : List (List Src)}
    (hs : Spec.Plain.Satisfies sigma words cells) (hR : ∀ c < cellCount, cells (R.getD c 0) = cells c)
    (hk : cells 22 = 0 ∧ cells 26 = 1 ∧ cells 30 = three) (hp : packOk R g pub = true) (k : ℕ)
    (hk5 : k < publicWords) : packedWord (valOfWith g.wires cells) (pub.getD k []) = words.getD k 0 := by
  have h := allBelow_true hp k hk5
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx, hy⟩, hc⟩, hrows⟩ := h
  have hrow := allBelow_true hrows
  set w := pub.getD k []
  set a : ℕ → K := fun j => cells (4 * packRow g k j + 3)
  set b : ℕ → K := fun j => valOfWith g.wires cells (w.getD j .zero)
  have step : ∀ j < 63, a j = b (62 - j) +
      (if j = 0 then b 63 else a (j - 1)) + three * (if j = 0 then b 63 else a (j - 1)) := by
    intro j hj
    have h := hrow j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have e0 := read_val hR hk h0
    have e1 := read_val hR hk h1
    have e2 : cells (4 * packRow g k j + 2) = if j = 0 then b 63 else a (j - 1) := by
      split_ifs with hj0
      · subst hj0
        simp only [↓reduceIte] at h2
        exact read_val hR hk h2
      · simp only [hj0, ↓reduceIte] at h2
        rw [(same_cells hR h2).1]
        show cells (4 * (packRow g k j - 1) + 3) = cells (4 * packRow g k (j - 1) + 3)
        rw [show packRow g k j - 1 = packRow g k (j - 1) by unfold packRow; omega]
    show cells (4 * packRow g k j + 3) = _
    rw [gate_eq hs h3, e0, e1, e2]
    unfold gateK
    rfl
  have hh := horner a b (by simpa using step 0 (by omega))
    (fun j hj => by simpa using step (j + 1) hj) 62 (by omega)
  simp only [Nat.sub_self, Nat.zero_add] at hh
  have ex := (same_cells hR hx).1
  have ey := (same_cells hR hy).1
  have ec := (same_cells hR hc).1
  have g0 := gate_eq hs (r := k) (by rw [cellCount_eq]; unfold publicWords at hk5; omega)
  have p0 : cells (4 * k + 3) = words.getD k 0 :=
    (hs.2.2 k (by unfold publicRows; omega)).trans (by simp [anchorValues, hk5])
  rw [ex, ey, hk.1, ec, p0] at g0
  unfold gateK at g0
  rw [g0]
  simp only [zero_add, zero_mul, add_zero]
  exact hh.symm

/-! ## The end statements -/

/-- **From satisfying cells to a satisfying valuation**: when `wireCheck σ g pub` holds, cells satisfying v5p's
relation on `σ` at `words` give the valuation `valOfWith g.wires cells` (a row its `V`, a wire its first read,
constants themselves), which satisfies `g`, and whose packed public words are `words`. -/
theorem wire_sound {sigma : Array ℕ} {g : Gb} {pub : List (List Src)} {words : List K} {cells : ℕ → K}
    (h : wireCheck sigma g pub = true) (hs : Spec.Plain.Satisfies sigma words cells) :
    Mldsa.Link.GSat (valOfWith g.wires cells) g ∧
      ∀ k < publicWords, packedWord (valOfWith g.wires cells) (pub.getD k []) = words.getD k 0 := by
  unfold wireCheck at h
  generalize cycleCert sigma = cert at h
  obtain ⟨R, D⟩ := cert
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hcert, hanchor⟩, hrows⟩, hequal⟩, hpack⟩ := h
  have hR := cert_cells hcert hs.2.1
  have hk := anchor_consts hs hR hanchor
  refine ⟨⟨⟨rfl, rfl, fun i hi => ?_⟩, rfl, fun p hp => ?_⟩, packed_word hs hR hk hpack⟩
  · have h := allBelow_true hrows i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hx, hy⟩, hc⟩, hv⟩ := h
    show cells (4 * (publicRows + i) + 3) = gateK (valOfWith g.wires cells (g.rows.getD i idle).x)
      (valOfWith g.wires cells (g.rows.getD i idle).y) (valOfWith g.wires cells (g.rows.getD i idle).c)
    rw [gate_eq hs hv, read_val hR hk hx, read_val hR hk hy, read_val hR hk hc]
  · unfold equalOk at hequal
    have h := Array.all_eq_true_iff_forall_mem.mp hequal p hp
    obtain ⟨e, ha, hb⟩ := same_cells hR h
    rw [← refCell_val hk ha, e, refCell_val hk hb]

/-- **The circuit for OpenSSL's key**: given the evaluated `deployedWireCheck () = true` (`lake exe
mldsa-wire-check`), cells satisfying v5p's relation on its padded wiring give the valuation `valOf cells`, which
satisfies the gadgets' state of its run, and whose packed public words are `words`. -/
theorem deployed_sound {words : List K} {cells : ℕ → K} (h : deployedWireCheck () = true)
    (hs : Spec.Plain.Satisfies (deployedSigma ()) words cells) :
    Mldsa.Link.GSat (valOf cells) (deployedRun ()).2 ∧
      ∀ k < publicWords, packedWord (valOf cells) ((deployedRun ()).1.getD k []) = words.getD k 0 := by
  rw [deployedSigma, deployed_eq] at hs
  unfold deployedWireCheck at h
  rw [show valOf cells = valOfWith (deployedRun ()).2.wires cells by unfold valOf deployedRun; rfl]
  generalize deployedRun () = x at h hs ⊢
  obtain ⟨pub, g⟩ := x
  exact wire_sound h hs

/-! ## The packed words are the statement's -/

/-- **The packed words of a message's wires are the statement's words**: when `pub` is `public_words` of `msg`
(`Spec.Membership.publicWordWires`) and `val` reads `msg`'s wire `i < 320` as bit `i % 8` of byte `i / 8` of the
`40` bytes `m`, the packed word `k < 5` is `Spec.wordsOf 5 m`'s (eight bytes, big-endian). -/
theorem packedWord_bytes (val : Src → K) (msg : List Src) (m : Spec.Bytes) (hm : m.length = 40)
    (hbits : ∀ i < 320, val (msg.getD i .zero) = if (m.getD (i / 8) 0).toNat.testBit (i % 8) then 1 else 0)
    (k : ℕ) (hk : k < publicWords) :
    packedWord val ((publicWordWires msg).getD k []) = (Spec.wordsOf 5 m).getD k 0 := by
  have hk5 : k < 5 := hk
  have hw : (publicWordWires msg).getD k [] =
      (List.range 64).map fun j ↦ msg.getD (8 * (8 * k + 7 - j / 8) + j % 8) .zero := by
    simp [publicWordWires, publicWords, wordBits, List.getD_eq_getElem?_getD, hk5]
  have hv : (Spec.wordsOf 5 m).getD k 0 = K.ofBits (Spec.beNat ((m.drop (8 * k)).take 8)) := by
    simp [Spec.wordsOf, Spec.wordOfBytes, List.getD_eq_getElem?_getD, hk5]
  have hlen : ((m.drop (8 * k)).take 8).length = 8 := by
    simp only [List.length_take, List.length_drop, hm]
    omega
  rw [hw, hv, Mldsa.Link.ofBits_eq_sum_g (Base.Evm.beNat_lt8 hlen) le_rfl, packedWord]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj64 : j < 64 := Finset.mem_range.mp hj
  congr 1
  rw [Mldsa.Bits.bitF]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj64, Option.map_some, Option.getD_some,
    hbits _ (by omega), Membership.F0.ChiWords.beNat_testBit _ hlen j hj64]
  have e1 : (8 * (8 * k + 7 - j / 8) + j % 8) / 8 = 8 * k + (7 - j / 8) := by omega
  have e2 : (8 * (8 * k + 7 - j / 8) + j % 8) % 8 = j % 8 := by omega
  rw [e1, e2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by omega : 7 - j / 8 < 8), List.getElem?_drop]

end Mldsa.Wire

end
