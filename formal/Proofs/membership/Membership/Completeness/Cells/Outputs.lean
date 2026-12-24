-- Ported from b928045d:formal/legacy/Kc3Circuit/Kc3Circuit/Honest.lean (the loops as folds, the honest outputs, the cells):
-- leanVM module style, on the deployed circuit `Spec.Membership.membership 22` (v5c's anchors `(0, 0, s_k)`, read
-- through `Membership.F0.rows_eq_v5c`) instead of today's, no random rows (the prover pads instead).
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Deployed
public import Membership.F0.Kc5.Deployed

@[expose] public section

/-!
# The deployed circuit's honest outputs

For any free inputs `ins`, on the deployed circuit `membership 22` (its rows `v5cRow`, `drows_getD`):

* `Circuit.outputs` and `Circuit.outputsK` are folds of `Array.set!` (`outputs_fold`, `outputsK_fold`) whose rows read
  only rows set before them (`dOrder_pairwise`, from `Kc3Closed.order_pairwise`: v5c's anchors read less than
  today's), so every row holds its gate's output on what it reads (`bits_facts`, `K_facts`);
* **`outK_gate`**: every used row's output over `K` is its gate's output over `K` on what it reads;
* `inputsSet_input`: input row `k` holds input bit `k`;
* `cellsOf_getD`: cell `4 r + j` holds what role `j` of row `r` reads, or the row's output.
-/

set_option linter.unusedSectionVars false

namespace Membership.Completeness.Honest

open Spec.Membership LeanVM.Parameters Membership.F0 Base.Ntt Membership.F0.Kc3Closed Membership.F0.Kc3Fold
  Membership.F0.Kc5Circuit Membership.F0.Kc3Bridge

attribute [local irreducible] Spec.Membership.membershipBuilder Kc3Circuit.membershipBuild membershipT
  Spec.Membership.membership

/-! ## The deployed circuit's rows -/

theorem drows_size : (membership 22).rows.size = 2 ^ 22 := by
  rw [rows_eq_v5c]
  simp only [circuitV5c, Array.size_ofFn, rows_size]

/-- **Row `r` of the deployed circuit**: v5c's (`v5cRow`: the anchors `(0, 0, s_k)`, today's rows from `11` on). -/
theorem drows_getD (r : ℕ) (hr : r < 2 ^ 22) : (membership 22).rows.getD r idle = v5cRow r := by
  have hr' : r < (membershipT 22).rows.size := by rw [rows_size]; exact hr
  rw [rows_eq_v5c, Array.getD_eq_getD_getElem?]
  simp only [circuitV5c, Array.getElem?_ofFn, hr', dite_true, Option.getD_some]
  rw [rows_getD r hr]
  rfl

theorem dInputs : (membership 22).inputs = qr.2.inputs := by rw [inputs_v5c, inputs_eq]

theorem finishT_packing (logRows : ℕ) (pub : List (List Src)) (b : Builder) :
    (finishT logRows pub b).packing = (b.rows.size, (qrun (pub.mapM packWord) b).2.rows.size - b.rows.size) := rfl

theorem dPacking : (membership 22).packing = (qr.2.rows.size, 504) := by
  rw [packing_v5c, membership_eq, finishT_packing, run_pw]
  simp [length_packAll_pw]

theorem dUsed : (membership 22).usedRows = usedR := by rw [usedRows_v5c, usedRows_eq]

/-! ## The loops as folds -/

/-- A row's output bit from the outputs so far. -/
def gBits (c : Circuit) (r : ℕ) (v : Array Bool) : Bool :=
  gateBits (readBit v (c.rows.getD r idle).x) (readBit v (c.rows.getD r idle).y) (readBit v (c.rows.getD r idle).c)

/-- A row's output over `K` from the outputs so far. -/
def gK (c : Circuit) (r : ℕ) (v : Array K) : K :=
  gateK (readK v (c.rows.getD r idle).x) (readK v (c.rows.getD r idle).y) (readK v (c.rows.getD r idle).c)

/-- The inputs set. -/
def inputsSet (c : Circuit) (ins : List Bool) : Array Bool :=
  (c.inputs.toList.zip ins).foldl (fun v p => v.set! p.1 p.2) (Array.replicate c.rows.size false)

theorem outputs_fold (c : Circuit) (ins : List Bool) :
    c.outputs ins = (List.range' publicRows (c.rows.size - publicRows) ++ List.range publicRows).foldl
      (fun v r => v.set! r (gBits c r v)) (inputsSet c ins) := by
  unfold Circuit.outputs inputsSet gBits
  simp only [List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure]

theorem outputsK_fold (c : Circuit) (ins : List Bool) :
    c.outputsK ins = (List.range' c.packing.1 c.packing.2 ++ List.range publicRows).foldl
      (fun v r => v.set! r (gK c r v)) ((c.outputs ins).map fun b => if b then 1 else 0) := by
  unfold Circuit.outputsK gK
  simp only [List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure]

theorem readBit_congr {v v' : Array Bool} {s : Src} (h : ∀ r', s = .row r' → v.getD r' false = v'.getD r' false) :
    readBit v s = readBit v' s := by
  cases s with
  | row r' => exact h r' rfl
  | _ => rfl

theorem readK_congr {v v' : Array K} {s : Src} (h : ∀ r', s = .row r' → v.getD r' 0 = v'.getD r' 0) :
    readK v s = readK v' s := by
  cases s with
  | row r' => exact h r' rfl
  | _ => rfl

theorem readK_row (v : Array K) (r : ℕ) : readK v (.row r) = v.getD r 0 := rfl

theorem readK_zero (v : Array K) : readK v .zero = 0 := rfl

theorem readK_one (v : Array K) : readK v .one = 1 := rfl

theorem readK_three (v : Array K) : readK v .three = three := rfl

theorem readBit_row (v : Array Bool) (r : ℕ) : readBit v (.row r) = v.getD r false := rfl

/-! ## The order of the rows -/

/-- Row `r` of the deployed circuit reads row `r'`. -/
def DReads (r r' : ℕ) : Prop :=
  ((membership 22).rows.getD r idle).x = .row r' ∨ ((membership 22).rows.getD r idle).y = .row r' ∨
    ((membership 22).rows.getD r idle).c = .row r'

/-- A deployed row reads what today's reads, or less (v5c's anchors read only their `C` source). -/
theorem dReads_reads {r r' : ℕ} (hr : r < 2 ^ 22) (h : DReads r r') : Reads r r' := by
  unfold DReads at h
  unfold Reads
  rw [drows_getD r hr] at h
  rw [rows_getD r hr]
  unfold v5cRow at h
  split_ifs at h with h11
  · simp only [false_or] at h
    exact Or.inr (Or.inr h)
  · exact h

theorem dReads_self {a : ℕ} (ha : a < 2 ^ 22) (h : DReads a a) :
    11 ≤ a ∧ a < qr.2.rows.size ∧ a ∈ qr.2.inputs ∧
      (membership 22).rows.getD a idle = ⟨.row a, .row a, .row a⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := reads_self ha (dReads_reads ha h)
  refine ⟨h1, h2, h3, ?_⟩
  rw [drows_getD a ha]
  unfold v5cRow
  rw [ite_eq_right (show ¬ a < 11 by omega), h4]

/-- The loops' lists: no row of the deployed circuit reads one set after it. -/
theorem dOrder_pairwise (lo n : ℕ) (hlo : 11 ≤ lo) (hn : lo + n ≤ 2 ^ 22) :
    (List.range' lo n ++ List.range 11).Pairwise (fun a b => a ≠ b ∧ ¬ DReads a b) :=
  (order_pairwise lo n hlo hn).imp_of_mem fun {a _} ha _ h => ⟨h.1, fun hd => h.2 (dReads_reads (by
    simp only [List.mem_append, List.mem_range'_1, List.mem_range] at ha; omega) hd)⟩

theorem gBits_loc (r : ℕ) (v v' : Array Bool) (h : ∀ r', DReads r r' → v.getD r' false = v'.getD r' false) :
    gBits (membership 22) r v = gBits (membership 22) r v' := by
  unfold gBits
  rw [readBit_congr fun r' e => h r' (Or.inl e), readBit_congr fun r' e => h r' (Or.inr (Or.inl e)),
    readBit_congr fun r' e => h r' (Or.inr (Or.inr e))]

theorem gK_loc (r : ℕ) (v v' : Array K) (h : ∀ r', DReads r r' → v.getD r' 0 = v'.getD r' 0) :
    gK (membership 22) r v = gK (membership 22) r v' := by
  unfold gK
  rw [readK_congr fun r' e => h r' (Or.inl e), readK_congr fun r' e => h r' (Or.inr (Or.inl e)),
    readK_congr fun r' e => h r' (Or.inr (Or.inr e))]

/-! ## The honest outputs -/

theorem inputsSet_size (ins : List Bool) : (inputsSet (membership 22) ins).size = 2 ^ 22 := by
  unfold inputsSet; rw [size_foldl_setPairs, Array.size_replicate, drows_size]

/-- **The outputs' bits**: every row holds its gate's output on what it reads; an input row its input. -/
theorem bits_facts (ins : List Bool) :
    (∀ r < 2 ^ 22, ((membership 22).outputs ins).getD r false =
        gBits (membership 22) r ((membership 22).outputs ins)) ∧
      (∀ r < 2 ^ 22, DReads r r →
        ((membership 22).outputs ins).getD r false = (inputsSet (membership 22) ins).getD r false) ∧
      ((membership 22).outputs ins).size = 2 ^ 22 := by
  have hL : List.range' publicRows ((membership 22).rows.size - publicRows) ++ List.range publicRows =
      List.range' 11 (2 ^ 22 - 11) ++ List.range 11 := by rw [drows_size]; rfl
  have hmem : ∀ r < 2 ^ 22, r ∈ List.range' 11 (2 ^ 22 - 11) ++ List.range 11 := by
    intro r hr
    simp only [List.mem_append, List.mem_range'_1, List.mem_range]
    omega
  have hsz := inputsSet_size ins
  have key := foldl_set (gBits (membership 22)) false DReads gBits_loc
    (List.range' 11 (2 ^ 22 - 11) ++ List.range 11) (inputsSet (membership 22) ins)
    (dOrder_pairwise 11 _ le_rfl (by omega))
    (fun r hr => by rw [hsz]; simp only [List.mem_append, List.mem_range'_1, List.mem_range] at hr; omega)
    (fun r hr hd v => by
      have hr' : r < 2 ^ 22 := by simp only [List.mem_append, List.mem_range'_1, List.mem_range] at hr; omega
      obtain ⟨-, -, -, hrow⟩ := dReads_self hr' hd
      unfold gBits
      rw [hrow]
      simp only [readBit, gateBits]
      cases v.getD r false <;> rfl)
  rw [outputs_fold, hL]
  refine ⟨fun r hr => (key r (hmem r hr)).1, fun r hr hd => (key r (hmem r hr)).2 hd, ?_⟩
  exact (size_foldl_set _ _ _).trans hsz

/-- **The inputs set**: input row `k` holds input bit `k`. -/
theorem inputsSet_input (ins : List Bool) (hl : ins.length = 8480) (k : ℕ) (hk : k < 8480) :
    (inputsSet (membership 22) ins).getD (qr.2.inputs.getD k 0) false = ins.getD k false := by
  have hsz := inputs_size
  have hk' : k < (qr.2.inputs.toList.zip ins).length := by simp [hsz, hl, hk]
  unfold inputsSet
  rw [dInputs]
  have hfst : ((qr.2.inputs.toList.zip ins)[k]'hk').1 = qr.2.inputs.getD k 0 := by
    simp [List.getElem_zip, Array.getD_eq_getD_getElem?, hsz, hk]
  have hsnd : ((qr.2.inputs.toList.zip ins)[k]'hk').2 = ins.getD k false := by
    simp [List.getElem_zip, List.getD_eq_getElem?_getD, hl, hk]
  rw [← hfst, ← hsnd]
  refine foldl_setPairs false _ _ ?_ _ (List.getElem_mem hk') ?_
  · rw [List.map_fst_zip (by simp [hsz, hl])]
    exact (by simpa using builder_facts.1.sorted : qr.2.inputs.toList.Pairwise (· < ·)).imp ne_of_lt
  · rw [hfst, Array.size_replicate, drows_size]
    have hm : qr.2.inputs.getD k 0 ∈ qr.2.inputs := by
      simp [Array.getD_eq_getD_getElem?, hsz, hk]
    have := inputs_lt _ hm
    have := size_lt_random
    omega

/-- A bit in `K`. -/
def bK (b : Bool) : K := if b then 1 else 0

theorem getD_map_bK (a : Array Bool) (r : ℕ) :
    (a.map fun b => if b then (1 : K) else 0).getD r 0 = bK (a.getD r false) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[r]? <;> rfl

/-- **The outputs over `K`**: the packing rows and the anchors hold their gates' outputs over `K` on what they
read; every other row its bit. -/
theorem K_facts (ins : List Bool) :
    (∀ r, (qr.2.rows.size ≤ r ∧ r < qr.2.rows.size + 504 ∨ r < 11) →
        ((membership 22).outputsK ins).getD r 0 = gK (membership 22) r ((membership 22).outputsK ins)) ∧
      (∀ r, ¬ (qr.2.rows.size ≤ r ∧ r < qr.2.rows.size + 504 ∨ r < 11) →
        ((membership 22).outputsK ins).getD r 0 = bK (((membership 22).outputs ins).getD r false)) := by
  have h11 := S_ge
  have hS := size_lt_random
  have hsz := (bits_facts ins).2.2
  have hsz' : (((membership 22).outputs ins).map fun b => if b then (1 : K) else 0).size = 2 ^ 22 := by
    rw [Array.size_map, hsz]
  have key := foldl_set (gK (membership 22)) 0 DReads gK_loc (List.range' qr.2.rows.size 504 ++ List.range 11)
    (((membership 22).outputs ins).map fun b => if b then (1 : K) else 0)
    (dOrder_pairwise _ _ h11 (by omega))
    (fun r hr => by rw [hsz']; simp only [List.mem_append, List.mem_range'_1, List.mem_range] at hr; omega)
    (fun r hr hd => by
      have hr' : r < 2 ^ 22 := by simp only [List.mem_append, List.mem_range'_1, List.mem_range] at hr; omega
      have := dReads_self hr' hd
      simp only [List.mem_append, List.mem_range'_1, List.mem_range] at hr
      omega)
  rw [outputsK_fold, dPacking]
  refine ⟨fun r hr => (key r ?_).1, fun r hr => ?_⟩
  · simp only [List.mem_append, List.mem_range'_1, List.mem_range]; omega
  · rw [foldl_set_out _ _ _ _ r (by
        simp only [publicRows, publicWords, List.mem_append, List.mem_range'_1, List.mem_range]; omega),
      getD_map_bK]

theorem gateBits_K (a b c : Bool) : bK (gateBits a b c) = gateK (bK a) (bK b) (bK c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

attribute [local irreducible] Circuit.outputs Circuit.outputsK

/-- A source of a built row, read over `K`, is its bit. -/
theorem readK_bit (ins : List Bool) {s : Src} {B : ℕ} (hB : B ≤ qr.2.rows.size)
    (hs : s = .zero ∨ s = .one ∨ ∃ r', s = .row r' ∧ 11 ≤ r' ∧ r' < B) :
    readK ((membership 22).outputsK ins) s = bK (readBit ((membership 22).outputs ins) s) := by
  rcases hs with rfl | rfl | ⟨r', rfl, h1, h2⟩
  · simp [readK, readBit, bK]
  · simp [readK, readBit, bK]
  · rw [readK_row, readBit_row]
    exact (K_facts ins).2 r' (by omega)

/-- **Every used row holds its gate's output over `K`** on what it reads. -/
theorem outK_gate (ins : List Bool) (r : ℕ) (hr : r < usedR) :
    ((membership 22).outputsK ins).getD r 0 = gK (membership 22) r ((membership 22).outputsK ins) := by
  have hS := size_lt_random
  have h11 := S_ge
  have hU := usedR_eq
  by_cases hL : qr.2.rows.size ≤ r ∧ r < qr.2.rows.size + 504 ∨ r < 11
  · exact (K_facts ins).1 r hL
  · have h3 : r < qr.2.rows.size := by omega
    rw [(K_facts ins).2 r hL, (bits_facts ins).1 r (by omega)]
    unfold gBits gK
    rw [drows_getD r (by omega), v5cRow, ite_eq_right (show ¬ r < 11 by omega), closedRow_built (by omega) (by omega) h3,
      gateBits_K]
    rcases builder_row r (by omega) h3 with ⟨-, hrow⟩ | ⟨-, hs⟩
    · rw [hrow]
      have e := readK_bit ins (s := .row r) le_rfl (Or.inr (Or.inr ⟨r, rfl, by omega, h3⟩))
      rw [e]
    · rw [readK_bit ins h3.le (hs _ (List.mem_cons_self ..)),
        readK_bit ins h3.le (hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
        readK_bit ins h3.le (hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))]

/-! ## The cells -/

theorem cellsOf_getD (c : Circuit) (ins : List Bool) (r j : ℕ) (hr : r < c.rows.size) (hj : j < 4) :
    (c.cellsOf ins).getD (4 * r + j) 0 =
      if j = 0 then readK (c.outputsK ins) (c.rows.getD r idle).x
      else if j = 1 then readK (c.outputsK ins) (c.rows.getD r idle).y
      else if j = 2 then readK (c.outputsK ins) (c.rows.getD r idle).c
      else (c.outputsK ins).getD r 0 := by
  have h1 : (4 * r + j) / 4 = r := by omega
  have h2 : (4 * r + j) % 4 = j := by omega
  unfold Circuit.cellsOf
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, show 4 * r + j < 4 * c.rows.size by omega,
    dite_true, Option.getD_some, h1, h2]
  interval_cases j <;> rfl

/-- A reading cell holds what it reads. -/
theorem cellsOf_src (c : Circuit) (ins : List Bool) (r j : ℕ) (hr : r < c.rows.size) (hj : j < 3) :
    (c.cellsOf ins).getD (4 * r + j) 0 = readK (c.outputsK ins)
      (if j = 0 then (c.rows.getD r idle).x else if j = 1 then (c.rows.getD r idle).y else (c.rows.getD r idle).c) := by
  rw [cellsOf_getD c ins r j hr (by omega)]
  interval_cases j <;> rfl

/-- A `V` cell holds its row's output. -/
theorem cellsOf_out (c : Circuit) (ins : List Bool) (r : ℕ) (hr : r < c.rows.size) :
    (c.cellsOf ins).getD (4 * r + 3) 0 = (c.outputsK ins).getD r 0 := by
  rw [cellsOf_getD c ins r 3 hr (by omega)]
  rfl

end Membership.Completeness.Honest

end
