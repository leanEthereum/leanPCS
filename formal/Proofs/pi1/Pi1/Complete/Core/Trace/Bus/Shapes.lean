-- New here: the bus tuples' polynomials evaluated, and an instruction's tuple.
module

public import Pi1.Complete.Core.Trace.Bus.Eval

/-!
# The tuples' shapes

The polynomials of `rawSide`, evaluated at a row, are the bus's tuples of the values they read: `stS` a state's
(`eval_stS`), `mtS` a memory word's (`eval_mtS`), `btS` an instruction's (`eval_btS`). An instruction's tuple in the
setup is its bus entry (`btT_eq`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core
open KeccakVmProofs.Tables (SP spEval spNorm monoVal)

/-- The evaluation at a row. -/
abbrev ev (R : ℕ → K) : List SP → List E := List.map fun p ↦ ofK (spEval R p)

theorem pad16_eq_of_length {u : List E} (h : u.length = 16) : pad16 u = u := by
  apply List.ext_getElem
  · simp [pad16, h]
  · intro s h1 h2
    simp [pad16, List.getElem?_eq_getElem h2]

/-- Padding, then evaluating, is evaluating, then padding. -/
theorem ev_pad (R : ℕ → K) (l : List SP) (hl : l.length ≤ 16) : ev R (pad l) = pad16 (ev R l) := by
  apply List.ext_getElem
  · simp [pad, pad16]; omega
  · intro s h1 h2
    simp only [pad16, List.getElem_map, List.getElem_range]
    simp only [ev, List.length_map, pad, List.length_append, List.length_replicate] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    simp only [pad]
    by_cases hs : s < l.length
    · rw [List.getElem_append_left hs, List.getElem?_eq_getElem hs]; rfl
    · rw [List.getElem_append_right (by omega), List.getElem_replicate, List.getElem?_eq_none (by omega)]
      simp [spEval]

@[simp] theorem spEval_cst (R : ℕ → K) (c : K) : spEval R (cst c) = c := by
  simp [cst, spEval, monoVal]

/-- `vr i e` evaluates to `kc e * R i`. -/
@[simp] theorem spEval_vr (R : ℕ → K) (i e : ℕ) : spEval R (vr i e) = kc e * R i := by
  simp [vr, spEval, monoVal]

/-- `pr i j e` evaluates to `kc e * (R i * R j)`. -/
@[simp] theorem spEval_pr (R : ℕ → K) (i j e : ℕ) : spEval R (pr i j e) = kc e * (R i * R j) := by
  simp only [pr, spEval, monoVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero]
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm (R j)]

/-- `spEval` of the empty list is `0`. -/
@[simp] theorem spEval_nil (R : ℕ → K) : spEval R [] = 0 := rfl

/-- `gen` is `ofK g`. -/
theorem gen_eq_ofK : gen = ofK g := by decide

/-- The coefficient `g^e`. -/
theorem kc_eq (e : ℕ) : kc e = g ^ e := by
  show (gen ^ e).c0 = _
  have h : ofK g ^ e = ofK (g ^ e) := (map_pow (algebraMap K E) g e).symm
  rw [gen_eq_ofK, h]
  rfl

set_option maxRecDepth 100000 in
/-- `kc 0 = 1`. -/
theorem kc_zero : kc 0 = 1 := by decide +kernel
set_option maxRecDepth 100000 in
/-- `kc 1 = g`. -/
theorem kc_one : kc 1 = g := by decide +kernel
set_option maxRecDepth 100000 in
/-- `kc 2 = g^2`. -/
theorem kc_two : kc 2 = g ^ 2 := by decide +kernel

/-- **A state's polynomials**, evaluated. -/
theorem eval_stS (R : ℕ → K) (a b : SP) : ev R (stS a b) = stT (spEval R a) (spEval R b) := by
  rw [stS, ev_pad R _ (by simp)]
  simp [stT, sepState]

/-- **A memory word's polynomials**, evaluated. -/
theorem eval_mtS (R : ℕ → K) (a cnt v0 v1 v2 : SP) :
    ev R (mtS a cnt [v0, v1, v2]) = mtT (spEval R a) (spEval R cnt) ⟨spEval R v0, spEval R v1, spEval R v2⟩ := by
  rw [mtS, ev_pad R _ (by simp)]
  simp only [mtT, ev, List.cons_append, List.nil_append, List.map_cons, List.map_nil, spEval_cst]
  rfl

/-- **An instruction's polynomials**, evaluated. -/
theorem eval_btS (R : ℕ → K) (pc cnt : SP) (op : ℕ) (ops : List SP) (h : ops.length ≤ 12) :
    ev R (btS pc cnt op ops) =
      pad16 ([Spec.KeccakVm.sepBytecode, ofK (spEval R pc), ofK (spEval R cnt), ofK (kc op)] ++ ev R ops) := by
  rw [btS, ev_pad R _ (by simp; omega)]
  simp only [ev, List.cons_append, List.nil_append, List.map_cons, spEval_cst]
  rfl

theorem ofK_sepBytecode : ofK Spec.Pi1.sepBytecode = Spec.KeccakVm.sepBytecode := by decide

/-- **An instruction's tuple in the setup** is its bus entry: `SEP_BYTECODE`, its pc `g^i`, the count, its entry. -/
theorem btT_eq {program : Program} {i : ℕ} {ins : Instr} (h : program.code[i]? = some ins) (c : K) :
    btT program i c =
      pad16 ([Spec.KeccakVm.sepBytecode, ofK (g ^ i), ofK c] ++ (entry ins).map ofK) := by
  have hl : (entry ins).length = 8 := by cases ins <;> rfl
  rw [btT, pad16_eq_of_length (by simp [bytecodeTuple])]
  apply List.ext_getElem
  · simp [bytecodeTuple, pad16]
  · intro s h1 h2
    simp only [bytecodeTuple, List.length_map, List.length_range] at h1
    simp only [bytecodeTuple, List.getElem_map, List.getElem_range, pad16]
    have ht : (program.tuples.getD i #[]) = encodeSlots ins := by
      simp [Program.tuples, Array.getD_eq_getD_getElem?, Array.getElem?_map, h]
    interval_cases s
    all_goals simp [tupleSlotOf, ht, encodeSlots, gk, List.getD_eq_getElem?_getD, hl, ofK_sepBytecode]

end Pi1.Complete.Core.Trace.Bus

end
