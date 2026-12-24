-- New here: what a row of `XOR`, `MUL` or `SET` puts on the bus.
module

public import Pi1.Complete.Core.Trace.Bus.Shapes

/-!
# The rows of `XOR`, `MUL` and `SET`

A row the run makes for an instruction the machine executes pulls the state, the instruction with its count and each
word it reads with its count, and pushes the next state and the same with the counts times `g` (`RowBus`): the
words its forms push for the written cell are the ones the machine reads there, by the instruction's check
(`vC = vA + vB`, `vC = vA · vB`, `v = k`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core
open KeccakVmProofs.Tables (SP spEval)

/-- **What a row puts on the bus**: it pulls the state, the instruction with its count `bc`, each word it reads with
its count; it pushes the next state, the instruction with `g · bc`, each word with its count times `g`. -/
structure RowBus (program : Program) (i : ℕ) (pc fp bc : K) (next : K × K) (t : ℕ) (row : List K)
    (addrs : List K) (out : List (E × K)) : Prop where
  push : rowTuples t (·.push) row.toArray = stT next.1 next.2 :: btT program i (g * bc) :: memPush addrs out
  pull : rowTuples t (·.pull) row.toArray = stT pc fp :: btT program i bc :: memPull addrs out

theorem E_eta (v : E) : (⟨v.c0, v.c1, v.c2⟩ : E) = v := rfl

theorem toArray_getD (l : List K) (c : ℕ) : l.toArray.getD c 0 = l.getD c 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- Two lists padded alike: equal entries below sixteen. -/
theorem pad16_congr {u v : List E} (h : ∀ s < 16, u.getD s 0 = v.getD s 0) : pad16 u = pad16 v := by
  unfold pad16
  apply List.map_congr_left
  intro s hs
  exact h s (List.mem_range.mp hs)

@[simp] theorem ofK_spEval_nil (R : ℕ → K) : ofK (spEval R []) = 0 := by simp

/-- Reads where the machine reads: the reads' words are the machine's. -/
theorem readWords_det {env : TraceEnv} {κ : ℕ} (hidx : MemIndexed env κ) {addrs : List K} {reads : Array ℕ}
    {vals : List E} (hv : addrs.mapM (readMemory κ env.memory) = some vals) {out : List (E × K)} {reads' : Array ℕ}
    (h : readWords env addrs reads = some (out, reads')) : out.map Prod.fst = vals := by
  obtain ⟨out', r', h', hm⟩ := readWords_of_mapM hidx addrs reads vals hv
  rw [h] at h'
  cases h'
  exact hm

/-- The row of `XOR` or `MUL` as its list. -/
theorem arith_row (pc fp oA oB oC bc : K) (a b c : E × K) :
    [pc, fp, oA, oB, oC] ++ limbs ([a, b, c].getD 0 default).1 ++ limbs ([a, b, c].getD 1 default).1 ++
        [a, b, c].map (·.2) ++ [bc] =
      [pc, fp, oA, oB, oC, a.1.c0, a.1.c1, a.1.c2, b.1.c0, b.1.c1, b.1.c2, a.2, b.2, c.2, bc] := rfl

/-- The simp set evaluating a table's polynomials at an explicit row. -/
macro "bus_eval" : tactic => `(tactic| simp only [rawSide, ce, ↓reduceIte, List.map_cons, List.map_nil, eval_stS,
  eval_mtS, spEval_vr, spEval_pr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, kc_one, kc_two,
  one_mul, memPush, memPull, List.zip_cons_cons, List.zip_nil_right, spEval_nil, ofK_zero, arithResult,
  KeccakVmProofs.Tables.spEval_cons, KeccakVmProofs.Tables.monoVal, List.prod_cons, List.prod_nil, mul_one,
  add_zero, E_eta, Nat.reduceBEq, Bool.false_eq_true, List.cons.injEq, true_and, and_true])

/-- The simp set closing an instruction's tuple, slot by slot. -/
macro "bus_slots" hpc:term : tactic => `(tactic| (apply pad16_congr; intro s hs; interval_cases s <;>
  simp [entry, Opcode.code, gk, $hpc:term, Spec.KeccakVm.Opcode.index, kc_zero, kc_one, kc_two, kc_eq]))

/-- `XOR`'s and `MUL`'s tuples at a row of their values. -/
theorem arith_bus (program : Program) {i : ℕ} {oA oB oC : K} (mul : Bool) {ins : Instr}
    (hins : ins = if mul then .mulNative oA oB oC else .xor oA oB oC)
    (hcode : program.code[i]? = some ins) {pc fp bc : K} (hpc : g ^ i = pc) (a b c : E × K)
    (hc : c.1 = if mul then a.1 * b.1 else a.1 + b.1) :
    RowBus program i pc fp bc (g * pc, fp) (if mul then 1 else 0)
      [pc, fp, oA, oB, oC, a.1.c0, a.1.c1, a.1.c2, b.1.c0, b.1.c1, b.1.c2, a.2, b.2, c.2, bc]
      [fp * oA, fp * oB, fp * oC] [a, b, c] := by
  subst hins
  cases mul
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcode hc ⊢
    refine ⟨?_, ?_⟩
    · have h := rowTuples_eq ⟨0, by decide⟩ true
        [pc, fp, oA, oB, oC, a.1.c0, a.1.c1, a.1.c2, b.1.c0, b.1.c1, b.1.c2, a.2, b.2, c.2, bc].toArray rfl
      simp only [↓reduceIte] at h
      rw [h]
      bus_eval
      simp only [eval_btS _ _ _ _ _ (by decide : [vr 2, vr 3, vr 4, ([] : SP), []].length ≤ 12), btT_eq hcode,
        hc, E.add_def, spEval_vr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, one_mul,
        spEval_nil, ofK_zero, List.cons.injEq, and_true, true_and, List.map_cons, List.map_nil, kc_one, kc_two,
        add_assoc, spEval_cst]
      bus_slots hpc
    · have h := rowTuples_eq ⟨0, by decide⟩ false
        [pc, fp, oA, oB, oC, a.1.c0, a.1.c1, a.1.c2, b.1.c0, b.1.c1, b.1.c2, a.2, b.2, c.2, bc].toArray rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [h]
      bus_eval
      simp only [eval_btS _ _ _ _ _ (by decide : [vr 2, vr 3, vr 4, ([] : SP), []].length ≤ 12), btT_eq hcode,
        hc, E.add_def, spEval_vr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, one_mul,
        spEval_nil, ofK_zero, List.cons.injEq, and_true, true_and, List.map_cons, List.map_nil, kc_one, kc_two,
        add_assoc, spEval_cst]
      bus_slots hpc
  · simp only [↓reduceIte] at hcode hc ⊢
    refine ⟨?_, ?_⟩
    · have h := rowTuples_eq ⟨1, by decide⟩ true
        [pc, fp, oA, oB, oC, a.1.c0, a.1.c1, a.1.c2, b.1.c0, b.1.c1, b.1.c2, a.2, b.2, c.2, bc].toArray rfl
      simp only [↓reduceIte] at h
      rw [h]
      bus_eval
      simp only [eval_btS _ _ _ _ _ (by decide : [vr 2, vr 3, vr 4, ([] : SP), []].length ≤ 12), btT_eq hcode,
        hc, E.mul_def, spEval_vr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, one_mul,
        spEval_nil, ofK_zero, List.cons.injEq, and_true, true_and, List.map_cons, List.map_nil, kc_one, kc_two,
        add_assoc, spEval_cst]
      bus_slots hpc
    · have h := rowTuples_eq ⟨1, by decide⟩ false
        [pc, fp, oA, oB, oC, a.1.c0, a.1.c1, a.1.c2, b.1.c0, b.1.c1, b.1.c2, a.2, b.2, c.2, bc].toArray rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [h]
      bus_eval
      simp only [eval_btS _ _ _ _ _ (by decide : [vr 2, vr 3, vr 4, ([] : SP), []].length ≤ 12), btT_eq hcode,
        hc, E.mul_def, spEval_vr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, one_mul,
        spEval_nil, ofK_zero, List.cons.injEq, and_true, true_and, List.map_cons, List.map_nil, kc_one, kc_two,
        add_assoc, spEval_cst]
      bus_slots hpc

end Pi1.Complete.Core.Trace.Bus

end
