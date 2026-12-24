-- New here: what a row of `SET`, `DEREF` or `JUMP` puts on the bus.
module

public import Pi1.Complete.Core.Trace.Bus.Arith

/-!
# The rows of `SET`, `DEREF` and `JUMP`

As `Arith.lean`, for the three other one-row instructions: `SET`'s written word is its constant (`set_bus`), `DEREF`'s
stored word is the source its mode selects (`deref_bus`: the flags' gated sum, in characteristic two), `JUMP`'s next
state is the jump's or the next instruction's (`jump_bus`); a word read as a pointer, a condition, a destination or a
frame is in `K`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core
open KeccakVmProofs.Tables (SP spEval spEval_nil)

theorem add_self_K (x : K) : x + x = 0 := by
  rw [← mul_one x, ← mul_add, Pi1.Complete.Core.Trace.two_eq_zero, mul_zero]

/-- A word in `K` is its limb `0`. -/
theorem eq_ofLimbs_of_inK {v : E} (h : IsInK v) : (⟨v.c0, 0, 0⟩ : E) = v := by
  obtain ⟨h1, h2⟩ := h
  cases v
  simp only [E.limb] at h1 h2
  simp_all

/-- `SET`'s tuples at a row of its values. -/
theorem set_bus (program : Program) {i : ℕ} {o : K} {k : E} (hcode : program.code[i]? = some (.setConstant o k))
    {pc fp bc : K} (hpc : g ^ i = pc) (a : E × K) (ha : a.1 = k) :
    RowBus program i pc fp bc (g * pc, fp) 2 [pc, fp, o, k.c0, k.c1, k.c2, a.2, bc] [fp * o] [a] := by
  subst ha
  refine ⟨?_, ?_⟩
  · have h := rowTuples_eq ⟨2, by decide⟩ true [pc, fp, o, a.1.c0, a.1.c1, a.1.c2, a.2, bc].toArray rfl
    simp only [↓reduceIte] at h
    rw [h]
    bus_eval
    simp only [eval_btS _ _ _ _ _ (by decide : [vr 2, vr 3, vr 4, vr 5, ([] : SP)].length ≤ 12), btT_eq hcode,
      spEval_vr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, one_mul, spEval_nil, ofK_zero,
      List.cons.injEq, and_true, true_and, List.map_cons, List.map_nil, kc_one, kc_two, add_assoc, spEval_cst]
    bus_slots hpc
  · have h := rowTuples_eq ⟨2, by decide⟩ false [pc, fp, o, a.1.c0, a.1.c1, a.1.c2, a.2, bc].toArray rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h]
    bus_eval
    simp only [eval_btS _ _ _ _ _ (by decide : [vr 2, vr 3, vr 4, vr 5, ([] : SP)].length ≤ 12), btT_eq hcode,
      spEval_vr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, one_mul, spEval_nil, ofK_zero,
      List.cons.injEq, and_true, true_and, List.map_cons, List.map_nil, kc_one, kc_two, add_assoc, spEval_cst]
    bus_slots hpc

/-- `DEREF`'s stored word at a row of its values: the source its mode selects. -/
theorem deref_store (mode : DerefMode) (pc fp : K) (l : E) :
    (⟨l.c0 + ((derefFlags mode).1 * l.c0 + ((derefFlags mode).2 * l.c0 +
        (g ^ 2 * (pc * (derefFlags mode).1) + fp * (derefFlags mode).2))),
      l.c1 + ((derefFlags mode).1 * l.c1 + (derefFlags mode).2 * l.c1),
      l.c2 + ((derefFlags mode).1 * l.c2 + (derefFlags mode).2 * l.c2)⟩ : E) = derefSource mode ⟨pc, fp⟩ l := by
  cases mode <;> simp [derefFlags, derefSource, add_self_K, ofK, State.mk, ← add_assoc, mul_comm]

/-- `DEREF`'s tuples at a row of its values. -/
theorem deref_bus (program : Program) {i : ℕ} {o1 o2 o3 : K} {mode : DerefMode}
    (hcode : program.code[i]? = some (.deref o1 o2 o3 mode)) {pc fp bc : K} (hpc : g ^ i = pc) (p t l : E × K)
    (hp : IsInK p.1) (ht : t.1 = derefSource mode ⟨pc, fp⟩ l.1) :
    RowBus program i pc fp bc (g * pc, fp) 3
      [pc, fp, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2, p.1.c0, l.1.c0, l.1.c1, l.1.c2, p.2, t.2, l.2,
        bc] [fp * o1, p.1.c0 * o2, fp * o3] [p, t, l] := by
  refine ⟨?_, ?_⟩
  · have h := rowTuples_eq ⟨3, by decide⟩ true
      [pc, fp, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2, p.1.c0, l.1.c0, l.1.c1, l.1.c2, p.2, t.2, l.2,
        bc].toArray rfl
    simp only [↓reduceIte] at h
    rw [h]
    bus_eval
    simp only [eval_btS _ _ _ _ _ (by decide : [vr 2, vr 3, vr 4, vr 5, vr 6].length ≤ 12), btT_eq hcode,
      spEval_vr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, one_mul, spEval_nil, ofK_zero,
      List.cons.injEq, and_true, true_and, List.map_cons, List.map_nil, kc_one, kc_two, add_assoc, spEval_cst,
      eq_ofLimbs_of_inK hp, ht]
    refine ⟨?_, by rw [deref_store]⟩
    bus_slots hpc
  · have h := rowTuples_eq ⟨3, by decide⟩ false
      [pc, fp, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2, p.1.c0, l.1.c0, l.1.c1, l.1.c2, p.2, t.2, l.2,
        bc].toArray rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h]
    bus_eval
    simp only [eval_btS _ _ _ _ _ (by decide : [vr 2, vr 3, vr 4, vr 5, vr 6].length ≤ 12), btT_eq hcode,
      spEval_vr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, one_mul, spEval_nil, ofK_zero,
      List.cons.injEq, and_true, true_and, List.map_cons, List.map_nil, kc_one, kc_two, add_assoc, spEval_cst,
      eq_ofLimbs_of_inK hp, ht]
    refine ⟨?_, by rw [deref_store]⟩
    bus_slots hpc

/-- `JUMP`'s tuples at a row of its values: the next state the jump's if the condition is nonzero. -/
theorem jump_bus (program : Program) {i : ℕ} {oc od of : K} (hcode : program.code[i]? = some (.jump oc od of))
    {pc fp bc : K} (hpc : g ^ i = pc) (x y z : E × K) (hx : IsInK x.1) (hy : IsInK y.1) (hz : IsInK z.1) :
    RowBus program i pc fp bc (if x.1.c0 = 0 then (g * pc, fp) else (y.1.c0, z.1.c0)) 4
      [pc, fp, oc, od, of, x.1.c0, y.1.c0, z.1.c0, x.2, y.2, z.2, bc, x.1.c0⁻¹, if x.1.c0 = 0 then 0 else 1]
      [fp * oc, fp * od, fp * of] [x, y, z] := by
  refine ⟨?_, ?_⟩
  · have h := rowTuples_eq ⟨4, by decide⟩ true
      [pc, fp, oc, od, of, x.1.c0, y.1.c0, z.1.c0, x.2, y.2, z.2, bc, x.1.c0⁻¹,
        if x.1.c0 = 0 then 0 else 1].toArray rfl
    simp only [↓reduceIte] at h
    rw [h]
    bus_eval
    simp only [eval_btS _ _ _ _ _ (by decide : [vr 2, vr 3, vr 4, ([] : SP), []].length ≤ 12), btT_eq hcode,
      spEval_vr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, one_mul, spEval_nil, ofK_zero,
      List.cons.injEq, and_true, true_and, List.map_cons, List.map_nil, kc_one, kc_two, add_assoc, spEval_cst,
      eq_ofLimbs_of_inK hx, eq_ofLimbs_of_inK hy, eq_ofLimbs_of_inK hz]
    refine ⟨?_, ?_⟩
    · by_cases h0 : x.1.c0 = 0
      · simp [h0]
      · simp [h0, add_self_K]
    · bus_slots hpc
  · have h := rowTuples_eq ⟨4, by decide⟩ false
      [pc, fp, oc, od, of, x.1.c0, y.1.c0, z.1.c0, x.2, y.2, z.2, bc, x.1.c0⁻¹,
        if x.1.c0 = 0 then 0 else 1].toArray rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h]
    bus_eval
    simp only [eval_btS _ _ _ _ _ (by decide : [vr 2, vr 3, vr 4, ([] : SP), []].length ≤ 12), btT_eq hcode,
      spEval_vr, toArray_getD, List.getD_cons_zero, List.getD_cons_succ, kc_zero, one_mul, spEval_nil, ofK_zero,
      List.cons.injEq, and_true, true_and, List.map_cons, List.map_nil, kc_one, kc_two, add_assoc, spEval_cst,
      eq_ofLimbs_of_inK hx, eq_ofLimbs_of_inK hy, eq_ofLimbs_of_inK hz]
    bus_slots hpc

end Pi1.Complete.Core.Trace.Bus

end
