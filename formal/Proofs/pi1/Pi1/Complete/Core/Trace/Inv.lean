-- New here: the honest trace's run keeps its rows rows.
module

public import Pi1.Complete.Core.Trace.Rows

/-!
# The run's invariant

Along `traceRun`, every row recorded in table `t` is a row of table `t` (`RowOk`), and the read counts keep their
sizes (`traceRun_ok`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1.Prover

/-- **The run's state is sound**: six tables of rows of their tables, the read counts of `2^lm` and `2^lb`. -/
def StateOk (lm lb : ℕ) (s : TraceState) : Prop :=
  s.rows.size = nTables ∧ s.memoryReads.size = 2 ^ lm ∧ s.bytecodeReads.size = 2 ^ lb ∧
    ∀ t, ∀ row ∈ (s.rows.getD t #[]).toList, RowOk t row.toList

theorem traceStep_ok {env : TraceEnv} (hp : PowOk env) {lm lb : ℕ} {s s' : TraceState} (hs : StateOk lm lb s)
    (h : traceStep env s = some s') : StateOk lm lb s' := by
  obtain ⟨pc, fp, mrs, brs, rows⟩ := s
  obtain ⟨hn, hm, hb, hrows⟩ := hs
  simp only [traceStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, -, ins, -, ⟨row, next, mr⟩, hrow, he⟩ := h
  simp only [Option.pure_def, Option.some.injEq] at he
  subst he
  obtain ⟨hrowok, hmr⟩ := instrRow_ok hp (hp _) hrow
  refine ⟨by simpa using hn, by simpa [hmr] using hm, by simpa [Array.set!_eq_setIfInBounds] using hb,
    fun t r hr ↦ ?_⟩
  simp only at hr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify] at hr
  split_ifs at hr with hit
  · subst hit
    cases hget : rows[ins.opcode.index]? with
    | none => simp [hget] at hr
    | some arr =>
      simp only [hget, Option.map_some, Option.getD_some, Array.toList_push, List.mem_append,
        List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hrows _ r (by rw [Array.getD_eq_getD_getElem?, hget]; exact hr)
      · simpa using hrowok
  · exact hrows t r (by rw [Array.getD_eq_getD_getElem?]; exact hr)

/-- **The run keeps its state sound**. -/
theorem traceRun_ok {env : TraceEnv} (hp : PowOk env) {lm lb : ℕ} :
    ∀ (n : ℕ) (s sf : TraceState), StateOk lm lb s → traceRun env n s = some sf → StateOk lm lb sf
  | 0, s, sf, hs, h => by
    simp only [traceRun, Option.some.injEq] at h
    exact h ▸ hs
  | n + 1, s, sf, hs, h => by
    unfold traceRun at h
    split_ifs at h
    obtain ⟨s', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact traceRun_ok hp n s' sf (traceStep_ok hp hs h1) h2

end Pi1.Complete.Core.Trace

end

/-- info: 'Pi1.Complete.Core.Trace.traceRun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.traceRun_ok
