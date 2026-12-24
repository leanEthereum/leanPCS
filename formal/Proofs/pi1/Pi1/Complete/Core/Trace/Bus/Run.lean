-- New here: the bus balances along the run.
module

public import Pi1.Complete.Core.Trace.Bus.Row
public import Pi1.Complete.Core.Trace.Bus.Reads

/-!
# The bus along the run

Each step of the trace's run, where the machine steps, appends one row to its table; the row pulls what the
boundary holds (the state, the instruction's and the read words' current tuples) and pushes what replaces it, so the
balance `Inv` holds after the step if it held before (`step_inv`), hence along the whole run (`run_inv`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core Pi1.Complete.Core.Trace

/-- A flat map whose entry at `t` grows by `X`, the others unchanged. -/
theorem flatMap_update_perm {α β : Type} (F F' : α → List β) (X : List β) (t : α) :
    ∀ l : List α, l.Nodup → t ∈ l → (∀ a ∈ l, a ≠ t → F' a = F a) → F' t = F t ++ X →
      (l.flatMap F').Perm (l.flatMap F ++ X)
  | [], _, ht, _, _ => absurd ht List.not_mem_nil
  | a :: l, hn, ht, hF, hT => by
    rw [List.nodup_cons] at hn
    simp only [List.flatMap_cons, List.append_assoc]
    by_cases ha : a = t
    · subst ha
      have hl : l.flatMap F' = l.flatMap F := by
        apply List.flatMap_congr
        intro x hx
        exact hF x (List.mem_cons_of_mem _ hx) (fun e ↦ hn.1 (e ▸ hx))
      rw [hT, hl, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · rw [hF a List.mem_cons_self ha]
      refine List.Perm.append_left _ ?_
      exact flatMap_update_perm F F' X t l hn.2 ((List.mem_cons.mp ht).resolve_left (Ne.symm ha))
        (fun x hx ↦ hF x (List.mem_cons_of_mem _ hx)) hT

/-- **The rows' tuples after a row is appended** to table `t`. -/
theorem sideOf_push (s : TraceState) (t : ℕ) (ht : t < nTables) (hsz : s.rows.size = nTables) (row : Array K)
    (side : Flushes → List (List Form)) :
    (sideOf ⟨s.pc, s.fp, s.memoryReads, s.bytecodeReads, s.rows.modify t (·.push row)⟩ side).Perm
      (sideOf s side ++ rowTuples t side row) := by
  unfold sideOf
  refine flatMap_update_perm _ _ _ t _ List.nodup_range (List.mem_range.mpr ht) (fun a ha hat ↦ ?_) ?_
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Ne.symm hat]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify,
      Array.getElem?_eq_getElem (show t < s.rows.size by rw [hsz]; exact ht)]

/-- The sizes along the run. -/
def Sizes (env : TraceEnv) (κ : ℕ) (s : TraceState) : Prop :=
  s.memoryReads.size = 2 ^ κ ∧ s.bytecodeReads.size = 2 ^ env.program.logSize ∧ s.rows.size = nTables

/-- **One step keeps the bus balanced**, to the machine's next state. -/
theorem step_inv {env : TraceEnv} {κ : ℕ} (hidx : MemIndexed env κ) (hci : CodeIndexed env)
    (hpow : ∀ k, env.pow k = g ^ k) (hκ : κ ≤ 32) (hlb : env.program.logSize ≤ 32) {s₀ s s' : TraceState}
    {r r' : State} (hpc : s.pc = r.pc) (hfp : s.fp = r.fp) (hst : step env.program κ env.memory r = some r')
    (hts : traceStep env s = some s') (hsz : Sizes env κ s) (hinv : Inv env s₀ s) :
    Inv env s₀ s' ∧ s'.pc = r'.pc ∧ s'.fp = r'.fp ∧ Sizes env κ s' := by
  obtain ⟨hm, hb, hr⟩ := hsz
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
  obtain ⟨ins, hf, he⟩ := hst
  unfold Program.fetch at hf
  obtain ⟨i, hi, hins⟩ := Option.bind_eq_some_iff.mp hf
  have hb32 : 2 ^ env.program.logSize < 2 ^ 64 - 1 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hlb) (by norm_num)
  have e : gLog? env.program.logSize r.pc = findIndex r.pc (2 ^ env.program.logSize) 0 (g ^ 0) := by
    rw [pow_zero]; rfl
  obtain ⟨-, hi2, hgi⟩ := KeccakVmProofs.findIndex_some _ 0 i (e ▸ hi)
  simp only [zero_add] at hi2
  obtain ⟨pc, fp, mr, br, rows⟩ := s
  simp only at hpc hfp hm hb hr hinv
  subst hpc hfp
  simp only [traceStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hts
  obtain ⟨i', hi', ins', hins', ⟨row, next, mr'⟩, hrow, hs'⟩ := hts
  rw [hci, hi, Option.some.injEq] at hi'
  subst hi'
  rw [hins, Option.some.injEq] at hins'
  subst hins'
  simp only [Option.pure_def, Option.some.injEq] at hs'
  subst hs'
  obtain ⟨hnext, addrs, out, hrd, hbus⟩ := instrRow_bus hidx hins hgi he hrow
  subst hnext
  obtain ⟨hmr, hmem⟩ := readWords_bus hidx hpow hκ addrs mr out mr' hrd hm
  have hti : ins.opcode.index < nTables := by
    cases ins <;> simp [Instr.opcode, Spec.KeccakVm.Opcode.index, nTables]
  have hbl : i < (bcList env.program br).length := by rw [length_bcList, hb]; exact hi2
  have hbset := append_perm_set (bcList env.program br) i hbl (btT env.program i (g ^ (br.getD i 0 + 1)))
  rw [← bcList_set] at hbset
  have hbi : (bcList env.program br)[i] = btT env.program i (g ^ br.getD i 0) := by
    simp [bcList]
  rw [hbi] at hbset
  have hpush : (sideOf ⟨r'.pc, r'.fp, mr', br.set! i (br.getD i 0 + 1),
      rows.modify ins.opcode.index (·.push row.toArray)⟩ (·.push)).Perm
      (sideOf ⟨r.pc, r.fp, mr, br, rows⟩ (·.push) ++ rowTuples ins.opcode.index (·.push) row.toArray) :=
    sideOf_push ⟨r.pc, r.fp, mr, br, rows⟩ _ hti hr row.toArray (·.push)
  have hpull : (sideOf ⟨r'.pc, r'.fp, mr', br.set! i (br.getD i 0 + 1),
      rows.modify ins.opcode.index (·.push row.toArray)⟩ (·.pull)).Perm
      (sideOf ⟨r.pc, r.fp, mr, br, rows⟩ (·.pull) ++ rowTuples ins.opcode.index (·.pull) row.toArray) :=
    sideOf_push ⟨r.pc, r.fp, mr, br, rows⟩ _ hti hr row.toArray (·.pull)
  refine ⟨?_, rfl, rfl, by simp [hmr, hm], by simp [Array.set!_eq_setIfInBounds, hb], by simp [hr]⟩
  have hP := hbus.push
  have hQ := hbus.pull
  rw [hpow, show g * g ^ br.getD i 0 = g ^ (br.getD i 0 + 1) by rw [pow_succ']] at hP
  rw [hpow] at hQ
  simp only [Inv, boundary] at hinv ⊢
  rw [List.perm_iff_count] at hinv hmem hbset hpush hpull ⊢
  intro x
  have a1 := hinv x
  have a2 := hmem x
  have a3 := hbset x
  have a4 := hpush x
  have a5 := hpull x
  simp only [hP, hQ, List.count_append, List.count_cons, List.count_nil] at a1 a2 a3 a4 a5 ⊢
  omega

/-- **The run keeps the bus balanced**, to the machine's last state. -/
theorem run_inv {env : TraceEnv} {κ : ℕ} (hidx : MemIndexed env κ) (hci : CodeIndexed env)
    (hpow : ∀ k, env.pow k = g ^ k) (hκ : κ ≤ 32) (hlb : env.program.logSize ≤ 32) (s₀ : TraceState) :
    ∀ (n : ℕ) (s sf : TraceState) (r rf : State), run env.program κ env.memory n r = some rf →
      traceRun env n s = some sf → s.pc = r.pc → s.fp = r.fp → Sizes env κ s → Inv env s₀ s →
      Inv env s₀ sf ∧ sf.pc = rf.pc ∧ sf.fp = rf.fp ∧ Sizes env κ sf
  | 0, s, sf, r, rf, hr, hs, hpc, hfp, hsz, hinv => by
    simp only [run, Option.some.injEq] at hr
    simp only [traceRun, Option.some.injEq] at hs
    subst hr hs
    exact ⟨hinv, hpc, hfp, hsz⟩
  | n + 1, s, sf, r, rf, hr, hs, hpc, hfp, hsz, hinv => by
    unfold run at hr
    split_ifs at hr with hfin
    obtain ⟨r', hst, hr'⟩ := Option.bind_eq_some_iff.mp hr
    unfold traceRun at hs
    have : s.pc ≠ env.program.finalPc := hpc ▸ hfin
    simp only [this, ↓reduceIte] at hs
    obtain ⟨s', hts, hs'⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hinv', hpc', hfp', hsz'⟩ := step_inv hidx hci hpow hκ hlb hpc hfp hst hts hsz hinv
    exact run_inv hidx hci hpow hκ hlb s₀ n s' sf r' rf hr' hs' hpc' hfp' hsz' hinv'

end Pi1.Complete.Core.Trace.Bus

end
