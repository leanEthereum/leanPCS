-- New here: the honest trace's run is the machine's run.
module

public import Pi1.Complete.Core.Trace.Index

/-!
# The honest trace's run

`Spec.Pi1.Prover.traceRun` steps as the machine does (`Spec.KeccakVm.run`), recording one row an instruction. Where
the machine's run succeeds, so does the trace's, through the same registers, and each table gets one row per
instruction of its opcode the machine executes (`traceRun_of_run`; `Spec.KeccakVm.runCount`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1.Prover

variable {env : TraceEnv} {κ : ℕ}

/-- **The environment's memory index is the machine's search** on `2^κ` words. -/
def MemIndexed (env : TraceEnv) (κ : ℕ) : Prop := ∀ a : K, env.memoryIndex[a.lane]? = gLog? κ a

/-- **The environment's bytecode index is the program's fetch search**. -/
def CodeIndexed (env : TraceEnv) : Prop := ∀ a : K, env.bytecodeIndex[a.lane]? = gLog? env.program.logSize a

/-- **Reads** succeed where the machine's do, with its words. -/
theorem readWords_of_mapM (h : MemIndexed env κ) :
    ∀ (addrs : List K) (reads : Array ℕ) (vals : List E),
      addrs.mapM (readMemory κ env.memory) = some vals →
      ∃ out reads', readWords env addrs reads = some (out, reads') ∧ out.map Prod.fst = vals
  | [], reads, vals, hv => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hv
    exact ⟨[], reads, rfl, by simp [hv]⟩
  | a :: rest, reads, vals, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hv
    obtain ⟨v, hv1, vs, hv2, rfl⟩ := hv
    unfold readMemory at hv1
    rw [← h a] at hv1
    obtain ⟨i, hi, hvi⟩ := Option.bind_eq_some_iff.mp hv1
    obtain ⟨out, reads', ho, hm⟩ :=
      readWords_of_mapM h rest (reads.set! i (reads.getD i 0 + 1)) vs hv2
    refine ⟨(v, env.pow (reads.getD i 0)) :: out, reads', ?_, by simp [hm]⟩
    simp only [readWords, hi, hvi, Option.bind_eq_bind, Option.bind_some, ho]
    rfl

/-- Two successful reads make `mapM` return both. -/
theorem mapM_pair {read : K → Option E} {a b : K} {x y : E} (ha : read a = some x) (hb : read b = some y) :
    [a, b].mapM read = some [x, y] := by simp [ha, hb]

/-- Three successful reads make `mapM` return all three. -/
theorem mapM_triple {read : K → Option E} {a b c : K} {x y z : E} (ha : read a = some x) (hb : read b = some y)
    (hc : read c = some z) : [a, b, c].mapM read = some [x, y, z] := by simp [ha, hb, hc]

/-- `mapM` of a mapped list. -/
theorem mapM_map_eq {α β γ : Type} (f : α → β) (g : β → Option γ) :
    ∀ l : List α, (l.map f).mapM g = l.mapM fun x ↦ g (f x)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.mapM_cons, mapM_map_eq f g l]

/-- A word in `K` is zero when its `K` limb is. -/
theorem eq_zero_iff_c0 {x : E} (hx : IsInK x) : x = 0 ↔ x.c0 = 0 := by
  obtain ⟨h1, h2⟩ := hx
  cases x
  simp only [E.limb] at h1 h2
  simp_all only [Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; rfl

/-- **An instruction's row** is made where the machine executes it, with the machine's next registers. -/
theorem instrRow_of_execute (h : MemIndexed env κ) {r r' : State} {ins : Instr}
    (he : executeWith (readMemory κ env.memory) r ins = some r') (bc : K) (reads : Array ℕ) :
    ∃ row reads', instrRow env r.pc r.fp bc reads ins = some (row, (r'.pc, r'.fp), reads') := by
  cases ins with
  | xor oA oB oC | mulNative oA oB oC =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨vA, hA, vB, hB, vC, hC, -, -, he⟩ := he
    obtain ⟨out, reads', ho, -⟩ := readWords_of_mapM h _ reads _ (mapM_triple hA hB hC)
    simp only [Option.pure_def, Option.some.injEq] at he
    subst he
    simp only [instrRow, ho, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, _, rfl⟩
  | setConstant o k =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨v, hv, -, -, he⟩ := he
    obtain ⟨out, reads', ho, -⟩ := readWords_of_mapM h [r.fp * o] reads [v] (by simp [hv])
    simp only [Option.pure_def, Option.some.injEq] at he
    subst he
    simp only [instrRow, ho, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, _, rfl⟩
  | deref o1 o2 o3 mode =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨p, hp, -, -, v3, h3, v2, h2, -, -, he⟩ := he
    obtain ⟨out1, reads1, ho1, hm1⟩ := readWords_of_mapM h [r.fp * o1] reads [p] (by simp [hp])
    obtain ⟨x, rfl⟩ : ∃ x, out1 = [x] := by
      match out1, hm1 with
      | [x], _ => exact ⟨x, rfl⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm1
    obtain ⟨out2, reads2, ho2, -⟩ := readWords_of_mapM h [p.c0 * o2, r.fp * o3] reads1 [v2, v3] (mapM_pair h2 h3)
    simp only [Option.pure_def, Option.some.injEq] at he
    subst he
    simp only [instrRow, ho1, Option.bind_eq_bind, Option.bind_some, List.getD_cons_zero, hm1, ho2]
    exact ⟨_, _, rfl⟩
  | jump oc od of =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨c, hc, d, hd, f, hf, u, hg, he⟩ := he
    have hkc : IsInK c := by
      by_contra hn
      simp [guard, hn] at hg
    obtain ⟨out, reads', ho, hm⟩ := readWords_of_mapM h _ reads _ (mapM_triple hc hd hf)
    match out, hm with
    | [x, y, z], hm =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      simp only [Option.pure_def, Option.some.injEq] at he
      subst he
      simp only [instrRow, ho, Option.bind_eq_bind, Option.bind_some, List.getD_cons_zero, List.getD_cons_succ]
      by_cases h0 : x.1 = 0
      · simp only [h0, ↓reduceIte]
        exact ⟨_, _, rfl⟩
      · have : x.1.c0 ≠ 0 := fun e ↦ h0 ((eq_zero_iff_c0 hkc).mpr e)
        simp only [h0, this, ↓reduceIte]
        exact ⟨_, _, rfl⟩
  | sha3 om0 om1 om2 om3 otail ocap oout =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, readCells, Option.map_eq_some_iff] at he
    obtain ⟨_, ⟨li, hi, rfl⟩, _, ⟨lo, hlo, rfl⟩, -, -, he⟩ := he
    have hi' : ((List.range stateCells).map fun c ↦ r.fp * sha3InOffset om0 om1 om2 om3 otail ocap c).mapM
        (readMemory κ env.memory) = some li := by
      rw [mapM_map_eq]; rw [mapM_map_eq] at hi; exact hi
    have hlo' : ((List.range stateCells).map fun c ↦ r.fp * sha3OutOffset oout c).mapM
        (readMemory κ env.memory) = some lo := by
      rw [mapM_map_eq]; rw [mapM_map_eq] at hlo; exact hlo
    have hall : (((List.range stateCells).map fun c ↦ r.fp * sha3InOffset om0 om1 om2 om3 otail ocap c) ++
        (List.range stateCells).map fun c ↦ r.fp * sha3OutOffset oout c).mapM (readMemory κ env.memory) =
        some (li ++ lo) := by
      rw [List.mapM_append, hi', hlo']; rfl
    obtain ⟨out, reads', ho, -⟩ := readWords_of_mapM h _ reads _ hall
    simp only [Option.pure_def, Option.some.injEq] at he
    subst he
    simp only [instrRow, ho, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, _, rfl⟩

/-- The rows of table `t` after a row is pushed to table `t'`. -/
theorem size_modify_push (rows : Array (Array (Array K))) (t t' : ℕ) (row : Array K) (ht : t' < rows.size) :
    ((rows.modify t' (·.push row)).getD t #[]).size = (rows.getD t #[]).size + if t' = t then 1 else 0 := by
  by_cases h : t' = t
  · subst h
    simp [Array.getD, ht, Array.getElem_modify]
  · by_cases ht2 : t < rows.size
    · simp [Array.getD, ht2, Array.getElem_modify, h]
    · simp [Array.getD, ht2, h]

/-- **One step** of the trace where the machine steps: the next registers, the row in the opcode's table. -/
theorem traceStep_of_step (h : MemIndexed env κ) (hc : CodeIndexed env) {s : TraceState} {r r' : State}
    (hpc : s.pc = r.pc) (hfp : s.fp = r.fp) (hst : step env.program κ env.memory r = some r') :
    ∃ s' ins, traceStep env s = some s' ∧ env.program.fetch r.pc = some ins ∧ s'.pc = r'.pc ∧ s'.fp = r'.fp ∧
      s'.rows.size = s.rows.size ∧ ∀ t, s.rows.size = nTables →
        (s'.rows.getD t #[]).size = (s.rows.getD t #[]).size + if ins.opcode.index = t then 1 else 0 := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
  obtain ⟨ins, hf, he⟩ := hst
  have hf' := hf
  unfold Program.fetch at hf
  rw [← hc r.pc] at hf
  obtain ⟨i, hi, hins⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨row, reads', hrow⟩ := instrRow_of_execute h he (env.pow (s.bytecodeReads.getD i 0)) s.memoryReads
  obtain ⟨pc, fp, mr, br, rows⟩ := s
  simp only at hpc hfp
  subst hpc hfp
  refine ⟨⟨r'.pc, r'.fp, reads', br.set! i (br.getD i 0 + 1), rows.modify ins.opcode.index (·.push row.toArray)⟩,
    ins, ?_, hf', rfl, rfl, by simp, fun t hn ↦ ?_⟩
  · simp only [traceStep, hi, hins, Option.bind_eq_bind, Option.bind_some, hrow]
    rfl
  · simp only at hn ⊢
    exact size_modify_push rows t _ _ (by rw [hn]; cases ins <;> simp [Instr.opcode, Spec.KeccakVm.Opcode.index, nTables])

theorem index_inj {a b : Spec.KeccakVm.Opcode} (h : a.index = b.index) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Spec.KeccakVm.Opcode.index] at h)

/-- **The trace's run where the machine's run succeeds**: the same registers, and table `op.index` gains one row per
instruction of opcode `op` the machine executes. -/
theorem traceRun_of_run (h : MemIndexed env κ) (hc : CodeIndexed env) :
    ∀ (n : ℕ) (s : TraceState) (r rf : State), run env.program κ env.memory n r = some rf →
      s.pc = r.pc → s.fp = r.fp → s.rows.size = nTables →
      ∃ sf, traceRun env n s = some sf ∧ sf.pc = rf.pc ∧ sf.fp = rf.fp ∧ sf.rows.size = nTables ∧
        ∀ op : Spec.KeccakVm.Opcode, (sf.rows.getD op.index #[]).size =
          (s.rows.getD op.index #[]).size + runCount env.program κ env.memory op n r
  | 0, s, r, rf, hr, hpc, hfp, hn => by
    simp only [run, Option.some.injEq] at hr
    subst hr
    exact ⟨s, rfl, hpc, hfp, hn, fun _ ↦ by simp [runCount]⟩
  | n + 1, s, r, rf, hr, hpc, hfp, hn => by
    unfold run at hr
    split_ifs at hr with hfin
    obtain ⟨r', hst, hr'⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨s', ins, hs', hfetch, hpc', hfp', hsz, hcount⟩ := traceStep_of_step h hc hpc hfp hst
    obtain ⟨sf, hrun, hpcf, hfpf, hnf, hcf⟩ := traceRun_of_run h hc n s' r' rf hr' hpc' hfp' (hsz.trans hn)
    refine ⟨sf, ?_, hpcf, hfpf, hnf, fun op ↦ ?_⟩
    · have : s.pc ≠ env.program.finalPc := hpc ▸ hfin
      simp [traceRun, this, hs', hrun]
    · rw [hcf op, hcount op.index hn]
      simp only [runCount, hfetch, hst]
      by_cases ho : ins.opcode = op
      · subst ho; simp; omega
      · have : ins.opcode.index ≠ op.index := fun e ↦ ho (index_inj e)
        simp [ho, this]

end Pi1.Complete.Core.Trace

end

/-- info: 'Pi1.Complete.Core.Trace.traceRun_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.traceRun_of_run
