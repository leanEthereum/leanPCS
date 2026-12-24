-- New here: the honest trace's rows, one by one.
module

public import Pi1.Complete.Core.Trace.Run
public import KeccakVmProofs.Tables
public import Pi1.Complete.Core.Trace.Copies.Sha3

/-!
# The honest trace's rows

Every row `instrRow` makes is of its table's width, its counters (`g^k`) are nonzero, and on `JUMP`'s rows
`b + v_cond · w = 0`, `v_cond · (b + 1) = 0` (`instrRow_ok`; `RowOk`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1.Prover

/-- **The powers' table holds nonzero powers**. -/
def PowOk (env : TraceEnv) : Prop := ∀ k, env.pow k ≠ 0

/-- With `gPowers` as powers, `env.pow k = g^k`. -/
theorem pow_eq_of {env : TraceEnv} {N : ℕ} (h : env.powers = gPowers N) (k : ℕ) : env.pow k = g ^ k := by
  unfold TraceEnv.pow Array.getD
  rw [h, gPowers_eq]
  split <;> simp [gk]

/-- With `gPowers` as powers, `PowOk` holds. -/
theorem powOk_of {env : TraceEnv} {N : ℕ} (h : env.powers = gPowers N) : PowOk env := fun k ↦ by
  rw [pow_eq_of h k]; exact pow_ne_zero k g_ne_zero

/-- **Reads**: one count a read, each nonzero; the read counts keep their size. -/
theorem readWords_facts {env : TraceEnv} (hp : PowOk env) :
    ∀ (addrs : List K) (reads : Array ℕ) (out : List (E × K)) (reads' : Array ℕ),
      readWords env addrs reads = some (out, reads') →
        out.length = addrs.length ∧ (∀ x ∈ out, x.2 ≠ 0) ∧ reads'.size = reads.size
  | [], reads, out, reads', h => by
    simp only [readWords, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | a :: rest, reads, out, reads', h => by
    simp only [readWords, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, -, v, -, ⟨o', r'⟩, ho, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, h2, h3⟩ := readWords_facts hp rest _ o' r' ho
    refine ⟨by simp [h1], ?_, by rw [h3]; simp⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp _
    · exact h2 x hx

/-- A row's count columns hold nonzero words. -/
theorem counters_of (P M S : List K) (bc : K) (hM : ∀ x ∈ M, x ≠ 0) (hbc : bc ≠ 0) (c : ℕ)
    (h1 : P.length ≤ c) (h2 : c ≤ P.length + M.length) : (P ++ M ++ bc :: S).getD c 0 ≠ 0 := by
  rw [List.append_assoc, List.getD_append_right _ _ _ _ h1]
  by_cases h3 : c - P.length < M.length
  · rw [List.getD_append _ _ _ _ h3, List.getD_eq_getElem _ _ h3]
    exact hM _ (List.getElem_mem _)
  · rw [List.getD_append_right _ _ _ _ (by omega), show c - P.length - M.length = 0 by omega]
    exact hbc

/-- **A row of table `t`**: of its width, its counters nonzero, and on `JUMP` its two constraints. -/
def RowOk (t : ℕ) (row : List K) : Prop :=
  row.length = (tables.getD t default).width ∧
    (∀ c ∈ (tables.getD t default).countColumns, row.getD c 0 ≠ 0) ∧
    (t = opJump → row.getD 13 0 + row.getD 5 0 * row.getD 12 0 = 0 ∧ row.getD 5 0 * (row.getD 13 0 + 1) = 0)

set_option maxRecDepth 100000 in
theorem widths : (tables.getD 0 default).width = 15 ∧ (tables.getD 1 default).width = 15 ∧
    (tables.getD 2 default).width = 8 ∧ (tables.getD 3 default).width = 15 ∧
    (tables.getD 4 default).width = 14 ∧ (tables.getD 5 default).width = 86 := by
  decide +kernel

theorem widths' : (tables[0]?.getD default).width = 15 ∧ (tables[1]?.getD default).width = 15 ∧
    (tables[2]?.getD default).width = 8 ∧ (tables[3]?.getD default).width = 15 ∧
    (tables[4]?.getD default).width = 14 ∧ (tables[5]?.getD default).width = 86 := by
  simpa only [List.getD_eq_getElem?_getD] using widths

/-- Table `j`'s count columns are `counts j`. -/
theorem countCols (j : Fin 6) : (tables.getD j default).countColumns = KeccakVmProofs.Tables.counts j :=
  (KeccakVmProofs.Tables.countColumns_eq j).trans (KeccakVmProofs.Tables.inst_counts j)

/-- `1 + 1 = 0` in `K`. -/
theorem two_eq_zero : (1 : K) + 1 = 0 := by decide

/-- `readWords_facts` with the read words' multiplicities as a list, each nonzero. -/
theorem readWords_mults {env : TraceEnv} (hp : PowOk env) {addrs : List K} {reads : Array ℕ} {out : List (E × K)}
    {reads' : Array ℕ} (h : readWords env addrs reads = some (out, reads')) :
    out.length = addrs.length ∧ (∀ x ∈ out.map (·.2), x ≠ 0) ∧ reads'.size = reads.size := by
  obtain ⟨hl, hnz, hsz⟩ := readWords_facts hp _ _ _ _ h
  refine ⟨hl, fun x hx ↦ ?_, hsz⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hnz y hy

/-- **`JUMP`'s row is a row of its table**: its counters nonzero, its two constraints (`b = v_cond · w` and
`v_cond · (b + 1) = 0`, `w` the condition's inverse). -/
theorem jump_rowOk {env : TraceEnv} (hp : PowOk env) {pc fp bc : K} (hbc : bc ≠ 0) {reads : Array ℕ}
    {oc od of : K} {row : List K} {next : K × K} {reads' : Array ℕ}
    (h : instrRow env pc fp bc reads (.jump oc od of) = some (row, next, reads')) :
    RowOk (Instr.jump oc od of).opcode.index row ∧ reads'.size = reads.size := by
  obtain ⟨-, -, -, -, w4, -⟩ := widths'
  simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rs, r1⟩, hrs, he⟩ := h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  obtain ⟨hl, hM, hsz⟩ := readWords_mults hp hrs
  simp only [List.length_cons, List.length_nil] at hl
  match rs, hl, hM with
  | [x, y, z], _, hM =>
    refine ⟨⟨by simp [w4, Instr.opcode, Opcode.index], fun c hc ↦ ?_, fun _ ↦ ?_⟩, hsz⟩
    · rw [show (Instr.jump oc od of).opcode.index = ((4 : Fin 6) : ℕ) from rfl, countCols] at hc
      simp only [KeccakVmProofs.Tables.counts, List.mem_cons, List.not_mem_nil, or_false] at hc
      apply counters_of [pc, fp, oc, od, of, x.1.c0, y.1.c0, z.1.c0] _ [_, _] _ hM hbc <;> simp <;> omega
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero]
      by_cases h0 : x.1.c0 = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [mul_inv_cancel₀ h0, two_eq_zero, mul_zero]
        exact ⟨two_eq_zero, rfl⟩

/-- **`instrRow`'s rows are rows of their tables**. -/
theorem instrRow_ok {env : TraceEnv} (hp : PowOk env) {pc fp bc : K} (hbc : bc ≠ 0) {reads : Array ℕ}
    {ins : Instr} {row : List K} {next : K × K} {reads' : Array ℕ}
    (h : instrRow env pc fp bc reads ins = some (row, next, reads')) :
    RowOk ins.opcode.index row ∧ reads'.size = reads.size := by
  obtain ⟨w0, w1, w2, w3, -, w5⟩ := widths'
  cases ins with
  | xor oA oB oC | mulNative oA oB oC =>
    simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨rs, r1⟩, hrs, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -, rfl⟩ := he
    obtain ⟨hl, hM, hsz⟩ := readWords_mults hp hrs
    simp only [List.length_cons, List.length_nil] at hl
    refine ⟨⟨by simp [limbs, hl, w0, w1, Instr.opcode, Opcode.index], fun c hc ↦ ?_,
      fun h ↦ absurd h (by simp [Instr.opcode, Opcode.index, opJump])⟩, hsz⟩
    first
      | rw [show (Instr.xor oA oB oC).opcode.index = ((0 : Fin 6) : ℕ) from rfl, countCols] at hc
      | rw [show (Instr.mulNative oA oB oC).opcode.index = ((1 : Fin 6) : ℕ) from rfl, countCols] at hc
    simp only [KeccakVmProofs.Tables.counts, List.mem_cons, List.not_mem_nil, or_false] at hc
    apply counters_of _ _ [] _ hM hbc <;> simp [limbs, hl] <;> omega
  | setConstant o k =>
    simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨rs, r1⟩, hrs, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -, rfl⟩ := he
    obtain ⟨hl, hM, hsz⟩ := readWords_mults hp hrs
    simp only [List.length_cons, List.length_nil] at hl
    refine ⟨⟨by simp [limbs, hl, w2, Instr.opcode, Opcode.index], fun c hc ↦ ?_,
      fun h ↦ absurd h (by simp [Instr.opcode, Opcode.index, opJump])⟩, hsz⟩
    rw [show (Instr.setConstant o k).opcode.index = ((2 : Fin 6) : ℕ) from rfl, countCols] at hc
    simp only [KeccakVmProofs.Tables.counts, List.mem_cons, List.not_mem_nil, or_false] at hc
    apply counters_of _ _ [] _ hM hbc <;> simp [limbs, hl] <;> omega
  | deref o1 o2 o3 mode =>
    simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨rp, r1⟩, hrp, ⟨rs, r2⟩, hrs, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -, rfl⟩ := he
    obtain ⟨hl1, hM1, hsz1⟩ := readWords_mults hp hrp
    obtain ⟨hl2, hM2, hsz2⟩ := readWords_mults hp hrs
    simp only [List.length_cons, List.length_nil] at hl1 hl2
    have hM : ∀ x ∈ (rp ++ rs).map (·.2), x ≠ 0 := by
      rw [List.map_append]
      exact fun x hx ↦ (List.mem_append.mp hx).elim (hM1 x) (hM2 x)
    refine ⟨⟨by simp [limbs, hl1, hl2, w3, Instr.opcode, Opcode.index], fun c hc ↦ ?_,
      fun h ↦ absurd h (by simp [Instr.opcode, Opcode.index, opJump])⟩, by rw [hsz2, hsz1]⟩
    rw [show (Instr.deref o1 o2 o3 mode).opcode.index = ((3 : Fin 6) : ℕ) from rfl, countCols] at hc
    simp only [KeccakVmProofs.Tables.counts, List.mem_cons, List.not_mem_nil, or_false] at hc
    apply counters_of _ _ [] _ hM hbc <;> simp [limbs, hl1, hl2] <;> omega
  | jump oc od of => exact jump_rowOk hp hbc h
  | sha3 om0 om1 om2 om3 otail ocap oout =>
    simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨rs, r1⟩, hrs, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -, rfl⟩ := he
    obtain ⟨hl, hM, hsz⟩ := readWords_mults hp hrs
    simp only [List.length_append, List.length_map, List.length_range, stateCells] at hl
    refine ⟨⟨by simp [Pi1.Complete.Core.Trace.Copies.length_stateLanes, hl, w5, Instr.opcode, Opcode.index], fun c hc ↦ ?_,
      fun h ↦ absurd h (by simp [Instr.opcode, Opcode.index, opJump])⟩, hsz⟩
    rw [show (Instr.sha3 om0 om1 om2 om3 otail ocap oout).opcode.index = ((5 : Fin 6) : ℕ) from rfl,
      countCols] at hc
    simp only [KeccakVmProofs.Tables.counts, List.mem_range'] at hc
    apply counters_of _ _ [] _ hM hbc <;> simp [Pi1.Complete.Core.Trace.Copies.length_stateLanes, hl] <;> omega

end Pi1.Complete.Core.Trace

end

/-- info: 'Pi1.Complete.Core.Trace.instrRow_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.instrRow_ok
