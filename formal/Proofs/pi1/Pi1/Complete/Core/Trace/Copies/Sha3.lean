-- New here: the honest trace's `SHA3` rows step the sponge.
module

public import Pi1.Complete.Core.Trace.Run
public import Pi1.Complete.Core.Trace.Copies.Keccak

/-!
# The honest trace's `SHA3` rows

A `SHA3` row of `traceRun` holds the read state's 25 lanes (columns `9 … 33`) and the written state's (columns
`34 … 58`). Where the machine executes the instruction, its `Sha3Cells` check holds, so the written lanes are
`sha3Step` of the read ones (`instrRow_sha3_ok`), and every `SHA3` row of the run is such a row (`traceRun_sha3`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Copies

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1.Prover Pi1.Complete.Core.Trace
open LeanVM.Semantics (KeccakState)

/-- A `SHA3` row's read state: its columns `9 … 33`. -/
def inLanesOf (row : List K) : KeccakState := Vector.ofFn fun l ↦ (row.getD (9 + l.val) 0).lane

/-- **A `SHA3` row steps the sponge**: its columns `34 … 58` are `sha3Step` of its read state. -/
def Sha3RowOk (row : List K) : Prop :=
  ∀ l < 25, row.getD (34 + l) 0 = K.ofLane ((sha3Step (inLanesOf row)).toArray.getD l 0)

/-- The cells of a state hold the state. -/
theorem stateOfCells_cellsOfState (s : KeccakState) : stateOfCells (cellsOfState s) = s := by
  apply Vector.ext
  intro l hl
  obtain ⟨a, ha⟩ := s
  interval_cases l <;>
    simp [stateOfCells, cellsOfState, laneCell, sha3CellLanes, LeanVM.Semantics.Keccak.lane, Array.getD_eq_getD_getElem?, stateCells,
      ha]

/-- `stateLanes` has `25` lanes. -/
theorem length_stateLanes (cells : List E) : (stateLanes cells).length = 25 := by simp [stateLanes]

/-- A lane of `stateLanes`. -/
theorem getD_stateLanes (cells : List E) (l : ℕ) (hl : l < 25) :
    (stateLanes cells).getD l 0 = K.ofLane ((stateOfCells cells.toArray).toArray.getD l 0) := by
  simp [stateLanes, List.getD_eq_getElem?_getD, hl, Array.getD_eq_getD_getElem?]

/-- Reads are determined. -/
theorem readWords_map_fst {env : TraceEnv} {κ : ℕ} (h : MemIndexed env κ) {addrs : List K} {reads reads' : Array ℕ}
    {out : List (E × K)} {vals : List E} (hr : readWords env addrs reads = some (out, reads'))
    (hv : addrs.mapM (readMemory κ env.memory) = some vals) : out.map Prod.fst = vals := by
  obtain ⟨out', r', h1, h2⟩ := readWords_of_mapM h addrs reads vals hv
  rw [hr, Option.some.injEq, Prod.mk.injEq] at h1
  rw [h1.1]; exact h2

/-- A successful `mapM` in `Option` keeps the length. -/
theorem length_mapM_option {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β),
    l.mapM f = some r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [length_mapM_option f l bs hbs]

theorem row_in {ops rest : List K} (A B : List E) (hops : ops.length = 9) {l : ℕ} (hl : l < 25) :
    (ops ++ (stateLanes A ++ (stateLanes B ++ rest))).getD (9 + l) 0 = (stateLanes A).getD l 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hops, show 9 + l - 9 = l by omega,
    List.getElem?_append_left (by rw [length_stateLanes]; exact hl), ← List.getD_eq_getElem?_getD]

theorem row_out {ops rest : List K} (A B : List E) (hops : ops.length = 9) {l : ℕ} (hl : l < 25) :
    (ops ++ (stateLanes A ++ (stateLanes B ++ rest))).getD (34 + l) 0 = (stateLanes B).getD l 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hops,
    List.getElem?_append_right (by rw [length_stateLanes]; omega), length_stateLanes,
    show 34 + l - 9 - 25 = l by omega, List.getElem?_append_left (by rw [length_stateLanes]; exact hl),
    ← List.getD_eq_getElem?_getD]

/-- **A `SHA3` row of an executed instruction steps the sponge**. -/
theorem instrRow_sha3_ok {env : TraceEnv} {κ : ℕ} (h : MemIndexed env κ) {pc fp bc : K} {reads reads' : Array ℕ}
    {om0 om1 om2 om3 otail ocap oout : K} {row : List K} {next : K × K} {r' : State}
    (hrow : instrRow env pc fp bc reads (.sha3 om0 om1 om2 om3 otail ocap oout) = some (row, next, reads'))
    (he : executeWith (readMemory κ env.memory) ⟨pc, fp⟩ (.sha3 om0 om1 om2 om3 otail ocap oout) = some r') :
    Sha3RowOk row := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, readCells, Option.map_eq_some_iff] at he
  obtain ⟨_, ⟨li, hi, rfl⟩, _, ⟨lo, hlo, rfl⟩, _, hg, -⟩ := he
  have hcells : Sha3Cells li.toArray lo.toArray := by
    by_contra hn
    simp [guard, hn] at hg
  have hi' : ((List.range stateCells).map fun c ↦ fp * sha3InOffset om0 om1 om2 om3 otail ocap c).mapM
      (readMemory κ env.memory) = some li := by
    rw [mapM_map_eq]; rw [mapM_map_eq] at hi; exact hi
  have hlo' : ((List.range stateCells).map fun c ↦ fp * sha3OutOffset oout c).mapM
      (readMemory κ env.memory) = some lo := by
    rw [mapM_map_eq]; rw [mapM_map_eq] at hlo; exact hlo
  have hall : (((List.range stateCells).map fun c ↦ fp * sha3InOffset om0 om1 om2 om3 otail ocap c) ++
      (List.range stateCells).map fun c ↦ fp * sha3OutOffset oout c).mapM (readMemory κ env.memory) =
      some (li ++ lo) := by
    rw [List.mapM_append, hi', hlo']; rfl
  have hlen : li.length = 13 := by
    rw [length_mapM_option _ _ _ hi']; simp [stateCells]
  simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrow
  obtain ⟨⟨rs, r1⟩, hrs, hrow⟩ := hrow
  have hmap := readWords_map_fst h hrs hall
  have htake : (rs.take stateCells).map Prod.fst = li := by
    rw [List.map_take, hmap, List.take_append_of_le_length (by simp [hlen, stateCells]),
      List.take_of_length_le (by simp [hlen, stateCells])]
  have hdrop : (rs.drop stateCells).map Prod.fst = lo := by
    rw [List.map_drop, hmap, List.drop_append_of_le_length (by simp [hlen, stateCells]),
      List.drop_of_length_le (by simp [hlen, stateCells]), List.nil_append]
  simp only [Prod.mk.injEq] at hrow
  obtain ⟨rfl, -, -⟩ := hrow
  rw [htake, hdrop]
  obtain ⟨-, -, hout⟩ := hcells
  have hin : inLanesOf ([pc, fp, om0, om1, om2, om3, otail, ocap, oout] ++ (stateLanes li ++ (stateLanes lo ++
      (rs.map (·.2) ++ [bc])))) = stateOfCells li.toArray := by
    apply Vector.ext
    intro l hl
    simp only [inLanesOf, Vector.getElem_ofFn]
    rw [row_in li lo rfl hl, getD_stateLanes li l hl]
    simp [Array.getD_eq_getD_getElem?, hl]
  simp only [List.append_assoc]
  intro l hl
  rw [hin, row_out li lo rfl hl, getD_stateLanes lo l hl,
    show lo.toArray = cellsOfState (sha3Step (stateOfCells li.toArray)) from hout, stateOfCells_cellsOfState]

/-- Every `SHA3` row of a state steps the sponge. -/
def Sha3Inv (s : TraceState) : Prop := ∀ row ∈ (s.rows.getD opSha3 #[]).toList, Sha3RowOk row.toList

/-- **One step keeps the `SHA3` rows sound**, where the machine steps. -/
theorem traceStep_sha3 {env : TraceEnv} {κ : ℕ} (h : MemIndexed env κ) (hc : CodeIndexed env) {s s' : TraceState}
    {r r' : State} (hpc : s.pc = r.pc) (hfp : s.fp = r.fp) (hst : step env.program κ env.memory r = some r')
    (hts : traceStep env s = some s') (hinv : Sha3Inv s) : Sha3Inv s' := by
  obtain ⟨pc, fp, mrs, brs, rows⟩ := s
  simp only at hpc hfp
  simp only [traceStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hts
  obtain ⟨i, hi, ins, hins, ⟨row, next, mr⟩, hrow, he⟩ := hts
  simp only [Option.pure_def, Option.some.injEq] at he
  subst he
  -- the machine executes the same instruction
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
  obtain ⟨ins', hf, hex⟩ := hst
  have hfetch : env.program.fetch r.pc = some ins := by
    unfold Program.fetch
    rw [← hc r.pc, ← hpc, hi]
    exact hins
  rw [hfetch, Option.some.injEq] at hf
  subst hf
  intro rw' hr
  simp only at hr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify] at hr
  split_ifs at hr with hit
  · cases hget : rows[opSha3]? with
    | none => simp [hget] at hr
    | some arr =>
      simp only [hget, Option.map_some, Option.getD_some, Array.toList_push, List.mem_append,
        List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hinv _ (by rw [Array.getD_eq_getD_getElem?, hget]; exact hr)
      · cases ins with
        | sha3 om0 om1 om2 om3 otail ocap oout =>
          obtain ⟨rpc, rfp⟩ := r
          simp only at hpc hfp
          subst hpc hfp
          simpa using instrRow_sha3_ok h hrow hex
        | _ => simp [Instr.opcode, Opcode.index, opSha3] at hit
  · exact hinv _ (by rw [Array.getD_eq_getD_getElem?]; exact hr)

/-- **The run keeps the `SHA3` rows sound**, where the machine's run succeeds. -/
theorem traceRun_sha3 {env : TraceEnv} {κ : ℕ} (h : MemIndexed env κ) (hc : CodeIndexed env) :
    ∀ (n : ℕ) (s sf : TraceState) (r rf : State), run env.program κ env.memory n r = some rf →
      s.pc = r.pc → s.fp = r.fp → traceRun env n s = some sf → Sha3Inv s → Sha3Inv sf
  | 0, s, sf, r, rf, _, _, _, ht, hinv => by
    simp only [traceRun, Option.some.injEq] at ht
    exact ht ▸ hinv
  | n + 1, s, sf, r, rf, hr, hpc, hfp, ht, hinv => by
    unfold run at hr
    split_ifs at hr with hfin
    obtain ⟨r', hst, hr'⟩ := Option.bind_eq_some_iff.mp hr
    unfold traceRun at ht
    split_ifs at ht
    obtain ⟨s', h1, h2⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨s'', ins, hs'', -, hpc', hfp', -, -⟩ := traceStep_of_step h hc hpc hfp hst
    rw [hs'', Option.some.injEq] at h1
    subst h1
    exact traceRun_sha3 h hc n s'' sf r' rf hr' hpc' hfp' h2 (traceStep_sha3 h hc hpc hfp hst hs'' hinv)

end Pi1.Complete.Core.Trace.Copies

end

/-- info: 'Pi1.Complete.Core.Trace.Copies.traceRun_sha3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Copies.traceRun_sha3
