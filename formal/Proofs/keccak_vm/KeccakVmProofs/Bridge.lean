-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import KeccakVmProofs.KeccakVm.Lemmas
public import Spec.KeccakVm.Holds

/-!
# The Keccak VM's statement: the proofs' machine is the Spec's

The arithmetization's proofs (`KeccakVmProofs.Lv42`, `KeccakVmProofs.KeccakArith`) state the Keccak VM as leanerVM's
`Lv42` does: a program is a function on `Fin (2^logSize)`, a memory a function on `Fin (2^κ)`, an address read through
a choice of its index. The statement π1 proves (`Spec.KeccakVm`) transcribes the same machine with arrays and a
computable search. This module converts one into the other and proves that they agree:

* `progOf p hp`, `inputOf bytes`, `traceOf p hp w hw`, `witnessOf t`, `opcodeOf`, `instrOf`, `regsOf`;
* `gLog?_eq`: the Spec's search finds the index the proofs' choice names (`κ ≤ 32`);
* `executeWith_eq`, `run_eq`, `runCount_eq`: one instruction, `n` steps and the counts, step for step;
* `validExecution_iff`, `count_eq`, `sentinelSafe_iff`; and the two directions the end theorems use,
  `kvHolds_of_validExecution` and `validExecution_of_kvHolds`.
-/

@[expose] public section

namespace KeccakVmProofs

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open LeanVM.Semantics (KeccakState)

/-! ## Conversions -/

/-- The proofs' opcode of a Spec opcode. -/
def opcodeOf : Spec.KeccakVm.Opcode → KeccakVm.Opcode
  | .xor => .xor
  | .mulNative => .mulNative
  | .setConstant => .setConstant
  | .deref => .deref
  | .jump => .jump
  | .sha3 => .sha3

theorem opcodeOf_injective : Function.Injective opcodeOf := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- The proofs' `DEREF` mode of a Spec one. -/
def derefModeOf : Spec.KeccakVm.DerefMode → Lv42.Semantics.DerefMode
  | .cell => .cell
  | .pc => .pc
  | .fp => .fp

/-- The proofs' instruction of a Spec instruction: `SHA3`'s four message operands as a function on `Fin 4`. -/
def instrOf : Spec.KeccakVm.Instr → KeccakVm.Instr
  | .xor oA oB oC => .xor oA oB oC
  | .mulNative oA oB oC => .mulNative oA oB oC
  | .setConstant o k => .setConstant o k
  | .deref o1 o2 o3 mode => .deref o1 o2 o3 (derefModeOf mode)
  | .jump oc od of => .jump oc od of
  | .sha3 om0 om1 om2 om3 otail ocap oout => .sha3 (fun i ↦ [om0, om1, om2, om3].getD i.val 0) otail ocap oout

theorem opcode_instrOf (ins : Spec.KeccakVm.Instr) : (instrOf ins).opcode = opcodeOf ins.opcode := by
  cases ins <;> rfl

/-- The proofs' program of a valid Spec program. -/
def progOf (p : Spec.KeccakVm.Program) (hp : p.Valid) : KeccakVm.Program where
  logSize := p.logSize
  logSize_le := hp.2
  code i := instrOf (p.code[i.val]'(by rw [hp.1]; exact i.isLt))

/-- The proofs' public input of 32 bytes: the Spec's four lanes. -/
def inputOf (b : Spec.Bytes) : Lv42.Semantics.PublicInput := ⟨(Spec.KeccakVm.PublicInput.ofBytes b).lanes⟩

/-- The proofs' registers of a Spec state. -/
def regsOf (s : Spec.KeccakVm.State) : Lv42.Semantics.Regs K := ⟨s.pc, s.fp⟩

theorem regsOf_injective : Function.Injective regsOf := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [regsOf, Lv42.Semantics.Regs.mk.injEq] at h
  rw [h.1, h.2]

/-- The proofs' memory of a Spec memory of `2^κ` words. -/
def memOf (κ : ℕ) (memory : Array E) (hw : memory.size = 2 ^ κ) : Lv42.Semantics.MemImage κ :=
  fun i ↦ memory[i.val]'(by rw [hw]; exact i.isLt)

/-- The proofs' trace of a Spec witness whose memory has `2^logMemory` words. -/
def traceOf (p : Spec.KeccakVm.Program) (hp : p.Valid) (w : Spec.KeccakVm.Witness)
    (hw : w.memory.size = 2 ^ w.logMemory) : KeccakVm.Trace (progOf p hp) :=
  ⟨w.logMemory, memOf w.logMemory w.memory hw, w.steps⟩

/-- The Spec witness of a trace. -/
def witnessOf {prog : KeccakVm.Program} (t : KeccakVm.Trace prog) : Spec.KeccakVm.Witness :=
  ⟨t.κ, Array.ofFn t.image, t.steps⟩

/-! ## Addresses -/

theorem findIndex_some {a : K} :
    ∀ (n s i : ℕ), Spec.KeccakVm.findIndex a n s (g ^ s) = some i → s ≤ i ∧ i < s + n ∧ g ^ i = a
  | 0, s, i, h => by simp [Spec.KeccakVm.findIndex] at h
  | n + 1, s, i, h => by
    unfold Spec.KeccakVm.findIndex at h
    split_ifs at h with hs
    · cases h; exact ⟨le_rfl, by omega, hs⟩
    · rw [← pow_succ] at h
      obtain ⟨h1, h2, h3⟩ := findIndex_some n (s + 1) i h
      exact ⟨by omega, by omega, h3⟩

theorem findIndex_of {a : K} {i : ℕ} (hi : i < 2 ^ 64 - 1) (ha : g ^ i = a) :
    ∀ (n s : ℕ), s ≤ i → i < s + n → Spec.KeccakVm.findIndex a n s (g ^ s) = some i
  | 0, s, _, h2 => by omega
  | n + 1, s, h1, h2 => by
    unfold Spec.KeccakVm.findIndex
    split_ifs with hs
    · exact congrArg some (gpow_injOn (show s < 2 ^ 64 - 1 by omega) hi (hs.trans ha.symm))
    · rw [← pow_succ]
      have : s ≠ i := fun e ↦ hs (e ▸ ha)
      exact findIndex_of hi ha n (s + 1) (by omega) (by omega)

/-- **The Spec's search finds the index the proofs' choice names**, on at most `2^32` words. -/
theorem gLog?_eq {κ : ℕ} (hκ : κ ≤ 32) (a : K) :
    Spec.KeccakVm.gLog? κ a = (Lv42.Semantics.gLog? κ a).map Fin.val := by
  have hb : 2 ^ κ < 2 ^ 64 - 1 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hκ) (by norm_num)
  have e : Spec.KeccakVm.gLog? κ a = Spec.KeccakVm.findIndex a (2 ^ κ) 0 (g ^ 0) := by
    rw [pow_zero]; rfl
  rw [e]
  cases h : Lv42.Semantics.gLog? κ a with
  | some i =>
    have ha := (Lv42.Semantics.gLog?_spec (by omega)).mp h
    exact findIndex_of (by have := i.isLt; omega) ha.symm _ 0 (Nat.zero_le _) (by simp)
  | none =>
    cases h' : Spec.KeccakVm.findIndex a (2 ^ κ) 0 (g ^ 0) with
    | none => rfl
    | some i =>
      obtain ⟨-, h2, h3⟩ := findIndex_some _ 0 i h'
      exact absurd h3.symm (Lv42.Semantics.gLog?_eq_none_iff.mp h ⟨i, by omega⟩)

/-- Reading the Spec's memory is reading the proofs'. -/
theorem readMemory_eq {κ : ℕ} (hκ : κ ≤ 32) (memory : Array E) (hw : memory.size = 2 ^ κ) (a : K) :
    Spec.KeccakVm.readMemory κ memory a = (memOf κ memory hw).read a := by
  rw [Spec.KeccakVm.readMemory, gLog?_eq hκ, Lv42.Semantics.MemImage.read]
  cases Lv42.Semantics.gLog? κ a with
  | none => rfl
  | some i => simp [memOf, Array.getElem?_eq_getElem (show i.val < memory.size by rw [hw]; exact i.isLt)]

/-- Fetching from the Spec's program is fetching from the proofs'. -/
theorem fetch_eq (p : Spec.KeccakVm.Program) (hp : p.Valid) (pc : K) :
    (p.fetch pc).map instrOf = (progOf p hp).fetch pc := by
  rw [Spec.KeccakVm.Program.fetch, KeccakVm.Program.fetch, gLog?_eq hp.2]
  show _ = Option.map (progOf p hp).code (Lv42.Semantics.gLog? p.logSize pc)
  cases Lv42.Semantics.gLog? p.logSize pc with
  | none => rfl
  | some i =>
    have hi : i.val < p.code.size := by rw [hp.1]; exact i.isLt
    simp [progOf, Array.getElem?_eq_getElem hi]

/-! ## The thirteen cells of `SHA3` -/

theorem mapM_option {α β : Type} [Inhabited β] (f : α → Option β) :
    ∀ l : List α, l.mapM f =
      if ∀ x ∈ l, (f x).isSome then some (l.map fun x ↦ (f x).get!) else none
  | [] => by simp
  | x :: l => by
    rw [List.mapM_cons, mapM_option f l]
    cases hx : f x with
    | none =>
      have h' : ¬∀ y ∈ x :: l, (f y).isSome := fun H ↦ by simpa [hx] using H x (by simp)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
      rfl
    | some v =>
      by_cases hl : ∀ y ∈ l, (f y).isSome
      · have hl' : ∀ y ∈ x :: l, (f y).isSome := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · simp [hx]
          · exact hl y hy
        rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hl')]
        simp [hx]
      · have hl' : ¬∀ y ∈ x :: l, (f y).isSome := fun H ↦ hl fun y hy ↦ H y (List.mem_cons_of_mem _ hy)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_right_of_eq_false _ _ (eq_false hl')]
        rfl

/-- One read of the proofs' thirteen (`KeccakVm.readCells`'s step). -/
def cellStep (read : K → Option E) (fp : K) (off : Fin 13 → K) (c : Fin 13) (acc : Option (Fin 13 → E)) :
    Option (Fin 13 → E) := do
  let v ← read (fp * off c)
  let rest ← acc
  pure fun c' ↦ if c' = c then v else rest c'

theorem foldr_cells (read : K → Option E) (fp : K) (off : Fin 13 → K) :
    ∀ l : List (Fin 13), l.foldr (cellStep read fp off) (some fun _ ↦ 0) =
        if ∀ c ∈ l, (read (fp * off c)).isSome then
          some fun c' ↦ if c' ∈ l then (read (fp * off c')).get! else 0
        else none
  | [] => by simp
  | c :: l => by
    rw [List.foldr_cons, foldr_cells read fp off l]
    simp only [cellStep]
    cases hc : read (fp * off c) with
    | none =>
      have h' : ¬∀ y ∈ c :: l, (read (fp * off y)).isSome := fun H ↦ by simpa [hc] using H c (by simp)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
      rfl
    | some v =>
      by_cases hl : ∀ y ∈ l, (read (fp * off y)).isSome
      · have hl' : ∀ y ∈ c :: l, (read (fp * off y)).isSome := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · simp [hc]
          · exact hl y hy
        rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hl')]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
        funext c'
        by_cases e : c' = c
        · subst e; simp [hc]
        · simp [e]
      · have hl' : ¬∀ y ∈ c :: l, (read (fp * off y)).isSome :=
          fun H ↦ hl fun y hy ↦ H y (List.mem_cons_of_mem _ hy)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_right_of_eq_false _ _ (eq_false hl')]
        simp

/-- The proofs' thirteen reads, as one total function. -/
theorem readCells_legacy (read : K → Option E) (fp : K) (off : Fin 13 → K) :
    KeccakVm.readCells read fp off =
      if ∀ c, (read (fp * off c)).isSome then some fun c ↦ (read (fp * off c)).get! else none := by
  show (List.finRange 13).foldr (cellStep read fp off) (some fun _ ↦ 0) = _
  rw [foldr_cells]
  simp [List.mem_finRange]

/-- **The Spec's thirteen reads are the proofs'**, as an array. -/
theorem readCells_eq (read : K → Option E) (fp : K) (off : Fin 13 → K) (offN : ℕ → K)
    (h : ∀ c : Fin 13, offN c = off c) :
    Spec.KeccakVm.readCells read fp ((List.range 13).map offN) =
      (KeccakVm.readCells read fp off).map Array.ofFn := by
  rw [Spec.KeccakVm.readCells, mapM_option, readCells_legacy]
  have hall : (∀ x ∈ (List.range 13).map offN, (read (fp * x)).isSome) ↔
      ∀ c : Fin 13, (read (fp * off c)).isSome := by
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun H c ↦ h c ▸ H c c.isLt, fun H n hn ↦ h ⟨n, hn⟩ ▸ H ⟨n, hn⟩⟩
  by_cases H : ∀ c : Fin 13, (read (fp * off c)).isSome
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hall.mpr H)), ite_eq_left_of_eq_true _ _ (eq_true H)]
    simp only [Option.map_some, Option.some.injEq]
    apply Array.ext
    · simp
    · intro n h1 h2
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Array.getElem_ofFn]
      rw [h ⟨n, by simpa using h2⟩]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun H' ↦ H (hall.mp H'))), ite_eq_right_of_eq_false _ _ (eq_false H)]
    rfl

theorem sha3CellLanes_eq (c : ℕ) : Spec.KeccakVm.sha3CellLanes c = KeccakVm.sha3CellLanes c := rfl

theorem stateOfCells_eq (cells : Fin 13 → E) :
    Spec.KeccakVm.stateOfCells (Array.ofFn cells) = KeccakVm.stateOfCells cells := by
  apply Vector.ext
  intro l hl
  simp only [Spec.KeccakVm.stateOfCells, KeccakVm.stateOfCells, Vector.getElem_ofFn]
  interval_cases l <;> simp [Spec.KeccakVm.laneCell, KeccakVm.laneCell, Array.getD, E.limb]

theorem cellsOfState_eq (s : KeccakState) :
    Spec.KeccakVm.cellsOfState s = Array.ofFn (KeccakVm.cellsOfState s) := by
  apply Array.ext
  · simp [Spec.KeccakVm.cellsOfState, Spec.KeccakVm.stateCells]
  · intro c h1 h2
    simp only [Spec.KeccakVm.cellsOfState, Array.getElem_map, Array.getElem_range, Array.getElem_ofFn,
      KeccakVm.cellsOfState, sha3CellLanes_eq]
    rfl

theorem getD_ofFn (f : Fin 13 → E) (c : Fin 13) : (Array.ofFn f).getD c 0 = f c := by
  unfold Array.getD
  simp

theorem sha3Step_eq (s : KeccakState) : Spec.KeccakVm.sha3Step s = KeccakVm.sha3Step s := rfl

theorem sha3Canonical_iff (c : Fin 13) (x : E) :
    Spec.KeccakVm.Sha3Canonical c x ↔ KeccakVm.Sha3Canonical c x := by
  simp only [Spec.KeccakVm.Sha3Canonical, KeccakVm.Sha3Canonical, Lv42.Parameters.IsCanonical128,
    sha3CellLanes_eq]
  rfl

/-- **`SHA3`'s check is the same**, on the cells read. -/
theorem sha3Cells_iff (input output : Fin 13 → E) :
    Spec.KeccakVm.Sha3Cells (Array.ofFn input) (Array.ofFn output) ↔ KeccakVm.Sha3Cells input output := by
  simp only [Spec.KeccakVm.Sha3Cells, KeccakVm.Sha3Cells, stateOfCells_eq, cellsOfState_eq, sha3Step_eq,
    Array.size_ofFn,
    Spec.KeccakVm.stateCells, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · have := h1 c c.isLt
      rw [getD_ofFn] at this
      exact (sha3Canonical_iff c _).mp this
    · have := congrArg (fun a : Array E ↦ a[c.val]?) h2
      simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · rw [show c = ((⟨c, hc⟩ : Fin 13) : ℕ) from rfl, getD_ofFn]
      exact (sha3Canonical_iff ⟨c, hc⟩ _).mpr (h1 ⟨c, hc⟩)
    · exact congrArg Array.ofFn (funext h2)

/-! ## One instruction, `n` steps -/

theorem derefSource_eq (m : Spec.KeccakVm.DerefMode) (s : Spec.KeccakVm.State) (v : E) :
    Spec.KeccakVm.derefSource m s v = Lv42.Semantics.derefSource (derefModeOf m) (regsOf s) v := by
  cases m <;> rfl

theorem limb_zero (x : E) : x.limb 0 = x.c0 := rfl

theorem regsOf_fp (s : Spec.KeccakVm.State) : (regsOf s).fp = s.fp := rfl

theorem regsOf_next (s : Spec.KeccakVm.State) :
    regsOf s.next = (⟨s.pc, s.fp⟩ : Lv42.Semantics.Regs K).next := rfl

theorem regsOf_mk (a b : K) : regsOf ⟨a, b⟩ = ⟨a, b⟩ := rfl

/-- **One instruction executes the same.** -/
theorem executeWith_eq (read : K → Option E) (s : Spec.KeccakVm.State) (ins : Spec.KeccakVm.Instr) :
    (Spec.KeccakVm.executeWith read s ins).map regsOf = KeccakVm.executeWith read (regsOf s) (instrOf ins) := by
  cases ins with
  | sha3 om0 om1 om2 om3 otail ocap oout =>
    have hin := readCells_eq read s.fp
      (KeccakVm.sha3InOffset (fun i : Fin 4 ↦ [om0, om1, om2, om3].getD i.val 0) otail ocap)
      (Spec.KeccakVm.sha3InOffset om0 om1 om2 om3 otail ocap) (fun c ↦ by
        simp only [Spec.KeccakVm.sha3InOffset, KeccakVm.sha3InOffset, Spec.KeccakVm.gk]
        split_ifs <;> rfl)
    have hout := readCells_eq read s.fp (KeccakVm.sha3OutOffset oout) (Spec.KeccakVm.sha3OutOffset oout)
      (fun _ ↦ rfl)
    simp only [Spec.KeccakVm.executeWith, KeccakVm.executeWith, instrOf, Spec.KeccakVm.stateCells, regsOf_fp]
    rw [hin, hout]
    cases KeccakVm.readCells read s.fp
        (KeccakVm.sha3InOffset (fun i : Fin 4 ↦ [om0, om1, om2, om3].getD i.val 0) otail ocap) with
    | none => rfl
    | some fi =>
      cases KeccakVm.readCells read s.fp (KeccakVm.sha3OutOffset oout) with
      | none => rfl
      | some fo =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
        by_cases h : KeccakVm.Sha3Cells fi fo
        · simp [guard, h, (sha3Cells_iff fi fo).mpr h, regsOf, Spec.KeccakVm.State.next,
            Lv42.Semantics.Regs.next]
        · simp [guard, h, mt (sha3Cells_iff fi fo).mp h]
  | xor oA oB oC =>
    simp only [Spec.KeccakVm.executeWith, KeccakVm.executeWith, Lv42.Semantics.executeWith, instrOf, regsOf]
    cases read (s.fp * oA) <;> cases read (s.fp * oB) <;> cases read (s.fp * oC) <;>
      simp [guard, regsOf_next, Function.comp_def]
  | mulNative oA oB oC =>
    simp only [Spec.KeccakVm.executeWith, KeccakVm.executeWith, Lv42.Semantics.executeWith, instrOf, regsOf]
    cases read (s.fp * oA) <;> cases read (s.fp * oB) <;> cases read (s.fp * oC) <;>
      simp [guard, regsOf_next, Function.comp_def]
  | setConstant o k =>
    simp only [Spec.KeccakVm.executeWith, KeccakVm.executeWith, Lv42.Semantics.executeWith, instrOf, regsOf]
    cases read (s.fp * o) <;> simp [guard, regsOf_next, Function.comp_def]
  | deref o1 o2 o3 mode =>
    simp only [Spec.KeccakVm.executeWith, KeccakVm.executeWith, Lv42.Semantics.executeWith, instrOf,
      limb_zero, derefSource_eq, regsOf]
    cases read (s.fp * o1) with
    | none => rfl
    | some p =>
      by_cases hp : IsInK p
      · cases read (s.fp * o3) with
        | none => simp [guard]
        | some v3 =>
          simp [guard, hp, regsOf_next, Function.comp_def]
          rfl
      · simp [guard, hp]
  | jump oc od of =>
    simp only [Spec.KeccakVm.executeWith, KeccakVm.executeWith, Lv42.Semantics.executeWith, instrOf, limb_zero,
      regsOf]
    cases read (s.fp * oc) <;> cases read (s.fp * od) <;> cases read (s.fp * of) <;>
      simp [guard, apply_ite regsOf, regsOf_next, regsOf_mk]

/-- **One step is the same.** -/
theorem step_eq (p : Spec.KeccakVm.Program) (hp : p.Valid) {κ : ℕ} (hκ : κ ≤ 32) (memory : Array E)
    (hw : memory.size = 2 ^ κ) (s : Spec.KeccakVm.State) :
    (Spec.KeccakVm.step p κ memory s).map regsOf = KeccakVm.step (progOf p hp) (memOf κ memory hw) (regsOf s) := by
  rw [Spec.KeccakVm.step, KeccakVm.step, show (regsOf s).pc = s.pc from rfl, ← fetch_eq p hp]
  cases p.fetch s.pc with
  | none => rfl
  | some ins =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, KeccakVm.execute]
    rw [← executeWith_eq]
    congr 2
    funext a
    exact readMemory_eq hκ memory hw a

theorem finalPc_eq (p : Spec.KeccakVm.Program) (hp : p.Valid) : p.finalPc = (progOf p hp).finalPc := rfl

/-- **`n` steps are the same.** -/
theorem run_eq (p : Spec.KeccakVm.Program) (hp : p.Valid) {κ : ℕ} (hκ : κ ≤ 32) (memory : Array E)
    (hw : memory.size = 2 ^ κ) :
    ∀ (n : ℕ) (s : Spec.KeccakVm.State), (Spec.KeccakVm.run p κ memory n s).map regsOf =
      KeccakVm.run (progOf p hp) (memOf κ memory hw) n (regsOf s)
  | 0, s => rfl
  | n + 1, s => by
    rw [Spec.KeccakVm.run, KeccakVm.run]
    by_cases h : s.pc = p.finalPc
    · have h' : (regsOf s).pc = (progOf p hp).finalPc := h
      simp only [h, h', ↓reduceIte]; rfl
    · have h' : ¬(regsOf s).pc = (progOf p hp).finalPc := h
      simp only [h, h', ↓reduceIte]
      rw [← step_eq p hp hκ memory hw]
      cases Spec.KeccakVm.step p κ memory s with
      | none => rfl
      | some s' =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
        exact run_eq p hp hκ memory hw n s'

/-- **The counts are the same.** -/
theorem runCount_eq (p : Spec.KeccakVm.Program) (hp : p.Valid) {κ : ℕ} (hκ : κ ≤ 32) (memory : Array E)
    (hw : memory.size = 2 ^ κ) (op : Spec.KeccakVm.Opcode) :
    ∀ (n : ℕ) (s : Spec.KeccakVm.State), Spec.KeccakVm.runCount p κ memory op n s =
      KeccakVm.runCount (progOf p hp) (memOf κ memory hw) (opcodeOf op) n (regsOf s)
  | 0, s => rfl
  | n + 1, s => by
    rw [Spec.KeccakVm.runCount, KeccakVm.runCount, show (regsOf s).pc = s.pc from rfl, ← fetch_eq p hp,
      ← step_eq p hp hκ memory hw]
    cases p.fetch s.pc with
    | none => rfl
    | some ins =>
      cases Spec.KeccakVm.step p κ memory s with
      | none => rfl
      | some s' =>
        simp only [Option.map_some]
        rw [runCount_eq p hp hκ memory hw op n s']
        simp only [opcode_instrOf, opcodeOf_injective.eq_iff]

/-! ## Valid executions -/

theorem memOf_witnessOf {prog : KeccakVm.Program} (t : KeccakVm.Trace prog) (h) :
    memOf (witnessOf t).logMemory (witnessOf t).memory h = t.image := by
  funext i; simp [memOf, witnessOf]; rfl

theorem traceOf_witnessOf (p : Spec.KeccakVm.Program) (hp : p.Valid) (t : KeccakVm.Trace (progOf p hp)) (h) :
    traceOf p hp (witnessOf t) h = t := by
  obtain ⟨κ, image, steps⟩ := t
  simp only [traceOf, memOf_witnessOf]
  rfl

theorem witnessOf_traceOf (p : Spec.KeccakVm.Program) (hp : p.Valid) (w : Spec.KeccakVm.Witness)
    (hw : w.memory.size = 2 ^ w.logMemory) : witnessOf (traceOf p hp w hw) = w := by
  obtain ⟨κ, memory, steps⟩ := w
  simp only [witnessOf, traceOf, Spec.KeccakVm.Witness.mk.injEq, true_and, and_true]
  apply Array.ext
  · simp [hw]
  · intro i _ _; simp [memOf]

theorem hasPublicBoundary_iff (p : Spec.KeccakVm.Program) (hp : p.Valid) (b : Spec.Bytes)
    (w : Spec.KeccakVm.Witness) (hw : w.memory.size = 2 ^ w.logMemory) :
    Spec.KeccakVm.HasPublicBoundary (Spec.KeccakVm.PublicInput.ofBytes b) w ↔
      KeccakVm.HasPublicBoundary (inputOf b) (traceOf p hp w hw) := by
  simp only [Spec.KeccakVm.HasPublicBoundary, KeccakVm.HasPublicBoundary, traceOf, hw, true_and]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hκ : w.logMemory < 64 := by unfold Spec.KeccakVm.maxLogMemory at h2; omega
    have hpos : 2 ≤ 2 ^ w.logMemory :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ w.logMemory by
        unfold Spec.KeccakVm.minLogMemory at h1; omega))
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [show addressOfIndex 0 = addressOfIndex ((⟨0, by omega⟩ : Fin (2 ^ w.logMemory)) : ℕ) from rfl,
        Lv42.Semantics.MemImage.read_gpow hκ]
      rw [Array.getElem?_eq_getElem (by omega)] at h3
      exact h3
    · rw [show addressOfIndex 1 = addressOfIndex ((⟨1, by omega⟩ : Fin (2 ^ w.logMemory)) : ℕ) from rfl,
        Lv42.Semantics.MemImage.read_gpow hκ]
      rw [Array.getElem?_eq_getElem (by omega)] at h4
      exact h4
  · rintro ⟨h1, h2, h3, h4⟩
    have hκ : w.logMemory < 64 := by unfold Lv42.Parameters.maxLogMem at h2; omega
    have hpos : 2 ≤ 2 ^ w.logMemory :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ w.logMemory by
        unfold Lv42.Parameters.minLogMem at h1; omega))
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [show addressOfIndex 0 = addressOfIndex ((⟨0, by omega⟩ : Fin (2 ^ w.logMemory)) : ℕ) from rfl,
        Lv42.Semantics.MemImage.read_gpow hκ] at h3
      rw [Array.getElem?_eq_getElem (by omega)]; exact h3
    · rw [show addressOfIndex 1 = addressOfIndex ((⟨1, by omega⟩ : Fin (2 ^ w.logMemory)) : ℕ) from rfl,
        Lv42.Semantics.MemImage.read_gpow hκ] at h4
      rw [Array.getElem?_eq_getElem (by omega)]; exact h4

/-- **A valid execution of the Spec is one of the proofs'**, and conversely. -/
theorem validExecution_iff (p : Spec.KeccakVm.Program) (hp : p.Valid) (b : Spec.Bytes)
    (w : Spec.KeccakVm.Witness) (hw : w.memory.size = 2 ^ w.logMemory) :
    Spec.KeccakVm.ValidExecution p b w ↔ KeccakVm.ValidExecution (progOf p hp) (inputOf b) (traceOf p hp w hw) := by
  rw [Spec.KeccakVm.ValidExecution, KeccakVm.ValidExecution, hasPublicBoundary_iff p hp b w hw]
  refine and_congr_right fun hb ↦ ?_
  have hκ : w.logMemory ≤ 32 := hb.2.1
  show _ ↔ KeccakVm.run (progOf p hp) (memOf w.logMemory w.memory hw) w.steps
      (regsOf Spec.KeccakVm.State.initial) = some (regsOf (Spec.KeccakVm.State.final p))
  rw [← run_eq p hp hκ w.memory hw]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    cases e : Spec.KeccakVm.run p w.logMemory w.memory w.steps Spec.KeccakVm.State.initial with
    | none => rw [e] at h; cases h
    | some s => rw [e] at h; exact congrArg some (regsOf_injective (Option.some_inj.mp h))

/-- **The instruction counts are the same.** -/
theorem count_eq (p : Spec.KeccakVm.Program) (hp : p.Valid) (w : Spec.KeccakVm.Witness)
    (hw : w.memory.size = 2 ^ w.logMemory) (hκ : w.logMemory ≤ 32) (op : Spec.KeccakVm.Opcode) :
    w.count p op = (traceOf p hp w hw).count (opcodeOf op) :=
  runCount_eq p hp hκ w.memory hw op w.steps _

/-- **The program condition is the same.** -/
theorem sentinelSafe_iff (p : Spec.KeccakVm.Program) (hp : p.Valid) :
    Spec.KeccakVm.SentinelSafe p ↔ KeccakVm.SentinelSafe (progOf p hp) := by
  have hl : 2 ^ p.logSize - 1 < p.code.size := by rw [hp.1]; exact Nat.sub_lt (Nat.two_pow_pos _) one_pos
  simp only [Spec.KeccakVm.SentinelSafe, KeccakVm.SentinelSafe, progOf, Array.getElem?_eq_getElem hl,
    Option.some.injEq, forall_eq', opcode_instrOf]
  exact ⟨fun h e ↦ h (opcodeOf_injective e), fun h e ↦ h (congrArg opcodeOf e)⟩

/-- **The statement from a valid execution of the proofs' machine.** -/
theorem kvHolds_of_validExecution (p : Spec.KeccakVm.Program) (hp : p.Valid) (b : Spec.Bytes)
    {t : KeccakVm.Trace (progOf p hp)} (h : KeccakVm.ValidExecution (progOf p hp) (inputOf b) t) :
    Spec.KeccakVm.KvHolds p b (witnessOf t) := by
  have hw : (witnessOf t).memory.size = 2 ^ (witnessOf t).logMemory := by simp [witnessOf]
  refine ⟨hp, (validExecution_iff p hp b _ hw).mpr ?_⟩
  rwa [traceOf_witnessOf]

/-- **A valid execution of the proofs' machine from the statement**, the same execution, with the same counts. -/
theorem validExecution_of_kvHolds {p : Spec.KeccakVm.Program} {b : Spec.Bytes} {w : Spec.KeccakVm.Witness}
    (h : Spec.KeccakVm.KvHolds p b w) :
    ∃ t : KeccakVm.Trace (progOf p h.1), KeccakVm.ValidExecution (progOf p h.1) (inputOf b) t ∧
      witnessOf t = w ∧ ∀ op, t.count (opcodeOf op) = w.count p op := by
  obtain ⟨hp, hv⟩ := h
  have hw : w.memory.size = 2 ^ w.logMemory := hv.1.2.2.1
  refine ⟨traceOf p hp w hw, (validExecution_iff p hp b w hw).mp hv, witnessOf_traceOf p hp w hw,
    fun op ↦ (count_eq p hp w hw hv.1.2.1 op).symm⟩

end KeccakVmProofs

end

/-- info: 'KeccakVmProofs.validExecution_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.validExecution_iff

/-- info: 'KeccakVmProofs.count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.count_eq

/-- info: 'KeccakVmProofs.sentinelSafe_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.sentinelSafe_iff

/-- info: 'KeccakVmProofs.kvHolds_of_validExecution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.kvHolds_of_validExecution

/-- info: 'KeccakVmProofs.validExecution_of_kvHolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.validExecution_of_kvHolds
