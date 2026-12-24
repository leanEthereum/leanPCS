-- New here: an executed instruction's row on the bus.
module

public import Pi1.Complete.Core.Trace.Bus.Sha3

/-!
# An executed instruction's row

Where the machine executes an instruction (`executeWith`), the row `instrRow` makes for it goes to the machine's
next state, and puts on the bus what `RowBus` says (`instrRow_bus`), by the six tables' lemmas.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core Pi1.Complete.Core.Trace

/-- **Reads of two lists** are the reads of the first, then of the second. -/
theorem readWords_append (env : TraceEnv) :
    ∀ (l1 l2 : List K) (reads : Array ℕ), readWords env (l1 ++ l2) reads =
      (readWords env l1 reads).bind fun (o1, r1) ↦ (readWords env l2 r1).map fun (o2, r2) ↦ (o1 ++ o2, r2)
  | [], l2, reads => by
    simp only [List.nil_append, readWords, Option.bind_some, List.nil_append]
    cases readWords env l2 reads <;> rfl
  | a :: l1, l2, reads => by
    simp only [List.cons_append, readWords, Option.bind_eq_bind]
    cases env.memoryIndex[a.lane]? with
    | none => rfl
    | some i =>
      simp only [Option.bind_some]
      cases env.memory[i]? with
      | none => rfl
      | some v =>
        simp only [Option.bind_some, readWords_append env l1 l2]
        cases readWords env l1 (reads.set! i (reads.getD i 0 + 1)) with
        | none => rfl
        | some p =>
          obtain ⟨o1, r1⟩ := p
          simp only [Option.bind_some, Option.pure_def]
          cases readWords env l2 r1 <;> rfl

/-- A read list of three addresses read where the machine reads. -/
theorem three_reads {env : TraceEnv} {κ : ℕ} (hidx : MemIndexed env κ) {a b c : K} {x y z : E}
    (hv : [a, b, c].mapM (readMemory κ env.memory) = some [x, y, z]) {out : List (E × K)} {reads reads' : Array ℕ}
    (h : readWords env [a, b, c] reads = some (out, reads')) :
    ∃ ca cb cc, out = [(x, ca), (y, cb), (z, cc)] := by
  have hm := readWords_det hidx hv h
  match out, hm with
  | [(x', ca), (y', cb), (z', cc)], hm =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨ca, cb, cc, rfl⟩

/-- A list read in `Option` has the length of the list. -/
theorem length_of_mapM {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [length_of_mapM f l bs hbs]

/-- The cells of a state are canonical. -/
theorem cellsOfState_canonical (st : LeanVM.Semantics.KeccakState) {c : ℕ} (hc : c < 13) :
    Sha3Canonical c ((cellsOfState st).getD c 0) := by
  have : (cellsOfState st).getD c 0 = ⟨K.ofLane (LeanVM.Semantics.Keccak.lane st (sha3CellLanes c).1),
      (match (sha3CellLanes c).2 with | some h => K.ofLane (LeanVM.Semantics.Keccak.lane st h) | none => 0), 0⟩ := by
    simp only [cellsOfState, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, stateCells,
      hc, ↓reduceIte, Option.map_some, Option.getD_some]
    rcases (sha3CellLanes c).2 with _ | h <;> rfl
  rw [this]
  refine ⟨rfl, fun h ↦ ?_⟩
  simp only [h]

/-- A guard that holds. -/
theorem of_guard {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_contra hn
  simp [guard, hn] at h

/-- **An executed instruction's row**: the machine's next state, its reads, what it puts on the bus. -/
theorem instrRow_bus {env : TraceEnv} {κ : ℕ} (hidx : MemIndexed env κ) {i : ℕ} {ins : Instr}
    (hcode : env.program.code[i]? = some ins) {r r' : State} (hpc : g ^ i = r.pc)
    (he : executeWith (readMemory κ env.memory) r ins = some r') {bc : K} {reads : Array ℕ} {row : List K}
    {next : K × K} {reads' : Array ℕ} (hrow : instrRow env r.pc r.fp bc reads ins = some (row, next, reads')) :
    next = (r'.pc, r'.fp) ∧ ∃ addrs out, readWords env addrs reads = some (out, reads') ∧
      RowBus env.program i r.pc r.fp bc next ins.opcode.index row addrs out := by
  cases ins with
  | xor oA oB oC =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨vA, hA, vB, hB, vC, hC, u, hg, he⟩ := he
    have hc := of_guard hg
    simp only [Option.pure_def, Option.some.injEq] at he
    subst he
    simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrow
    obtain ⟨⟨rs, reads1⟩, hrd, hrow⟩ := hrow
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrow
    obtain ⟨rfl, rfl, rfl⟩ := hrow
    obtain ⟨ca, cb, cc, rfl⟩ := three_reads hidx (mapM_triple hA hB hC) hrd
    exact ⟨rfl, _, _, hrd, arith_bus env.program false rfl hcode hpc (vA, ca) (vB, cb) (vC, cc) hc⟩
  | mulNative oA oB oC =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨vA, hA, vB, hB, vC, hC, u, hg, he⟩ := he
    have hc := of_guard hg
    simp only [Option.pure_def, Option.some.injEq] at he
    subst he
    simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrow
    obtain ⟨⟨rs, reads1⟩, hrd, hrow⟩ := hrow
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrow
    obtain ⟨rfl, rfl, rfl⟩ := hrow
    obtain ⟨ca, cb, cc, rfl⟩ := three_reads hidx (mapM_triple hA hB hC) hrd
    exact ⟨rfl, _, _, hrd, arith_bus env.program true rfl hcode hpc (vA, ca) (vB, cb) (vC, cc) hc⟩
  | setConstant o k =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨v, hv, u, hg, he⟩ := he
    have hk := of_guard hg
    simp only [Option.pure_def, Option.some.injEq] at he
    subst he
    simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrow
    obtain ⟨⟨rs, reads1⟩, hrd, hrow⟩ := hrow
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrow
    obtain ⟨rfl, rfl, rfl⟩ := hrow
    have hm := readWords_det hidx (show [r.fp * o].mapM (readMemory κ env.memory) = some [v] by simp [hv]) hrd
    match rs, hm with
    | [(v', c)], hm =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
      subst hm
      exact ⟨rfl, _, _, hrd, set_bus env.program hcode hpc (v', c) hk⟩
  | deref o1 o2 o3 mode =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨p, hp, u1, hg1, v3, h3, v2, h2, u2, hg2, he⟩ := he
    have hpk := of_guard hg1
    have ht := of_guard hg2
    simp only [Option.pure_def, Option.some.injEq] at he
    subst he
    simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrow
    obtain ⟨⟨rp, reads1⟩, hrp, ⟨rs, reads2⟩, hrs, hrow⟩ := hrow
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrow
    obtain ⟨rfl, rfl, rfl⟩ := hrow
    have hm1 := readWords_det hidx (show [r.fp * o1].mapM (readMemory κ env.memory) = some [p] by simp [hp]) hrp
    match rp, hm1 with
    | [(p', cp)], hm1 =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm1
      subst hm1
      have hm2 := readWords_det hidx (mapM_pair h2 h3) hrs
      match rs, hm2 with
      | [(t', ct), (l', cl)], hm2 =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm2
        obtain ⟨rfl, rfl⟩ := hm2
        refine ⟨rfl, [r.fp * o1, p'.c0 * o2, r.fp * o3], [(p', cp), (t', ct), (l', cl)], ?_,
          deref_bus env.program hcode hpc (p', cp) (t', ct) (l', cl) hpk ht⟩
        rw [show [r.fp * o1, p'.c0 * o2, r.fp * o3] = [r.fp * o1] ++ [p'.c0 * o2, r.fp * o3] from rfl,
          readWords_append, hrp]
        simp only [Option.bind_some, List.getD_cons_zero] at hrs ⊢
        rw [hrs]
        rfl
  | jump oc od of =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨c, hc, d, hd, f, hf, u, hg, he⟩ := he
    obtain ⟨hkc, hkd, hkf⟩ := of_guard hg
    simp only [Option.pure_def, Option.some.injEq] at he
    subst he
    simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrow
    obtain ⟨⟨rs, reads1⟩, hrd, hrow⟩ := hrow
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrow
    obtain ⟨rfl, rfl, rfl⟩ := hrow
    obtain ⟨ca, cb, cc, rfl⟩ := three_reads hidx (mapM_triple hc hd hf) hrd
    refine ⟨?_, _, _, hrd, jump_bus env.program hcode hpc (c, ca) (d, cb) (f, cc) hkc hkd hkf⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    by_cases h0 : c = 0
    · have : c.c0 = 0 := (eq_zero_iff_c0 hkc).mp h0
      simp [h0, this, State.next]
    · have : c.c0 ≠ 0 := fun e ↦ h0 ((eq_zero_iff_c0 hkc).mpr e)
      simp [h0, this]
  | sha3 om0 om1 om2 om3 otail ocap oout =>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, readCells, Option.map_eq_some_iff] at he
    obtain ⟨_, ⟨li, hi, rfl⟩, _, ⟨lo, hlo, rfl⟩, u, hg, he⟩ := he
    obtain ⟨hsz, hcanIn, hout⟩ := of_guard hg
    simp only [Option.pure_def, Option.some.injEq] at he
    subst he
    have hi' : ((List.range stateCells).map fun c ↦ r.fp * sha3InOffset om0 om1 om2 om3 otail ocap c).mapM
        (readMemory κ env.memory) = some li := by
      rw [mapM_map_eq]; rw [mapM_map_eq] at hi; exact hi
    have hlo' : ((List.range stateCells).map fun c ↦ r.fp * sha3OutOffset oout c).mapM
        (readMemory κ env.memory) = some lo := by
      rw [mapM_map_eq]; rw [mapM_map_eq] at hlo; exact hlo
    have hall : (sha3Addrs r.fp om0 om1 om2 om3 otail ocap oout).mapM (readMemory κ env.memory) =
        some (li ++ lo) := by
      rw [sha3Addrs, List.mapM_append, hi', hlo']; rfl
    simp only [instrRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrow
    obtain ⟨⟨rs, reads1⟩, hrd, hrow⟩ := hrow
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrow
    obtain ⟨rfl, rfl, rfl⟩ := hrow
    have hm := readWords_det hidx hall hrd
    have hli : li.length = 13 := by
      rw [length_of_mapM _ _ _ hi']; simp [stateCells]
    have hlol : lo.length = 13 := by
      rw [length_of_mapM _ _ _ hlo']; simp [stateCells]
    have hrsl : rs.length = 26 := by
      have := congrArg List.length hm
      simp only [List.length_map, List.length_append, hli, hlol] at this
      exact this
    refine ⟨rfl, _, _, hrd, sha3_bus env.program hcode hpc rs hrsl fun c hc ↦ ?_⟩
    have hv : (rs.getD c default).1 = (li ++ lo).getD c 0 := by
      rw [← hm, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show c < rs.length by omega)]
      rfl
    rw [hv]
    by_cases hc13 : c < 13
    · rw [List.getD_append _ _ _ _ (by omega), Nat.mod_eq_of_lt hc13]
      have := hcanIn c hc13
      rwa [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD] at this
    · rw [List.getD_append_right _ _ _ _ (by omega), hli]
      have hg := congrArg (fun a : Array E ↦ a.getD (c - 13) 0) hout
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray] at hg
      rw [List.getD_eq_getElem?_getD, hg, show c % 13 = c - 13 by omega]
      have := cellsOfState_canonical (sha3Step (stateOfCells li.toArray)) (show c - 13 < 13 by omega)
      rwa [Array.getD_eq_getD_getElem?] at this

end Pi1.Complete.Core.Trace.Bus

end
