module

public import VerifierCircuit.Proof.SizesUStack
public import VerifierCircuit.Proof.SizesUClass
public import VerifierCircuit.Proof.SizesURowCount
public import VerifierCircuit.Proof.ComposeReadSizes
public import Spec.VerifierCircuit.Universal.Counts
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WhirQueriesU

/-! # The announced sizes of a class of the range

A satisfying assignment of the size gadget `Universal.readAnnounced` reads the announced sizes as a class of the range
that the stock verifier admits with a stack log at most the capacity (`readAnnouncedU_stock`). It reads the one-hots
as the sizes of that class and the derived sizes of its stock layout, the returned bits as the bits of its row counts,
and the stock `readAnnouncedSizes` reads the same prefix of the proof to the layout of the class.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables tableLogFloors readAnnouncedSizes)
open Spec.VerifierCircuit.Universal (Range)

/-- The one-hots of `counts` read as the sizes of the class `c` and the derived sizes of its stock layout `lc`. -/
def CountsRead (w : Word → UInt64) (counts : Universal.Counts) (c : Shape) (lc : Layout) : Prop :=
  OneHotReads w counts.memory c.logMemory ∧ List.Forall₂ (OneHotReads w) counts.heights c.tableLogHeights ∧
    OneHotReads w counts.rate c.logInvRate ∧ OneHotReads w counts.stacking.stack lc.stackLog ∧
    OneHotReads w counts.stacking.lanes lc.stackLanes ∧
    OneHotReads w counts.stacking.depth (LeanVM.Protocol.Verifier.busLayout [0, 1, lc.logMemory, lc.logBytecode]
                                          lc.push).depth

/-- Each value of `counts` is bounded. -/
def CountsBound (counts : Universal.Counts) (t : Builder) : Prop :=
  OneHotBound counts.memory t ∧ (∀ o ∈ counts.heights, OneHotBound o t) ∧ OneHotBound counts.rate t ∧
    StackingBound counts.stacking t

/-- The WHIR ladder that `Counts.new` selects by the stack log and the rate. -/
def ladderOf (stack rate lanes : OneHot) : Build Universal.Whir.Ladder := do
  let configs ← (List.range' stack.low (stack.high + 1 - stack.low)).mapM fun stackLog =>
    (List.range' rate.low (rate.high + 1 - rate.low)).mapM fun logInvRate => do
      return (⟨stackLog, ← liftM (LeanVM.Parameters.Whir.ladder stackLog logInvRate)⟩ : Universal.Whir.Config)
  Universal.Whir.Ladder.new stack rate lanes configs

/-- The ladder of the counts keeps the allocation and the constraints that an assignment satisfies, with a bound and a
reading of the ladder. The WHIR part of stage 2 proves it and chooses `Bound` and `Reads`. -/
structure LadderChecked (Bound : Universal.Whir.Ladder → Builder → Prop)
    (Reads : (Word → UInt64) → OneHot → OneHot → OneHot → Universal.Whir.Ladder → Prop) : Prop where
  checked : ∀ {s : Builder}, Allocated s → ∀ {stack rate lanes : OneHot}, OneHotBound stack s → OneHotBound rate s →
    OneHotBound lanes s →
      Checked s (ladderOf stack rate lanes) Bound (fun w ladder => Reads w stack rate lanes ladder)

/-- `Counts.new` as the stacking followed by the ladder. -/
theorem counts_form (memory : OneHot) (heights : List OneHot) (rate : OneHot) (l : Layout) :
    Universal.Counts.new memory heights rate l = (do
      let st ← Universal.Stacking.new memory heights l
      let ladder ← ladderOf st.stack rate st.lanes
      return ⟨memory, heights, rate, st, ladder⟩ : Build _) := by
  simp only [Universal.Counts.new, ladderOf, bind_assoc]

/-- The class step of `Universal.readAnnounced`. -/
def chooseClass (r : Range) (announced : List Val) (bytecode : List K) : Walk Shape := do
  match ← r.find announced bytecode with
  | some c => pure c
  | none => do Transcript.reject; pure r.low

/-- The one-hot of an announced size and its check against the announced value. -/
def announcedSize (low high value : Nat) (announced : Val) : Build OneHot := do
  let oneHot ← OneHot.new low high value
  let words := (List.range' low (high + 1 - low)).map fun word => Val.constant (ofK (K.ofBits word))
  announced.assertEq (← oneHot.select words)
  return oneHot

/-- The Build part of `Universal.readAnnounced` after the class step. -/
def sizesOf (l : Layout) (r : Range) (announced : List Val) (c : Shape) :
    Build (Universal.Counts × List (List Val)) := do
  let memory ← announcedSize r.low.logMemory r.high.logMemory c.logMemory announced[0]!
  let rate ← announcedSize r.low.logInvRate r.high.logInvRate c.logInvRate announced[1 + tables.length]!
  let heights ← (List.range tables.length).mapM fun t =>
    OneHot.new r.low.tableLogHeights[t]! r.high.tableLogHeights[t]! c.tableLogHeights[t]!
  let rows ← (((announced.drop 1).take tables.length).zip (heights.zip tableLogFloors)).mapM
    fun (count, height, floor) => Universal.rowCount count height floor
  return (← Universal.Counts.new memory heights rate l, rows)

/-- `Universal.readAnnounced` as the scalar reads, the class step and the Build part. -/
theorem readAnnouncedU_form (l : Layout) (r : Range) :
    Universal.readAnnounced l r = (do
      let announced ← Transcript.nextScalars (2 + tables.length)
      let c ← chooseClass r announced l.bytecode
      liftM (sizesOf l r announced c) : Walk _) := by
  unfold Universal.readAnnounced chooseClass
  simp only [bind_assoc]
  congr 1
  funext announced
  congr 1
  funext found
  cases found <;> simp only [pure_bind, bind_assoc, sizesOf, announcedSize, liftM_bind, liftM_pure, lift_mapM]

theorem size_checked {s : Builder} (hs : Allocated s) (low high value : Nat) {announced : Val}
    (ha : ValBound announced s) :
    Checked s (announcedSize low high value announced)
      (fun o t => o.low = low ∧ o.entries.length = high - low + 1 ∧ OneHotBound o t)
      (fun w o => ∃ v, v ≤ high ∧ OneHotReads w o v ∧ eval w announced = eOfNat v) := by
  unfold announcedSize
  refine Checked.seq (oneHot_new_reads hs low high value) fun o t ht st ⟨hl, hn, hb⟩ => ?_
  refine Checked.seq (oneHot_select_reads ht hb (fun x hx => ?_)) fun x u hu tu hx => ?_
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact constant_bound _ _
  refine Checked.seq (Checked.assertEq hu (valBound_grow ha (st.trans tu)) hx) fun _ q hq uq _ => ?_
  refine Checked.pure hq ⟨hl, hn, hb.grow (tu.trans uq)⟩ fun w _ equal select ⟨v, hv, reads⟩ => ⟨v, hv, reads, ?_⟩
  have inside : v - low < high + 1 - low := by have := reads.1; omega
  rw [equal, select v reads, hl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' inside]
  simp only [Option.map_some, Option.getD_some, eval_constant, eOfNat]
  congr 2
  have := reads.1
  omega

theorem rows_checked {s : Builder} (hs : Allocated s) {counts : List Val} {heights : List OneHot}
    {floors : List Nat} (hc : ListBound counts s) (hh : ∀ o ∈ heights, OneHotBound o s)
    (valid : List.Forall₂ (fun o f => f ≤ o.low ∧ o.high < 64) heights floors)
    (len : counts.length = heights.length) :
    Checked s ((counts.zip (heights.zip floors)).mapM fun (count, height, floor) =>
        Universal.rowCount count height floor)
      (fun rows t => ∀ row ∈ rows, ListBound row t)
      (fun w rows => ∀ hs, List.Forall₂ (OneHotReads w) heights hs →
        ∃ ns, counts.map (eval w) = ns.map eOfNat ∧ List.zipWith (fun n f => max (log2Ceil n) f) ns floors = hs ∧
          rows.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) heights ns) := by
  induction valid generalizing counts s with
  | nil =>
    obtain rfl : counts = [] := List.eq_nil_of_length_eq_zero len
    refine Checked.pure hs (by simp) fun w _ hs reads => ⟨[], ?_⟩
    cases reads
    simp
  | @cons o f os fs head tail ih =>
    obtain ⟨count, counts, rfl⟩ := List.exists_cons_of_length_eq_add_one len
    rw [List.zip_cons_cons, List.zip_cons_cons, List.mapM_cons]
    refine Checked.seq (rowCountU_checked hs (hc _ List.mem_cons_self) (hh o List.mem_cons_self) f head.1 head.2)
      fun row t ht st ⟨hrow, _⟩ => ?_
    refine Checked.seq (ih ht (fun x hx => valBound_grow (hc x (List.mem_cons_of_mem _ hx)) st)
      (fun o' ho' => (hh o' (List.mem_cons_of_mem _ ho')).grow st) (by simpa using len)) fun rows u hu tu hrows => ?_
    refine Checked.pure hu (fun r hr => ?_) fun w _ rest first hs reads => ?_
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact listBound_grow hrow tu
      · exact hrows r hr
    · cases reads with
      | cons hfirst hrest =>
        obtain ⟨n, value, height, bits⟩ := first _ hfirst
        obtain ⟨ns, values, heights, rowBits⟩ := rest _ hrest
        exact ⟨n :: ns, by simp [value, values], by simp [height, heights], by simp [bits, rowBits]⟩

theorem choose_values {α : Type} {w : Word → UInt64} {xs : List α} {heights : List OneHot}
    (reads : List.Forall₂ (fun _ o => ∃ v, OneHotReads w o v) xs heights) :
    ∃ hs, List.Forall₂ (OneHotReads w) heights hs := by
  induction reads with
  | nil => exact ⟨[], .nil⟩
  | cons first _ ih =>
    obtain ⟨v, hv⟩ := first
    obtain ⟨hs, rest⟩ := ih
    exact ⟨v :: hs, .cons hv rest⟩

/-- The parts of the announced list of the memory log, the row counts and the rate. -/
theorem announced_parts (mem rate : Val) (counts : List Val) (len : counts.length = tables.length) :
    (mem :: (counts ++ [rate]))[0]! = mem ∧ (mem :: (counts ++ [rate]))[1 + tables.length]! = rate ∧
      ((mem :: (counts ++ [rate])).drop 1).take tables.length = counts := by
  refine ⟨rfl, ?_, by simp [← len]⟩
  rw [getElem!_pos _ _ (by simp [len]; omega)]
  simp [Nat.add_comm 1, List.getElem_append_right, len]

/-- The Build part of the size gadget after the class is chosen, which is the one-hots of the announced sizes, the row
counts and the stacking. -/
private theorem sizes_checked {Bound : Universal.Whir.Ladder → Builder → Prop}
    {Reads : (Word → UInt64) → OneHot → OneHot → OneHot → Universal.Whir.Ladder → Prop}
    (ladder : LadderChecked Bound Reads) {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s : Builder} (hs : Allocated s) {announced : List Val} (ha : ListBound announced s)
    (len : announced.length = 2 + tables.length) (c : Shape) :
    Checked s (sizesOf l r announced c)
      (fun x t => CountsBound x.1 t ∧ Bound x.1.ladder t ∧ ∀ row ∈ x.2, ListBound row t)
      (fun w x => ∃ c' lc ns, r.has c' = true ∧ c'.layout code = some lc ∧ lc.stackLog ≤ r.capacity ∧
        ns.length = tables.length ∧ rowHeights ns = c'.tableLogHeights ∧ CountsRead w x.1 c' lc ∧
        Reads w x.1.stacking.stack x.1.rate x.1.stacking.lanes x.1.ladder ∧
        x.2.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) x.1.heights ns ∧
        announced.map (eval w) = eOfNat c'.logMemory :: (ns.map eOfNat ++ [eOfNat c'.logInvRate])) := by
  obtain ⟨mem, counts, rate, rfl, nc⟩ := size_fields _ len
  obtain ⟨atMemory, atRate, atCounts⟩ := announced_parts mem rate counts nc
  obtain ⟨lowLength, highLength, memoryOrder, rateOrder, window⟩ := range_window hr
  obtain ⟨stackWindow, pushLength, bytecodeSmall⟩ := range_layout_window hr
  unfold sizesOf
  rw [atMemory, atRate, atCounts]
  refine Checked.seq (size_checked hs _ _ c.logMemory (ha mem (by simp))) fun memory s₁ hs₁ ss₁ hm => ?_
  refine Checked.seq (size_checked hs₁ _ _ c.logInvRate (valBound_grow (ha rate (by simp)) ss₁))
    fun rateHot s₂ hs₂ ss₂ hρ => ?_
  refine Checked.seq (Checked.mapM₂ _ (fun t o u => o.low = r.low.tableLogHeights[t]! ∧
      o.entries.length = r.high.tableLogHeights[t]! - r.low.tableLogHeights[t]! + 1 ∧ OneHotBound o u)
      (fun w t o => ∃ v, v ≤ r.high.tableLogHeights[t]! ∧ OneHotReads w o v)
      (fun _ _ _ _ ⟨a, b, h⟩ g => ⟨a, b, h.grow g⟩) _ hs₂
      fun t _ u hu _ => oneHot_new_reads hu _ _ _) fun heights s₃ hs₃ ss₃ hh => ?_
  obtain ⟨heightsLength, heightAt⟩ : heights.length = tables.length ∧ ∀ i (hi : i < heights.length),
      heights[i].low = r.low.tableLogHeights[i]! ∧ heights[i].high = r.high.tableLogHeights[i]! ∧
        OneHotBound heights[i] s₃ := by
    obtain ⟨len, each⟩ := List.forall₂_iff_get.mp hh
    simp only [List.length_range] at len
    refine ⟨len.symm, fun i hi => ?_⟩
    obtain ⟨low, length, bound⟩ := each i (by simp; omega) hi
    simp only [List.get_eq_getElem, List.getElem_range] at low length bound
    have := (window i (by omega)).2.1
    exact ⟨low, by unfold OneHot.high; omega, bound⟩
  have heightBounds : ∀ o ∈ heights, OneHotBound o s₃ := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    exact (heightAt i hi).2.2
  have valid : List.Forall₂ (fun o f => f ≤ o.low ∧ o.high < 64) heights tableLogFloors := by
    rw [List.forall₂_iff_get]
    refine ⟨by rw [heightsLength]; decide, fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem]
    obtain ⟨low, high, _⟩ := heightAt i h₁
    have := window i (by omega)
    rw [low, high, ← getElem!_pos tableLogFloors i h₂]
    omega
  have grown : s.values.size ≤ s₃.values.size := ss₁.trans (ss₂.trans ss₃)
  refine Checked.seq (rows_checked hs₃ (fun x hx => valBound_grow (ha x (by simp [hx])) grown) heightBounds valid
    (by rw [nc, heightsLength])) fun rows s₄ hs₄ ss₄ hrows => ?_
  simp only [counts_form, bind_assoc, pure_bind]
  refine Checked.seq (stacking_checked hs₄ stackWindow pushLength (hm.2.2.grow (ss₂.trans (ss₃.trans ss₄)))
    (fun o ho => (heightBounds o ho).grow ss₄)) fun st s₅ hs₅ ss₅ hst => ?_
  refine Checked.seq (ladder.checked hs₅ hst.1 (hρ.2.2.grow (ss₃.trans (ss₄.trans ss₅))) hst.2.1)
    fun ladderValue s₆ hs₆ ss₆ hl => ?_
  refine Checked.pure hs₆ ?_ ?_
  · exact ⟨⟨hm.2.2.grow (ss₂.trans (ss₃.trans (ss₄.trans (ss₅.trans ss₆)))),
      fun o ho => (heightBounds o ho).grow (ss₄.trans (ss₅.trans ss₆)),
      hρ.2.2.grow (ss₃.trans (ss₄.trans (ss₅.trans ss₆))), hst.grow ss₆⟩, hl,
      fun row hr => listBound_grow (hrows row hr) (ss₅.trans ss₆)⟩
  intro w _ pLadder pStack pRows pHeights pRate pMemory
  obtain ⟨m, mHigh, mReads, mEval⟩ := pMemory
  obtain ⟨ρ, ρHigh, ρReads, ρEval⟩ := pRate
  obtain ⟨hs', hsReads⟩ := choose_values (pHeights.imp fun _ _ ⟨v, _, h⟩ => ⟨v, h⟩)
  obtain ⟨ns, countValues, nsHeights, rowBits⟩ := pRows hs' hsReads
  have hsLength : hs'.length = tables.length := hsReads.length_eq.symm.trans heightsLength
  have nsLength : ns.length = tables.length := by
    have := congrArg List.length countValues
    simp only [List.length_map] at this
    omega
  have between (i : Nat) (hi : i < tables.length) :
      r.low.tableLogHeights[i]! ≤ hs'[i]! ∧ hs'[i]! ≤ r.high.tableLogHeights[i]! := by
    obtain ⟨low, high, _⟩ := heightAt i (by omega)
    have reads := List.forall₂_iff_get.mp hsReads |>.2 i (by omega) (by omega)
    simp only [List.get_eq_getElem] at reads
    rw [getElem!_pos hs' i (by omega), ← low, ← high]
    exact ⟨reads.1, reads.high⟩
  let c' : Shape := ⟨m, hs', ρ⟩
  have has : r.has c' = true := has_of_window ⟨hm.1 ▸ mReads.1, mHigh⟩ ⟨hρ.1 ▸ ρReads.1, ρHigh⟩ lowLength hsLength
    highLength between
  obtain ⟨-, -, -, -, -, memoryMax, -, -, -, -, classWindow⟩ := class_window hr has hsLength
  have small := totals_small (m := m) (hs := hs') bytecodeSmall
    (by have := memoryMax; unfold LeanVM.Parameters.maxLogMem at this; omega)
    (fun i => by
      by_cases hi : i < tables.length
      · have := classWindow i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        simp only [c', getElem!_pos hs' i (by omega)] at this
        omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp)
  obtain ⟨⟨high, fit⟩, stackReads, lanesReads, depthReads⟩ := pStack m hs' mReads hsReads small.1 small.2
  have fits := stack_fits_capacity hr high _ fit
  obtain ⟨lc, layout, bytecode, stackLog, lanes⟩ := class_layout hr has hsLength fits
  obtain ⟨built, sameHeights, -, -⟩ := fixed_facts layout
  obtain ⟨_, _, -, -, -, -, -, -, -, -, sameMemory, -, -⟩ := buildLayout_parts built
  refine ⟨c', lc, ns, has, layout, stackLog ▸ fits, nsLength, nsHeights,
    ⟨mReads, hsReads, ρReads, stackLog ▸ stackReads, ?_, ?_⟩, pLadder, rowBits, ?_⟩
  · rw [lanes, stackLog]
    exact lanesReads
  · rw [pushDepth built, bytecode, sameMemory, sameHeights]
    exact depthReads
  · simp [mEval, ρEval, countValues, c']

/-- The values of a list of `Val`s are their assigned values. -/
theorem announcedValues_run (announced : List Val) (s : Builder) :
    (announced.mapM Val.value).run s = some (announced.map (·.assigned (s.values[·]!)), s) := by
  induction announced with
  | nil => rfl
  | cons v vs ih =>
    rw [List.mapM_cons, StateT.run_bind]
    change (((vs.mapM Val.value) >>= fun rest => pure (v.assigned (s.values[·]!) :: rest)).run s) = _
    rw [StateT.run_bind, ih]
    rfl

/-- `Range.find` changes no builder. -/
theorem rangeFind_run {r : Range} {announced : List Val} {bytecode : List K} {s t : Builder}
    {x : Option Shape} (run : (r.find announced bytecode).run s = some (x, t)) : t = s := by
  unfold Range.find at run
  rw [StateT.run_bind, announcedValues_run] at run
  obtain ⟨⟨_, _⟩, found, run⟩ := Option.bind_eq_some_iff.mp run
  cases found
  dsimp only at run
  split at run <;> exact (Prod.mk.inj (Option.some.inj run)).2.symm

theorem chooseClass_run {r : Range} {announced : List Val} {bytecode : List K} {tr u : Transcript}
    {s t : Builder} {c : Shape} (run : ((chooseClass r announced bytecode).run tr).run s = some ((c, u), t)) :
    t = s ∧ u.sponge = tr.sponge ∧ u.front = tr.front := by
  unfold chooseClass at run
  rw [StateT.run_bind] at run
  change ((((r.find announced bytecode) >>= fun x => pure (x, tr)) >>= _).run s) = _ at run
  rw [bind_assoc, StateT.run_bind] at run
  obtain ⟨⟨x, b⟩, found, run⟩ := Option.bind_eq_some_iff.mp run
  obtain rfl := rangeFind_run found
  simp only [pure_bind] at run
  cases x with
  | some c' => cases run; exact ⟨rfl, rfl, rfl⟩
  | none => cases run; exact ⟨rfl, rfl, rfl⟩

theorem FrontRun.same {β : Type} {w : Word → UInt64} {t y u : Transcript} {p : VerifierProgram β} {b : β}
    (h : FrontRun w t y p b) (sponge : u.sponge = y.sponge) (front : u.front = y.front) : FrontRun w t u p b := by
  obtain ⟨cells, scalars, hy, run⟩ := h
  exact ⟨cells, scalars, front ▸ hy, fun rest roots log => by
    rw [run rest roots log]; simp [stockState, sponge]⟩

/-- The size gadget of the universal circuit. Each satisfying assignment reads the announced sizes as a class `c` of the
range that the stock verifier admits (`c.layout code = some lc`) with a stack log at most the capacity of the range.
It reads the one-hots of the counts as the sizes of `c` and the derived sizes of `lc`, the returned bits as the bits of
the row counts `ns`, whose stock heights are those of `c`, and the stock `readAnnouncedSizes` reads the same prefix of
the proof to the layout `withRows lc ns` and the rate of `c`. -/
theorem readAnnouncedU_stock {Bound : Universal.Whir.Ladder → Builder → Prop}
    {Reads : (Word → UInt64) → OneHot → OneHot → OneHot → Universal.Whir.Ladder → Prop}
    (ladder : LadderChecked Bound Reads) {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s t : Builder} {tr u : Transcript} (alloc : Allocated s) (ready : Ready tr s) {counts : Universal.Counts}
    {rows : List (List Val)} (run : ((Universal.readAnnounced l r).run tr).run s = some (((counts, rows), u), t)) :
    Allocated t ∧ s.values.size ≤ t.values.size ∧ Ready u t ∧ CountsBound counts t ∧ Bound counts.ladder t ∧
      (∀ row ∈ rows, ListBound row t) ∧
      ∀ w, BaseWords w → Holds w t → Holds w s ∧
        ∃ c lc ns, r.has c = true ∧ c.layout code = some lc ∧ lc.stackLog ≤ r.capacity ∧
          ns.length = tables.length ∧ rowHeights ns = c.tableLogHeights ∧ CountsRead w counts c lc ∧
          Reads w counts.stacking.stack counts.rate counts.stacking.lanes counts.ladder ∧
          rows.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) counts.heights ns ∧
          FrontRun w tr u (readAnnouncedSizes code) (withRows lc ns, c.logInvRate) := by
  have stage := Stage.mapList_length (List.range (2 + tables.length)) alloc ready
    (f := fun _ => Transcript.nextScalar) (fun _ _ _ _ hb _ hu => nextScalar_stage hb hu)
  obtain ⟨⟨vs, y⟩, b, read, ab, grow, ry, bv, len⟩ := stage
  change ((Transcript.nextScalars (2 + tables.length)).run tr).run s = some ((vs, y), b) at read
  rw [readAnnouncedU_form, StateT.run_bind] at run
  obtain ⟨⟨⟨vs', y'⟩, b'⟩, read', run⟩ := Option.bind_eq_some_iff.mp run
  have same : some ((vs, y), b) = some ((vs', y'), b') := read.symm.trans read'
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := same
  subst h₁ h₂ h₃
  dsimp only at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨⟨c, z⟩, d⟩, chosen, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hd, sponge, front⟩ := chooseClass_run chosen
  subst d
  change ((sizesOf l r vs c >>= fun x => pure (x, z)).run b) = _ at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨x, e⟩, sized, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  obtain ⟨ht, bt, ⟨countsBound, ladderBound, rowsBound⟩, reads⟩ :=
    (sizes_checked ladder hr ab bv (by simpa using len) c).check sized
  refine ⟨ht, grow.size.trans bt, ⟨by rw [sponge]; exact (ry.grow bt).1, by rw [sponge]; exact ry.2⟩, countsBound,
    ladderBound, rowsBound, fun w base hw => ?_⟩
  obtain ⟨hb, c', lc, ns, has, layout, fits, nsLength, heights, countsRead, ladderRead, bits, values⟩ := reads w base hw
  obtain ⟨raw, frontRun⟩ := (nextScalars_stock w base _ tr).read read hb.1
  refine ⟨⟨raw, (grow.copies w).mp hb.2⟩, c', lc, ns, has, layout, fits, nsLength, heights, countsRead, ladderRead,
    bits, ?_⟩
  obtain ⟨ds, sc, frontEq, state⟩ := frontRun.same sponge front
  refine ⟨ds, sc, frontEq, fun rest roots log => ?_⟩
  apply stock_announced layout _ nsLength heights
  simpa only [values, List.cons_append] using state rest roots log

end VerifierCircuit.Proof
