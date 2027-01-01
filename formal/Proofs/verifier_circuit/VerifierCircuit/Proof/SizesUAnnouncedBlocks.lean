module

public import VerifierCircuit.Proof.SizesUAnnounced
public import VerifierCircuit.Proof.SizesUBlocks
import Batteries.Control.Lemmas

/-! # The announced sizes and the blocks of the stacking

A satisfying assignment of the size gadget `Universal.readAnnounced` reads, besides the facts of
`readAnnouncedU_stock`, the blocks of the stacking of its counts as the stock placements of each stock layout of the
class (`readAnnouncedU_blocks`). The proof is the split of `readAnnouncedU_stock` with `stacking_blocks_checked` in
place of `stacking_checked`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout buildLayout tables tableLogFloors readAnnouncedSizes)
open Spec.VerifierCircuit.Universal (Range)

/-- The blocks of the stacking of `counts` read as the stock placements of each stock layout of the class `c` with the
bytecode log of `l`. -/
def CountsBlocks (w : Word → UInt64) (code : List K) (l : Layout) (counts : Universal.Counts) (c : Shape) : Prop :=
  ∀ (rowCounts : List Nat) (lb : Layout), buildLayout code c.logMemory rowCounts = some lb →
    lb.logBytecode = l.logBytecode → lb.tableLogHeights = c.tableLogHeights →
    StackingBlocks w (kappaValue c.logMemory c.tableLogHeights) counts.stacking lb

/-- The Build part of the size gadget after the class is chosen, as `sizes_checked`, with the blocks of the
stacking. -/
private theorem sizesBlocks_checked {Bound : Universal.Whir.Ladder → Builder → Prop}
    {Reads : (Word → UInt64) → OneHot → OneHot → OneHot → Universal.Whir.Ladder → Prop}
    (ladder : LadderChecked Bound Reads) {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s : Builder} (hs : Allocated s) {announced : List Val} (ha : ListBound announced s)
    (len : announced.length = 2 + tables.length) (c : Shape) :
    Checked s (sizesOf l r announced c)
      (fun x t => CountsBound x.1 t ∧ Bound x.1.ladder t ∧ ∀ row ∈ x.2, ListBound row t)
      (fun w x => ∃ c' lc ns, r.has c' = true ∧ c'.layout code = some lc ∧ lc.stackLog ≤ r.capacity ∧
        ns.length = tables.length ∧ rowHeights ns = c'.tableLogHeights ∧ CountsRead w x.1 c' lc ∧
        CountsBlocks w code l x.1 c' ∧ Reads w x.1.stacking.stack x.1.rate x.1.stacking.lanes x.1.ladder ∧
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
  refine Checked.seq (stacking_blocks_checked hs₄ stackWindow pushLength
    (hm.2.2.grow (ss₂.trans (ss₃.trans ss₄))) (fun o ho => (heightBounds o ho).grow ss₄)) fun st s₅ hs₅ ss₅ hst => ?_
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
  obtain ⟨⟨⟨high, fit⟩, stackReads, lanesReads, depthReads⟩, blocks⟩ := pStack m hs' mReads hsReads small.1 small.2
  have fits := stack_fits_capacity hr high _ fit
  obtain ⟨lc, layout, bytecode, stackLog, lanes⟩ := class_layout hr has hsLength fits
  obtain ⟨built, sameHeights, -, -⟩ := fixed_facts layout
  obtain ⟨_, _, -, -, -, -, -, -, -, -, sameMemory, -, -⟩ := buildLayout_parts built
  refine ⟨c', lc, ns, has, layout, stackLog ▸ fits, nsLength, nsHeights,
    ⟨mReads, hsReads, ρReads, stackLog ▸ stackReads, ?_, ?_⟩, fun rowCounts lb => blocks code rowCounts lb, pLadder,
    rowBits, ?_⟩
  · rw [lanes, stackLog]
    exact lanesReads
  · rw [pushDepth built, bytecode, sameMemory, sameHeights]
    exact depthReads
  · simp [mEval, ρEval, countValues, c']

/-- The size gadget of the universal circuit, as `readAnnouncedU_stock`. Each satisfying assignment also reads the
blocks of the stacking of the counts as the stock placements of each stock layout of the class `c` with the bytecode
log of `l` (`CountsBlocks`). -/
theorem readAnnouncedU_blocks {Bound : Universal.Whir.Ladder → Builder → Prop}
    {Reads : (Word → UInt64) → OneHot → OneHot → OneHot → Universal.Whir.Ladder → Prop}
    (ladder : LadderChecked Bound Reads) {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s t : Builder} {tr u : Transcript} (alloc : Allocated s) (ready : Ready tr s) {counts : Universal.Counts}
    {rows : List (List Val)} (run : ((Universal.readAnnounced l r).run tr).run s = some (((counts, rows), u), t)) :
    Allocated t ∧ s.values.size ≤ t.values.size ∧ Ready u t ∧ CountsBound counts t ∧ Bound counts.ladder t ∧
      (∀ row ∈ rows, ListBound row t) ∧
      ∀ w, BaseWords w → Holds w t → Holds w s ∧
        ∃ c lc ns, r.has c = true ∧ c.layout code = some lc ∧ lc.stackLog ≤ r.capacity ∧
          ns.length = tables.length ∧ rowHeights ns = c.tableLogHeights ∧ CountsRead w counts c lc ∧
          CountsBlocks w code l counts c ∧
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
    (sizesBlocks_checked ladder hr ab bv (by simpa using len) c).check sized
  refine ⟨ht, grow.size.trans bt, ⟨by rw [sponge]; exact (ry.grow bt).1, by rw [sponge]; exact ry.2⟩, countsBound,
    ladderBound, rowsBound, fun w base hw => ?_⟩
  obtain ⟨hb, c', lc, ns, has, layout, fits, nsLength, heights, countsRead, blocks, ladderRead, bits, values⟩ :=
    reads w base hw
  obtain ⟨raw, frontRun⟩ := (nextScalars_stock w base _ tr).read read hb.1
  refine ⟨⟨raw, (grow.copies w).mp hb.2⟩, c', lc, ns, has, layout, fits, nsLength, heights, countsRead, blocks,
    ladderRead, bits, ?_⟩
  obtain ⟨ds, sc, frontEq, state⟩ := frontRun.same sponge front
  refine ⟨ds, sc, frontEq, fun rest roots log => ?_⟩
  apply stock_announced layout _ nsLength heights
  simpa only [values, List.cons_append] using state rest roots log

end VerifierCircuit.Proof
