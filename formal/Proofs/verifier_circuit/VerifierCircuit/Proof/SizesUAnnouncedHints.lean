module

public import VerifierCircuit.Proof.SizesUAnnouncedHonest
public import VerifierCircuit.Proof.PoolEmptyQueriesValues
public import VerifierCircuit.Proof.WhirLevelUFacts
public import VerifierCircuit.Proof.SizesUAnnouncedHintsLadder
public import VerifierCircuit.Proof.SizesUAnnouncedHintsSim
public import VerifierCircuit.Proof.WhirLevelULadderOfReplay
import VerifierCircuit.Proof.SizesUAnnouncedReplay
import VerifierCircuit.Proof.SizesUStackReplay
import VerifierCircuit.Proof.SizesURowCountReplay

/-! # The one-hots of the size gadget at the recorded values

Each run of the size gadget reads the one-hots of the level-0 lanes and of the tree height of each level at their own
values, at each assignment that agrees with its end values (`readAnnouncedU_hints`). The run need not be honest: the
one-hots of `OneHot.new` and `Stacking.new` read only the values of the builder (`Sim`), so their readings come from
the honest run from the cleared builder (`OneHot.new_hints`, `Stacking.new_hints`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables)
open Spec.VerifierCircuit.Universal (Range)

private theorem bind_some {α β : Type} {f : Build α} {g : α → Build β} {s t : Builder} {b : β}
    (run : (f >>= g).run s = some (b, t)) : ∃ a u, f.run s = some (a, u) ∧ (g a).run u = some (b, t) := by
  rw [StateT.run_bind] at run
  obtain ⟨⟨a, u⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨a, u, first, rest⟩

private theorem agrees_of_values {w : Word → UInt64} {t t' : Builder} (h : t'.values = t.values)
    (hw : Agrees w t) : Agrees w t' := by
  unfold Agrees at *
  rw [h]
  exact hw

/-- A run that simulates has the facts of the honest run from the cleared builder, at a builder with its end
values. -/
private theorem Sim.honest {α : Type} {f : Build α} (sim : Sim f) {s t : Builder} {a : α}
    (run : f.run s = some (a, t)) {B : α → Builder → Prop} (h : HonestBuild (clearBuilder s) f B) :
    ∃ t', t'.values = t.values ∧ B a t' := by
  obtain ⟨t', run', values⟩ := Sim.run sim run
  obtain ⟨a', t'', run'', -, -, -, -, hb⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run'.symm.trans run''))
  exact ⟨t', values, hb⟩

/-- A step that keeps the allocation keeps the values and ends allocated. -/
private theorem keptAllocated {α : Type} {f : Build α} (ports : @KeepsPorts allocatedKept _ f) {s t : Builder}
    {a : α} (hs : Allocated s) (run : f.run s = some (a, t)) : Keeps s t ∧ Allocated t :=
  let h := @KeepsPorts.eq allocatedKept _ f ports _ _ _ run
  ⟨h.1, h.2 hs⟩

/-- Each run of `OneHot.new` reads as its value at each assignment that agrees with its end values. -/
theorem OneHot.new_hints {s t : Builder} (hs : Allocated s) {low high value : Nat} {o : OneHot}
    (run : (OneHot.new low high value).run s = some (o, t)) :
    Allocated t ∧ Keeps s t ∧ OneHotBound o t ∧ o.value = value ∧ ∀ w, Agrees w t → OneHotReads w o value := by
  obtain ⟨lowV, valueHigh, -, ov, -⟩ := OneHot.new_bounds run
  obtain ⟨ht, -, ⟨-, -, bound⟩, -⟩ := (oneHot_new_reads hs low high value).check run
  obtain ⟨t', values, -, -, -, reads⟩ := Sim.honest (OneHot.new_sim low high value) run
    (oneHot_new_replay (clearBuilder_allocated hs) (clearBuilder_honest hs) lowV valueHigh)
  exact ⟨ht, (keptAllocated (by
    let _ : BuilderInvariant := allocatedKept; change PortsKept (m := Build) _; exact OneHot.new_ports low high value)
    hs run).1, bound, ov,
    fun w hw => reads w (agrees_of_values values hw)⟩

/-- Each run of `Stacking.new` at the hints of a class reads the one-hots of the stack log and of the level-0 lanes at
their values, at each assignment that agrees with its end values. -/
theorem Stacking.new_hints {s t : Builder} (hs : Allocated s) {memory : OneHot} {heights : List OneHot} {l : Layout}
    (window : LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (push : l.push.length = (tables.map (·.flushes.push.length)).sum)
    (pull : l.pull.length = (tables.map (·.flushes.pull.length)).sum)
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) (heightCount : tables.length ≤ heights.length)
    {m : Nat} {hs' : List Nat} (memoryValue : memory.value = m) (heightValues : heights.map (·.value) = hs')
    (memoryReads : ∀ w, Agrees w s → OneHotReads w memory m)
    (heightsReads : ∀ w, Agrees w s → List.Forall₂ (OneHotReads w) heights hs')
    (fits : stackTotal l.logBytecode m hs' ≤ 2 ^ l.stackLog) {st : Universal.Stacking}
    (run : (Universal.Stacking.new memory heights l).run s = some (st, t)) :
    Allocated t ∧ Keeps s t ∧ StackingBound st t ∧ LeanVM.Parameters.Whir.minLogStack ≤ st.stack.low ∧
      st.stack.high ≤ l.stackLog ∧
      ∀ w, Agrees w t → OneHotReads w st.stack st.stack.value ∧ OneHotReads w st.lanes st.lanes.value := by
  have cs := clearBuilder_allocated hs
  have ch := clearBuilder_honest hs
  obtain ⟨t', values, bound, stackLow, stackHigh, reads⟩ := Sim.honest (Stacking.new_sim memory heights l) run
    (stacking_replay cs ch window push pull hm hh heightCount memoryValue heightValues memoryReads heightsReads fits)
  obtain ⟨-, -, stackValue, lanesValue⟩ := Sim.honest (Stacking.new_sim memory heights l) run
    (stacking_values_replay cs ch window push pull hm hh heightCount memoryValue heightValues memoryReads
      heightsReads fits)
  obtain ⟨keeps, ht⟩ := keptAllocated (by
    let _ : BuilderInvariant := allocatedKept; change PortsKept (m := Build) _;
    exact Stacking.new_ports memory heights l)
    hs run
  refine ⟨ht, keeps, bound.grow (le_of_eq (congrArg Array.size values)), stackLow, stackHigh, fun w hw => ?_⟩
  obtain ⟨stackReads, lanesReads, -⟩ := reads w (agrees_of_values values hw)
  exact ⟨stackValue ▸ stackReads, lanesValue ▸ lanesReads⟩

/-- An announced size reads as its value at the end of each run. -/
private theorem announcedSize_hints {s t : Builder} (hs : Allocated s) {low high value : Nat} {announced : Val}
    {o : OneHot} (run : (announcedSize low high value announced).run s = some (o, t)) :
    Allocated t ∧ Keeps s t ∧ OneHotBound o t ∧ o.value = value ∧ (∀ w, Agrees w t → OneHotReads w o value) ∧
      o.low = low ∧ o.entries.length = high - low + 1 := by
  unfold announcedSize at run
  obtain ⟨o', u, first, run⟩ := bind_some run
  obtain ⟨-, -, oLow, -, oLength⟩ := OneHot.new_bounds first
  obtain ⟨hu, ku, bound, value', reads⟩ := OneHot.new_hints hs first
  obtain ⟨x, v, select, run⟩ := bind_some run
  obtain ⟨kv, hv⟩ := keptAllocated (by
    let _ : BuilderInvariant := allocatedKept; change PortsKept (m := Build) _; exact OneHot.select_ports _ _)
    hu select
  obtain ⟨⟨⟩, y, assert, run⟩ := bind_some run
  obtain ⟨ky, hy⟩ := keptAllocated (by
    let _ : BuilderInvariant := allocatedKept; change PortsKept (m := Build) _; exact keepPorts_assert _ _)
    hv assert
  cases run
  exact ⟨hy, ku.trans (kv.trans ky), bound.grow (kv.trans ky).size, value',
    fun w hw => reads w (kv.agrees (ky.agrees hw)), oLow, oLength⟩

/-- The one-hots of a list of sizes read as their values at the end of each run. -/
private theorem heights_hints (lows highs values : Nat → Nat) :
    ∀ (ts : List Nat) {s t : Builder} {os : List OneHot}, Allocated s →
      (ts.mapM fun i => OneHot.new (lows i) (highs i) (values i)).run s = some (os, t) →
      Allocated t ∧ Keeps s t ∧ List.Forall₂ (fun i o => OneHotBound o t ∧ o.value = values i ∧
        ∀ w, Agrees w t → OneHotReads w o (values i)) ts os
  | [], s, t, os, hs, run => by
    rw [List.mapM_nil] at run
    cases run
    exact ⟨hs, Keeps.refl s, .nil⟩
  | i :: ts, s, t, os, hs, run => by
    rw [List.mapM_cons] at run
    obtain ⟨o, u, first, run⟩ := bind_some run
    obtain ⟨hu, ku, bound, value, reads⟩ := OneHot.new_hints hs first
    obtain ⟨rest, v, others, run⟩ := bind_some run
    obtain ⟨hv, kv, each⟩ := heights_hints lows highs values ts hu others
    cases run
    exact ⟨hv, ku.trans kv, .cons ⟨bound.grow kv.size, value, fun w hw => reads w (kv.agrees hw)⟩ each⟩

/-- The Build part of the size gadget at an admitted class of the range reads the one-hots of the stack log, the rate,
the level-0 lanes and the tree height of each level at their values, and the ladder as the stock ladder of the stack
log and the rate, at each assignment that agrees with its end values. -/
theorem sizesOf_hints {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) {c : Shape}
    {lc : Layout} (has : r.has c = true) (fixed : c.layout code = some lc) (fits : lc.stackLog ≤ r.capacity)
    (announced : List Val) {s t : Builder} (hs : Allocated s) {x : Universal.Counts × List (List Val)}
    (run : (sizesOf l r announced c).run s = some (x, t)) :
    ∀ w, Agrees w t → OneHotReads w x.1.stacking.stack x.1.stacking.stack.value ∧
      OneHotReads w x.1.rate x.1.rate.value ∧ OneHotReads w x.1.stacking.lanes x.1.stacking.lanes.value ∧
      (∀ slot ∈ x.1.ladder.levels, OneHotReads w slot.height slot.height.value) ∧
      ∃ levels, LeanVM.Parameters.Whir.ladder x.1.stacking.stack.value x.1.rate.value = some levels ∧
        configAt x.1.ladder x.1.stacking.stack.value x.1.rate.value = some ⟨x.1.stacking.stack.value, levels⟩ ∧
        LadderReads w x.1.ladder ⟨x.1.stacking.stack.value, levels⟩ := by
  have cLength : c.tableLogHeights.length = tables.length := (fixed_rows_valid fixed).2.1
  obtain ⟨stackWindow, pushLength, -⟩ := range_layout_window hr
  obtain ⟨-, fitsStack⟩ := class_stack hr has fixed fits
  unfold sizesOf at run
  simp only [counts_form, bind_assoc, pure_bind] at run
  obtain ⟨memory, s₁, memoryRun, run⟩ := bind_some run
  obtain ⟨h₁, -, mBound, mValue, mReads, -⟩ := announcedSize_hints hs memoryRun
  obtain ⟨rate, s₂, rateRun, run⟩ := bind_some run
  obtain ⟨h₂, k₂, ρBound, ρValue, ρReads, ρLow, ρLength⟩ := announcedSize_hints h₁ rateRun
  obtain ⟨heights, s₃, heightsRun, run⟩ := bind_some run
  obtain ⟨h₃, k₃, each⟩ := heights_hints (fun t => r.low.tableLogHeights[t]!) (fun t => r.high.tableLogHeights[t]!)
    (fun t => c.tableLogHeights[t]!) _ h₂ heightsRun
  obtain ⟨rows, s₄, rowsRun, run⟩ := bind_some run
  obtain ⟨k₄, h₄⟩ := keptAllocated (by
    let _ : BuilderInvariant := allocatedKept
    change PortsKept (m := Build) _
    exact keepPorts_list _ fun _ => rowCountU_ports _ _ _) h₃ rowsRun
  obtain ⟨st, s₅, stRun, run⟩ := bind_some run
  have heightsLength : heights.length = tables.length := by simpa using each.length_eq.symm
  have heightAt : ∀ i (hi : i < heights.length), OneHotBound heights[i] s₃ ∧
      heights[i].value = c.tableLogHeights[i]! ∧ ∀ w, Agrees w s₃ → OneHotReads w heights[i] c.tableLogHeights[i]! := by
    intro i hi
    have := (List.forall₂_iff_get.mp each).2 i (by simp; omega) hi
    simpa using this
  have heightValues : heights.map (·.value) = c.tableLogHeights :=
    List.ext_getElem (by rw [List.length_map, heightsLength, cLength]) fun i h₁ h₂ => by
      rw [List.getElem_map, (heightAt i (by simpa using h₁)).2.1, getElem!_pos c.tableLogHeights i h₂]
  have heightsReads (w) (aw : Agrees w s₄) : List.Forall₂ (OneHotReads w) heights c.tableLogHeights := by
    rw [List.forall₂_iff_get]
    refine ⟨by rw [heightsLength, cLength], fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem]
    rw [← getElem!_pos c.tableLogHeights i h₂]
    exact (heightAt i h₁).2.2 w (k₄.agrees aw)
  have heightBounds : ∀ o ∈ heights, OneHotBound o s₄ := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    exact (heightAt i hi).1.grow k₄.size
  obtain ⟨h₅, k₅, stBound, stackLow, stackHigh, stReads⟩ :=
    Stacking.new_hints h₄ stackWindow pushLength (range_layout_pull hr)
    (mBound.grow (k₂.trans (k₃.trans k₄)).size) heightBounds heightsLength.ge mValue heightValues
    (fun w aw => mReads w ((k₂.trans (k₃.trans k₄)).agrees aw)) heightsReads fitsStack stRun
  obtain ⟨ladder, s₆, ladderRun, run⟩ := bind_some run
  have k₃₅ := k₃.trans (k₄.trans k₅)
  have rateReads (w) (aw : Agrees w s₅) : OneHotReads w rate rate.value := ρValue ▸ ρReads w (k₃₅.agrees aw)
  obtain ⟨k₆, levels⟩ := ladderOf_heightsKept h₅ stBound.1 (ρBound.grow k₃₅.size)
    (fun w aw => (stReads w aw).1) rateReads ladderRun
  obtain ⟨-, -, -, -, -, -, rateFloor, rateLow, rateHigh, rateTop, -⟩ := class_window hr has cLength
  obtain ⟨t', values, -, ladderReads⟩ := Sim.honest (ladderOf_sim _ _ _) ladderRun
    (ladderOf_ladderReplay.replay (clearBuilder_allocated h₅) (clearBuilder_honest h₅) stBound.1
      (ρBound.grow k₃₅.size) stBound.2.1 (fun w aw => (stReads w aw).1) rateReads (fun w aw => (stReads w aw).2)
      fun k' kLow kHigh ρ' ρLow' ρHigh' => ladder_admissible
        ⟨by omega, by omega, by unfold OneHot.high at ρHigh'; omega, by unfold OneHot.high at ρHigh'; omega⟩)
  cases run
  intro w aw
  obtain ⟨stackReads, lanesReads⟩ := stReads w (k₆.agrees aw)
  have rate₆ := rateReads w (k₆.agrees aw)
  obtain ⟨-, -, -, stock⟩ := ladderReads w (agrees_of_values values aw)
  obtain ⟨levels', hl, at', reads⟩ := stock _ _ stackReads rate₆
  exact ⟨stackReads, rate₆, lanesReads, levels w aw, levels', hl, at', reads⟩

end VerifierCircuit.Proof
