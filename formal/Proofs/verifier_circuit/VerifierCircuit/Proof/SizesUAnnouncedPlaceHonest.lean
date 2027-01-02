module

public import VerifierCircuit.Proof.SizesUAnnouncedPlaceValues
public import VerifierCircuit.Proof.SizesUAnnouncedPlaceSim
public import VerifierCircuit.Proof.PoolEmptyBase
import VerifierCircuit.Proof.SizesUAnnounced
import VerifierCircuit.Proof.SizesUAnnouncedRecords
import VerifierCircuit.Proof.SizesUAnnouncedReplay
import Batteries.Control.Lemmas

/-! # The honest values of the stacking of each run of the size gadget

Each run of `Universal.readAnnounced` from an allocated builder reads its stacking honestly at each assignment that
agrees with its end (`readAnnouncedU_stackingHonest`), whatever the hints. The one-hots and the stacking compute their
cells from the values of the class that the run chooses, so the run of each of them from the cleared builder
(`clearBuilder`), which is honest, has the same result and the same values (`Sim`). The honest replays at the cleared
builders read them, and a later builder keeps these values (`valuesKept`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout gpow tables)

/-- The values of the cells before a step stay, and an allocated builder stays allocated. -/
@[instance_reducible] private def keptAllocated : BuilderInvariant where
  rel s t := Keeps s t ∧ (Allocated s → Allocated t)
  refl s := ⟨Keeps.refl s, id⟩
  trans h k := ⟨h.1.trans k.1, k.2 ∘ h.2⟩
  free {s t v i} run := ⟨valuesKept.free run, fun hs => by
    obtain ⟨_, _, run', ht, -⟩ := free_replay hs v
    rw [run] at run'
    cases run'
    exact ht⟩
  constant {s t v i} run := ⟨valuesKept.constant run, fun hs => by
    obtain ⟨_, _, run', ht, -⟩ := constant_replay hs v
    rw [run] at run'
    cases run'
    exact ht⟩
  join {s t x y} run := ⟨valuesKept.join run, fun hs => by
    cases run
    exact ⟨by simp [hs.size], hs.base, hs.zero, hs.one, hs.pin⟩⟩
  gate g prior bounded fresh := ⟨valuesKept.gate g prior.1 bounded fresh, fun hs =>
    let ht := prior.2 hs; ⟨ht.size, ht.base, ht.zero, ht.one, ht.pin⟩⟩

attribute [local instance] keptAllocated

/-- An assignment agrees with builders of the same values alike. -/
private theorem agrees_values {s t : Builder} (h : s.values = t.values) {w : Word → UInt64} (hw : Agrees w t) :
    Agrees w s := by
  intro i hi
  rw [h] at hi ⊢
  exact hw i hi

/-- A run of `OneHot.new` from an allocated builder reads its value at each assignment that agrees with its end. -/
private theorem oneHot_reads {low high value : Nat} {s t : Builder} {o : OneHot} (hs : Allocated s)
    (run : (OneHot.new low high value).run s = some (o, t)) :
    OneHotBound o t ∧ ∀ w, Agrees w t → OneHotReads w o value := by
  obtain ⟨lowV, valueHigh, -, -, -⟩ := OneHot.new_bounds run
  obtain ⟨t', clearRun, same⟩ := Sim.run (OneHot.new_sim low high value) run
  obtain ⟨o', t'', replayRun, -, -, -, -, -, -, bound, reads⟩ :=
    oneHot_new_replay (clearBuilder_allocated hs) (clearBuilder_honest hs) lowV valueHigh
  rw [clearRun, Option.some.injEq, Prod.mk.injEq] at replayRun
  obtain ⟨rfl, rfl⟩ := replayRun
  exact ⟨bound.grow (congrArg Array.size same).le, fun w hw => reads w (agrees_values same hw)⟩

/-- The one-hots, the class and the parts of the stacking `st` of a run of the size gadget that ends at `b`. The
one-hots span the range and hold the values of a class `c` of the range with a stock layout within the capacity. Each
assignment that agrees with `b` reads the stacking as `Placements.new` needs and the power of each column block as
`x^index`. -/
structure AnnouncedStacking (r : Range) (code : List K) (l : Layout) (st : Stacking) (b : Builder) : Prop where
  parts : ∃ (memory : OneHot) (heights : List OneHot) (c : Shape), StackingParts memory heights l st ∧
    memory.low = r.low.logMemory ∧ memory.high = r.high.logMemory ∧ memory.value = c.logMemory ∧
    memory.entries ≠ [] ∧ heights.map (·.low) = r.low.tableLogHeights ∧
    heights.map (·.high) = r.high.tableLogHeights ∧ heights.map (·.value) = c.tableLogHeights ∧
    (∀ o ∈ heights, o.entries ≠ []) ∧ r.has c = true ∧ ∃ lc, c.layout code = some lc ∧ lc.stackLog ≤ r.capacity
  values : ∀ w, Agrees w b → StackingHonest w st ∧
    ∀ (c : Nat) (block : Block), st.columns[c]? = some (some block) → eval w block.power = gpow block.index

/-- Each run of the size gadget from an allocated builder has the facts of `AnnouncedStacking`, whatever the hints. -/
theorem readAnnouncedU_stacking {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s b : Builder} {t u : Transcript} {counts : Counts} {rows : List (List Val)} (hs : Allocated s) (ht : Ready t s)
    (run : ((Universal.readAnnounced l r).run t).run s = some (((counts, rows), u), b)) :
    AnnouncedStacking r code l counts.stacking b := by
  have lowsOf : HeightsOf r counts.heights := (readAnnouncedU_heights l r).run run
  have tops : TopsOf r counts.heights := (readAnnouncedU_tops l r).run run
  -- The announced scalars and the class.
  obtain ⟨⟨vs, y⟩, b₁, read, hb₁, -, ry, -, -⟩ := Stage.mapList_length (List.range (2 + tables.length)) hs ht
    (f := fun _ => Transcript.nextScalar) (fun _ _ _ _ hb _ hu => nextScalar_stage hb hu)
  change ((Transcript.nextScalars (2 + tables.length)).run t).run s = some ((vs, y), b₁) at read
  rw [readAnnouncedU_form, StateT.run_bind] at run
  obtain ⟨⟨⟨vs', y'⟩, b'⟩, read', run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans read'))
  dsimp only at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨⟨c, z⟩, d⟩, chosen, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hd, -, -⟩ := chooseClass_run chosen
  subst d
  obtain ⟨c', z', d', chosen', -, -, -, classOf⟩ := chooseClass_records hb₁ ry r vs l.bytecode
  obtain ⟨⟨rfl, -⟩, -⟩ := Prod.mk.inj (Option.some.inj (chosen.symm.trans chosen'))
  rw [layout_bytecode hr] at classOf
  obtain ⟨has, lc, fixed, fitsCap⟩ : r.has c = true ∧ ∃ lc, c.layout code = some lc ∧ lc.stackLog ≤ r.capacity := by
    rcases classOf with rfl | ok
    · obtain ⟨has, low, -⟩ := range_layout_facts hr
      exact ⟨has, low⟩
    · exact ok
  change ((sizesOf l r vs c >>= fun x => pure (x, z)).run b₁) = _ at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨x, e⟩, sized, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  -- The facts of the class.
  have cLength : c.tableLogHeights.length = tables.length := (fixed_rows_valid fixed).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, window⟩ := class_window hr has cLength
  obtain ⟨stackWindow, pushLength, -⟩ := range_layout_window hr
  obtain ⟨stackLog, fitsStack⟩ := class_stack hr has fixed fitsCap
  obtain ⟨lc', layout', bytecode, -⟩ := class_layout hr has cLength (stackLog ▸ fitsCap)
  obtain rfl : lc' = lc := Option.some.inj (layout'.symm.trans fixed)
  obtain ⟨built, sameHeights, -, -⟩ := fixed_facts fixed
  -- The parts of `sizesOf`.
  unfold sizesOf at sized
  obtain ⟨memory, b₃, hMemory, sized⟩ := run_bind sized
  obtain ⟨rate, b₄, hRate, sized⟩ := run_bind sized
  obtain ⟨heights, b₅, hHeights, sized⟩ := run_bind sized
  obtain ⟨rows', b₆, hRows, sized⟩ := run_bind sized
  obtain ⟨counts', b₇', hCounts, sized⟩ := run_bind sized
  cases sized
  rw [counts_form] at hCounts
  obtain ⟨st, b₇, hStacking, hCounts⟩ := run_bind hCounts
  obtain ⟨ladder, b₈, hLadder, hCounts⟩ := run_bind hCounts
  cases hCounts
  unfold announcedSize at hMemory
  obtain ⟨memory', bm, hMemoryNew, hMemory⟩ := run_bind hMemory
  obtain ⟨sel, bsel, hSel, hMemory⟩ := run_bind hMemory
  obtain ⟨_, b₃', hAssert, hMemory⟩ := run_bind hMemory
  cases hMemory
  -- The builders keep the values of the earlier ones.
  have keepSel := (show KeepsPorts _ from OneHot.select_ports _ _).eq hSel
  have keepAssert := (show KeepsPorts _ from KeepsPorts.assertEq _ _).eq hAssert
  have ratePorts : PortsKept (announcedSize r.low.logInvRate r.high.logInvRate
    c.logInvRate vs[1 + tables.length]!) := by
    unfold announcedSize
    repeat
      first | monad_port | with_reducible apply OneHot.new_ports | with_reducible apply OneHot.select_ports | port_step
  have keepRate := (show KeepsPorts _ from ratePorts).eq hRate
  have keepHeights := (show KeepsPorts _ from keepPorts_list _ fun _ => OneHot.new_ports _ _ _).eq hHeights
  have keepRows := (show KeepsPorts _ from keepPorts_list (m := Build) _ fun x => by
    obtain ⟨_, _, _⟩ := x
    exact rowCountU_ports _ _ _).eq hRows
  have ladderPorts : PortsKept (ladderOf st.stack rate st.lanes) := by
    unfold ladderOf
    repeat first | monad_port | with_reducible apply Whir.Ladder.new_ports | port_step
  have keepLadder := (show KeepsPorts _ from ladderPorts).eq hLadder
  have keepMemory := (show KeepsPorts _ from OneHot.new_ports _ _ _).eq hMemoryNew
  have hbm : Allocated bm := keepMemory.2 hb₁
  have hb₄ : Allocated b₄ := keepRate.2 (keepAssert.2 (keepSel.2 hbm))
  have hb₆ : Allocated b₆ := keepRows.2 (keepHeights.2 hb₄)
  have keepStart : Keeps bm b₆ :=
    keepSel.1.trans (keepAssert.1.trans (keepRate.1.trans (keepHeights.1.trans keepRows.1)))
  -- The memory one-hot.
  obtain ⟨-, memoryHigh', -, memoryValue, -⟩ := OneHot.new_bounds hMemoryNew
  obtain ⟨memoryBound, memoryReads⟩ := oneHot_reads hb₁ hMemoryNew
  -- The height one-hots.
  obtain ⟨tH, clearHeights, sameHeightsValues⟩ :=
    Sim.run (Sim.mapM fun _ => OneHot.new_sim _ _ _) hHeights
  obtain ⟨heights', tH', replayHeights, -, -, -, -, each⟩ := HonestBuild.mapMReads _
    (fun (i : Nat) (o : OneHot) (u : Builder) => OneHotBound o u ∧
      (∀ w, Agrees w u → OneHotReads w o c.tableLogHeights[i]!) ∧ o.value = c.tableLogHeights[i]!)
    (fun h g back => ⟨h.1.grow g, fun w aw => h.2.1 w (back w aw), h.2.2⟩) _ (clearBuilder_allocated hb₄)
    (clearBuilder_honest hb₄) fun i hi u hu wu _ => by
      have bounds := window i (List.mem_range.mp hi)
      obtain ⟨o, v, oneRun, hv, wv, uv, back, -, -, hb, hro⟩ := oneHot_new_replay hu wu bounds.2.1 bounds.2.2.1
      exact ⟨o, v, oneRun, hv, wv, uv, back, hb, hro, (OneHot.new_bounds oneRun).2.2.2.1⟩
  rw [clearHeights, Option.some.injEq, Prod.mk.injEq] at replayHeights
  obtain ⟨rfl, rfl⟩ := replayHeights
  obtain ⟨heightsLength, heightAt⟩ : heights.length = tables.length ∧ ∀ i (hi : i < heights.length),
      OneHotBound heights[i] tH ∧ (∀ w, Agrees w tH → OneHotReads w heights[i] c.tableLogHeights[i]!) ∧
        heights[i].value = c.tableLogHeights[i]! := by
    obtain ⟨len', at'⟩ := List.forall₂_iff_get.mp each
    simp only [List.length_range] at len'
    refine ⟨len'.symm, fun i hi => ?_⟩
    simpa using at' i (by simp; omega) hi
  have heightsReads (w) (aw : Agrees w tH) : List.Forall₂ (OneHotReads w) heights c.tableLogHeights := by
    rw [List.forall₂_iff_get]
    refine ⟨by rw [heightsLength, cLength], fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem]
    rw [← getElem!_pos c.tableLogHeights i h₂]
    exact (heightAt i h₁).2.1 w aw
  have heightValues : heights.map (·.value) = c.tableLogHeights :=
    List.ext_getElem (by rw [List.length_map, heightsLength, cLength]) fun i h₁ h₂ => by
      rw [List.getElem_map, (heightAt i (by simpa using h₁)).2.2, getElem!_pos c.tableLogHeights i h₂]
  have sizeH : tH.values.size ≤ b₆.values.size := by
    rw [sameHeightsValues]
    exact keepRows.1.size
  have heightBounds : ∀ o ∈ heights, OneHotBound o (clearBuilder b₆) := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    exact (heightAt i hi).1.grow sizeH
  -- The stacking, from the cleared builder.
  obtain ⟨t₇, clearStacking, same₇⟩ := Sim.run (Stacking.new_sim _ _ _) hStacking
  have values := stacking_honest (clearBuilder_allocated hb₆) (clearBuilder_honest hb₆) stackWindow pushLength
    (range_layout_pull hr) (memoryBound.grow keepStart.size) heightBounds heightsLength.ge memoryValue heightValues
    (fun w hw => memoryReads w (keepStart.agrees (agrees_values (clearBuilder_values b₆).symm hw)))
    (fun w hw => heightsReads w (agrees_values sameHeightsValues
      (keepRows.1.agrees (agrees_values (clearBuilder_values b₆).symm hw))))
    fitsStack built bytecode sameHeights clearStacking
  -- The ranges of the one-hots.
  obtain ⟨lowLength, highLength, -, -⟩ := range_window hr
  dsimp only at lowsOf tops
  have lows : heights.map (·.low) = r.low.tableLogHeights := by
    apply List.ext_getElem (by simp [heightsLength, lowLength])
    intro i h₁ h₂
    have := lowsOf.get (by simpa [heightsLength] using h₁) (by simpa using h₁)
    simp only [List.get_eq_getElem, List.getElem_range] at this
    rw [List.getElem_map, this.1, getElem!_pos _ i h₂]
  have highs : heights.map (·.high) = r.high.tableLogHeights := by
    apply List.ext_getElem (by simp [heightsLength, highLength])
    intro i h₁ h₂
    have := tops.get (by simpa [heightsLength] using h₁) (by simpa using h₁)
    simp only [List.get_eq_getElem, List.getElem_range] at this
    rw [List.getElem_map, this.2, getElem!_pos _ i h₂]
  have entries : ∀ o ∈ heights, o.entries ≠ [] := fun o mem => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have := tops.get (by simpa [heightsLength] using hi) (by simpa using hi)
    simp only [List.get_eq_getElem, List.getElem_range] at this
    exact List.ne_nil_of_length_pos this.1
  obtain ⟨lowV, valueHigh, memoryLow, -, memoryLength⟩ := OneHot.new_bounds hMemoryNew
  have parts := stacking_parts hb₆ (memoryBound.grow keepStart.size) (fun o ho => heightBounds o ho) hStacking
  exact ⟨⟨memory, heights, c, parts, memoryLow, by simp only [OneHot.high]; omega, memoryValue,
    List.ne_nil_of_length_pos (by omega), lows, highs, heightValues, entries, has, _, fixed, fitsCap⟩,
    fun w hw => values w (agrees_values same₇ (keepLadder.1.agrees hw))⟩

/-- Each run of the size gadget from an allocated builder reads its stacking as `Placements.new` needs at each
assignment that agrees with its end, whatever the hints. -/
theorem readAnnouncedU_stackingHonest {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s b : Builder} {t u : Transcript} {counts : Counts} {rows : List (List Val)} (hs : Allocated s) (ht : Ready t s)
    (run : ((Universal.readAnnounced l r).run t).run s = some (((counts, rows), u), b)) :
    ∀ w, Agrees w b → StackingHonest w counts.stacking :=
  fun w hw => ((readAnnouncedU_stacking hr hs ht run).values w hw).1

end VerifierCircuit.Proof
