module

public import VerifierCircuit.Proof.SizesUAnnouncedReplay
public import VerifierCircuit.Proof.SizesUBlocks
public import VerifierCircuit.Proof.WalkOffsets
import VerifierCircuit.Proof.SizesUStackReplay
import Mathlib.Data.List.ReduceOption

/-! # The honest size gadget with the hints and the blocks of the stacking

The honest run of the size gadget `Universal.readAnnounced` of `readAnnouncedU_replay` also writes the stack log, the
rate and the level-0 lanes of the class as the values of their one-hots, and each assignment that agrees with its end
reads the blocks of the stacking as the stock placements of the layout of the class (`readAnnouncedU_honest`,
`fitsU_honest_sizes`). The value of the stack log and of the lanes comes from the honest run of `Stacking.new`
(`stacking_values_replay`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables tableLogFloors announcedLayoutAndRate)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Spec.VerifierCircuit.Universal (Range)

/-- The one-hot of each run of `logSize` holds the log of the value of its total. -/
theorem logSize_value (total : Universal.Total) (floor : Nat) :
    BuildReturns (Universal.logSize total floor) (fun p => p.1.value = max floor (log2Ceil total.value)) := by
  unfold Universal.logSize
  dsimp only
  refine BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun ⟨_, _⟩ =>
    BuildReturns.skip _ fun _ => ⟨fun {s b} {x} run => ?_⟩
  obtain ⟨⟨entries, c⟩, _, rest⟩ := Option.bind_eq_some_iff.mp run
  cases rest
  rfl

/-- The one-hot of each run of `Universal.lanes` holds the level-0 lanes of the value of its total. -/
theorem lanes_value (stack : OneHot) (bits : List Val) (total : Universal.Total) :
    BuildReturns (Universal.lanes stack bits total) (fun o => o.value =
      LeanVM.Protocol.Verifier.committedLanes total.value
        (max LeanVM.Parameters.Whir.minLogStack (log2Ceil total.value))) := by
  unfold Universal.lanes
  dsimp only
  refine BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => ?_
  split
  · exact ⟨fun run => (OneHot.new_bounds run).2.2.2.1⟩
  · exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
      BuildReturns.pure rfl

/-- Two honest runs of one step from one builder are one run. -/
private theorem HonestBuild.both {α : Type} {s : Builder} {f : Build α} {B C : α → Builder → Prop}
    (hb : HonestBuild s f B) (hc : HonestBuild s f C) : HonestBuild s f (fun a t => B a t ∧ C a t) := by
  obtain ⟨a, t, run, ht, wt, st, ag, b⟩ := hb
  obtain ⟨a', t', run', -, -, -, -, c⟩ := hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans run'))
  exact ⟨a, t, run, ht, wt, st, ag, b, c⟩

/-- At the hints of a class with the memory log `m` and the heights `hs'`, the honest run of `Stacking.new` writes the
stack log and the level-0 lanes of the stack total as the values of their one-hots. The run is that of
`stacking_replay`. -/
theorem stacking_values_replay {s : Builder} (hs : Allocated s) (honest : Honest s) {memory : OneHot}
    {heights : List OneHot} {l : Layout}
    (window : LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (push : l.push.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)
    (pull : l.pull.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.pull.length)).sum)
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s)
    (heightCount : LeanVM.Protocol.Verifier.tables.length ≤ heights.length) {m : Nat} {hs' : List Nat}
    (memoryValue : memory.value = m) (heightValues : heights.map (·.value) = hs')
    (memoryReads : ∀ w, Agrees w s → OneHotReads w memory m)
    (heightsReads : ∀ w, Agrees w s → List.Forall₂ (OneHotReads w) heights hs')
    (fits : stackTotal l.logBytecode m hs' ≤ 2 ^ l.stackLog) :
    HonestBuild s (Universal.Stacking.new memory heights l) (fun st _ =>
      st.stack.value = max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode m hs')) ∧
      st.lanes.value = LeanVM.Protocol.Verifier.committedLanes (stackTotal l.logBytecode m hs')
        (max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode m hs')))) := by
  have lt := pushTotal_lt l.logBytecode m hs'
  have pushPositive : 1 ≤ pushTotal l.logBytecode m hs' := by
    rw [pushTotal_value]
    simp only [Nat.add_assoc]
    exact Nat.le_add_right _ _
  have capacity : 2 ^ l.stackLog ≤ 2 ^ LeanVM.Parameters.Whir.maxLogStack := Nat.pow_le_pow_right (by omega) window.2
  have capped (high : Nat) : log2Ceil (min high (2 ^ l.stackLog)) ≤ l.stackLog :=
    (log2Ceil_le _ _).mpr (Nat.min_le_right _ _)
  have small : l.stackLog ≤ 63 := window.2.trans (by decide)
  unfold Universal.Stacking.new
  dsimp only
  refine HonestBuild.guard (push_eq_pull _ push pull) ?_
  have inside := sources_inside l.logBytecode
  obtain ⟨order, t1, run1, ht1, wt1, st1, ag1, hob1, ⟨contains1, _⟩, values1, reads1⟩ :=
    order_new_replay hs honest hm hh _ m hs' memoryReads heightsReads fun source mem big => by
      have := inside source (List.contains_iff_mem.mp (Std.TreeSet.mem_ofList.mp mem))
      omega
  refine bind_run run1 ht1 wt1 st1 ag1 ?_
  have inOrder : ∀ k ∈ (Universal.columnKappaSources l.logBytecode).reduceOption ++
      Universal.blockKappaSources l.logBytecode, k ∈ order.kappas :=
    fun k hk => contains1 k (Std.TreeSet.mem_ofList.mpr (List.contains_iff_mem.mpr hk))
  rw [memoryValue, heightValues] at values1
  simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  obtain ⟨r1, o1, t2, run2, ht2, wt2, st2, ag2, hk2, hob2, ⟨kappas2, bounds2, power2, sizes2, found2, low2, -⟩,
      ⟨sizesV2, foundV2, value2⟩, reads2⟩ :=
    layOut_replay ht1 wt1 (Universal.columnKappaSources l.logBytecode).reduceOption hob1 (kappaValue m hs') reads1
      fun k hk => inOrder k (List.mem_append_left _ hk)
  refine bind_run run2 ht2 wt2 st2 ag2 ?_
  obtain ⟨r2, o2, t3, run3, ht3, wt3, st3, ag3, hk3, hob3, ⟨-, -, power3, -⟩, ⟨sizesV3, foundV3, value3⟩, reads3⟩ :=
    layOut_replay ht2 wt2 (List.splitAt (4 + l.push.length) (Universal.blockKappaSources l.logBytecode)).1 hob2
      (kappaValue m hs') (fun w hw => (reads2 w hw).1) fun k hk => by
        rw [hk2]
        simp only [List.splitAt_eq] at hk
        exact inOrder k (List.mem_append_right _ (List.mem_of_mem_take hk))
  refine bind_run run3 ht3 wt3 st3 ag3 ?_
  obtain ⟨r3, o3, t4, run4, ht4, wt4, st4, ag4, -⟩ :=
    layOut_replay ht3 wt3 (List.splitAt (4 + l.pull.length)
        (List.splitAt (4 + l.push.length) (Universal.blockKappaSources l.logBytecode)).2).2 hob3
      (kappaValue m hs') (fun w hw => (reads3 w hw).1) fun k hk => by
        rw [hk3, hk2]
        simp only [List.splitAt_eq] at hk
        exact inOrder k (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_drop hk)))
  refine bind_run run4 ht4 wt4 st4 ag4 ?_
  -- The stack log and the lanes of the stack total.
  have stackValue : r1.2.value = stackTotal l.logBytecode m hs' := value2.trans (total_value values1 foundV2)
  obtain ⟨-, stackLow, stackHigh, -⟩ := reads2 _ fun _ _ => rfl
  have stackCap : stackTotal l.logBytecode m hs' ≤ min r1.2.high (2 ^ l.stackLog) := le_min stackHigh fits
  obtain ⟨stack, bits, t5, run5, ht5, wt5, st5, ag5, hstack, hbits, stackLowEq, stackHighEq, bitsLength,
      stackReads⟩ :=
    logSize_replay ht4 wt4 (total := ⟨r1.2.power, r1.2.value, r1.2.low, min r1.2.high (2 ^ l.stackLog)⟩)
      (valBound_grow power2 (st3.trans st4)) LeanVM.Parameters.Whir.minLogStack (stackTotal l.logBytecode m hs')
      (fun w hw => (reads2 w (ag3 w (ag4 w hw))).2.2.2) stackValue stackLow (by omega)
      (stackCap.trans (((log2Ceil_le _ _).mp le_rfl).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
      (Nat.max_le.mpr ⟨by decide, (capped _).trans small⟩)
  refine bind_run run5 ht5 wt5 st5 ag5 ?_
  have stacked : (2 + LeanVM.Protocol.Verifier.opKeccak, LeanVM.Protocol.Verifier.qkeccakSlotBits) ∈
      (Universal.columnKappaSources l.logBytecode).reduceOption :=
    List.reduceOption_mem_iff.mpr (List.mem_of_getElem? (qkeccak_source _))
  have lowPositive : 1 ≤ r1.2.low := low2 ▸ one_le_sum _ fun e => by
    subst e
    cases List.forall₂_nil_right_iff.mp found2 ▸ stacked
  obtain ⟨lanes, t6, run6, ht6, wt6, st6, ag6, -⟩ :=
    lanes_replay ht5 wt5 ⟨r1.2.power, r1.2.value, r1.2.low, min r1.2.high (2 ^ l.stackLog)⟩ hstack hbits
      (stackTotal l.logBytecode m hs') stackValue stackLow stackCap lowPositive
      ((Nat.min_le_right _ _).trans capacity) stackHighEq.le (fun w hw => (stackReads w hw).1)
      (fun w hw => (stackReads w hw).2)
  refine bind_run run6 ht6 wt6 st6 ag6 ?_
  -- The depth of the push total.
  have pushSum : ((List.splitAt (4 + l.push.length) (Universal.blockKappaSources l.logBytecode)).1.map
      fun k => 2 ^ kappaValue m hs' k).sum = pushTotal l.logBytecode m hs' := by
    rw [List.splitAt_eq, push]
    rfl
  have pushValue : r2.2.value = pushTotal l.logBytecode m hs' :=
    value3.trans ((total_value (fun source kappa e => values1 source kappa (hk2 ▸ e)) foundV3).trans pushSum)
  obtain ⟨-, pushLow, pushHigh, -⟩ := reads3 _ fun _ _ => rfl
  rw [pushSum] at pushLow pushHigh
  have pushCap : pushTotal l.logBytecode m hs' ≤ min r2.2.high (2 ^ l.stackLog) :=
    le_min pushHigh (lt.le.trans fits)
  obtain ⟨depth, depthBits, t7, run7, ht7, wt7, st7, ag7, -⟩ :=
    logSize_replay ht6 wt6 (total := ⟨r2.2.power, r2.2.value, r2.2.low, min r2.2.high (2 ^ l.stackLog)⟩)
      (valBound_grow power3 (by omega)) 0 (pushTotal l.logBytecode m hs')
      (fun w hw => pushSum ▸ (reads3 w (ag4 w (ag5 w (ag6 w hw)))).2.2.2) pushValue pushLow pushPositive
      (pushCap.trans (((log2Ceil_le _ _).mp le_rfl).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
      (Nat.max_le.mpr ⟨Nat.zero_le _, (capped _).trans small⟩)
  refine bind_run run7 ht7 wt7 st7 ag7 ?_
  -- The block of each column.
  obtain ⟨columns, rest, run8, placed⟩ := next_run (Universal.columnKappaSources l.logBytecode) r1.1
    (by rw [← kappas2, List.length_map])
  refine HonestBuild.option (x := columns) (congrArg (Option.map Prod.fst) run8) ?_
  obtain ⟨qkeccak, qkeccakMem, qkeccakAt⟩ := placed LeanVM.Protocol.Verifier.qkeccak _ (qkeccak_source _)
  refine HonestBuild.option (x := qkeccak) (by rw [qkeccakAt]; rfl) ?_
  have heightAt : LeanVM.Protocol.Verifier.opKeccak < heights.length := (by decide : LeanVM.Protocol.Verifier.opKeccak
                                                                             < 6).trans_le
    ((by decide : 6 = LeanVM.Protocol.Verifier.tables.length) ▸ heightCount)
  refine HonestBuild.option (List.getElem?_eq_getElem heightAt) ?_
  have heightBound : OneHotBound heights[LeanVM.Protocol.Verifier.opKeccak] t7 :=
    (hh _ (List.getElem_mem heightAt)).grow (by omega)
  have heightFull : 0 < heights[LeanVM.Protocol.Verifier.opKeccak].entries.length := by
    obtain ⟨v, _, r⟩ := forall₂_mem (heightsReads _ fun _ _ => rfl).flip (List.getElem_mem heightAt)
    have := r.2.1
    omega
  have qkeccakBound : ValBound qkeccak.power t7 := valBound_grow (bounds2 _ qkeccakMem) (by omega)
  refine (HonestBuild.mapM _ (fun _ _ => True) (fun _ _ => trivial) _ ht7 wt7 fun x _ u hu wu su => ?_).bind
    fun _ v hv wv _ _ _ => HonestBuild.pure hv wv ⟨?_, ?_⟩
  · split
    · exact HonestBuild.pure hu wu trivial
    · cases LeanVM.Protocol.Verifier.keccakSlot x.2 with
      | none => exact HonestBuild.pure hu wu trivial
      | some slot =>
        simp only [Option.mapM, map_eq_pure_bind, bind_assoc, pure_bind]
        refine (HonestBuild.ofReplay wu (oneHot_select_replay hu _ _ (heightBound.grow su) (fun c hc => ?_) ?_
          ?_)).bind fun select u1 hu1 wu1 su1 _ hselect => ?_
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
          exact constant_bound _ u
        · simp only [List.length_map, List.length_range', OneHot.high]
          omega
        · refine List.ne_nil_of_length_pos ?_
          simp only [List.length_map, List.length_range', OneHot.high]
          omega
        exact (HonestBuild.ofReplay wu1 (mul_replay hu1 _ _ (valBound_grow qkeccakBound (by omega)) hselect)).bind
          fun _ u2 hu2 wu2 _ _ _ => HonestBuild.pure hu2 wu2 trivial
  · exact ((logSize_value _ _).run run5).trans (by dsimp only; rw [stackValue])
  · exact ((lanes_value _ _ _).run run6).trans (by dsimp only; rw [stackValue])

/-- The Build part of the size gadget after the class is chosen, as `sizes_replay`, with the values of the stack log,
the rate and the lanes, and the blocks of the stacking at the layout `withRows lc ns`. -/
theorem sizesHonest_replay {Bound : Universal.Whir.Ladder → Builder → Prop}
    {Reads : (Word → UInt64) → OneHot → OneHot → OneHot → Universal.Whir.Ladder → Prop}
    (ladder : LadderReplay Bound Reads) {r : Range}
    {code : List K} {l : Layout} (hr : r.layout code = some l) {s : Builder} (hs : Allocated s) (honest : Honest s)
    {c : Shape} {lc : Layout} (has : r.has c = true) (fixed : c.layout code = some lc) (fits : lc.stackLog ≤ r.capacity)
    {ns : List Nat} (len : ns.length = tables.length) (classes : rowHeights ns = c.tableLogHeights)
    {announced : List Val} (ha : ListBound announced s)
    (values : ∀ w, Agrees w s → announced.map (eval w) =
      eOfNat c.logMemory :: (ns.map eOfNat ++ [eOfNat c.logInvRate])) :
    HonestBuild s (sizesOf l r announced c) (fun x t => CountsBound x.1 t ∧ Bound x.1.ladder t ∧
      (∀ row ∈ x.2, ListBound row t) ∧ x.1.stacking.stack.value = lc.stackLog ∧ x.1.rate.value = c.logInvRate ∧
      x.1.stacking.lanes.value = lc.stackLanes ∧ ∀ w, Agrees w t → CountsRead w x.1 c lc ∧
        StackingBlocks w (kappaValue c.logMemory c.tableLogHeights) x.1.stacking (withRows lc ns) ∧
        Reads w x.1.stacking.stack x.1.rate x.1.stacking.lanes x.1.ladder ∧
        x.2.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) x.1.heights ns) := by
  have length : announced.length = 2 + tables.length := by
    have := congrArg List.length (values _ fun _ _ => rfl)
    simp only [List.length_map, List.length_cons, List.length_append, List.length_nil, len] at this
    omega
  obtain ⟨mem, counts, rate, rfl, nc⟩ := size_fields _ length
  obtain ⟨atMemory, atRate, atCounts⟩ := announced_parts mem rate counts nc
  have decoded (w) (aw : Agrees w s) : eval w mem = eOfNat c.logMemory ∧ counts.map (eval w) = ns.map eOfNat ∧
      eval w rate = eOfNat c.logInvRate := by
    obtain ⟨first, tail⟩ := List.cons_eq_cons.mp (values w aw)
    rw [List.map_append] at tail
    exact ⟨first, List.append_inj_left' tail (by simp),
      (List.cons_eq_cons.mp (List.append_inj_right' tail (by simp))).1⟩
  have cLength : c.tableLogHeights.length = tables.length := (fixed_rows_valid fixed).2.1
  obtain ⟨_, highLength, _, memoryLow, memoryHigh, _, rateFloor, rateLow, rateHigh, rateTop, window⟩ :=
    class_window hr has cLength
  obtain ⟨stackWindow, pushLength, -⟩ := range_layout_window hr
  obtain ⟨stackLog, fitsStack⟩ := class_stack hr has fixed fits
  unfold sizesOf
  rw [atMemory, atRate, atCounts]
  refine (announcedSize_replay hs honest memoryLow memoryHigh (ha mem (by simp))
    fun w aw => (decoded w aw).1).withRun.bind fun memory s₁ hs₁ w₁ ss₁ b₁ ⟨⟨_, _, mBound, mReads⟩, mRun⟩ => ?_
  refine (announcedSize_replay hs₁ w₁ rateLow rateHigh (valBound_grow (ha rate (by simp)) ss₁)
    fun w aw => (decoded w (b₁ w aw)).2.2).withRun.bind
    fun rateHot s₂ hs₂ w₂ ss₂ b₂ ⟨⟨ρLow, ρLength, ρBound, ρReads⟩, ρRun⟩ => ?_
  refine (HonestBuild.mapMReads _ (fun t o u => o.low = r.low.tableLogHeights[t]! ∧
      o.entries.length = r.high.tableLogHeights[t]! - r.low.tableLogHeights[t]! + 1 ∧ OneHotBound o u ∧
      (∀ w, Agrees w u → OneHotReads w o c.tableLogHeights[t]!) ∧ o.value = c.tableLogHeights[t]!)
    (fun ⟨a, b, bo, rd, va⟩ g back => ⟨a, b, bo.grow g, fun w aw => rd w (back w aw), va⟩) _ hs₂ w₂
    fun t ht u hu wu _ => ?_).bind fun heights s₃ hs₃ w₃ ss₃ b₃ hh => ?_
  · have bounds := window t (List.mem_range.mp ht)
    obtain ⟨o, v, run, hv, wv, uv, back, hl, hn, hb, hro⟩ := oneHot_new_replay hu wu bounds.2.1 bounds.2.2.1
    exact ⟨o, v, run, hv, wv, uv, back, hl, hn, hb, hro, new_value run⟩
  obtain ⟨heightsLength, heightAt⟩ : heights.length = tables.length ∧ ∀ i (hi : i < heights.length),
      heights[i].low = r.low.tableLogHeights[i]! ∧ heights[i].high = r.high.tableLogHeights[i]! ∧
        OneHotBound heights[i] s₃ ∧ (∀ w, Agrees w s₃ → OneHotReads w heights[i] c.tableLogHeights[i]!) ∧
        heights[i].value = c.tableLogHeights[i]! := by
    obtain ⟨len', each⟩ := List.forall₂_iff_get.mp hh
    simp only [List.length_range] at len'
    refine ⟨len'.symm, fun i hi => ?_⟩
    obtain ⟨low, length, bound, reads, value⟩ := each i (by simp; omega) hi
    simp only [List.get_eq_getElem, List.getElem_range] at low length bound reads value
    have := (window i (by omega)).2.1
    have := (window i (by omega)).2.2.1
    exact ⟨low, by unfold OneHot.high; omega, bound, reads, value⟩
  have heightBounds : ∀ o ∈ heights, OneHotBound o s₃ := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    exact (heightAt i hi).2.2.1
  have heightsSmall : ∀ o ∈ heights, o.high < 64 := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    rw [(heightAt i hi).2.1]
    have := (window i (by omega)).2.2.2
    omega
  have heightsReads (w) (aw : Agrees w s₃) : List.Forall₂ (OneHotReads w) heights c.tableLogHeights := by
    rw [List.forall₂_iff_get]
    refine ⟨by rw [heightsLength, cLength], fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem]
    rw [← getElem!_pos c.tableLogHeights i h₂]
    exact (heightAt i h₁).2.2.2.1 w aw
  have heightValues : heights.map (·.value) = c.tableLogHeights :=
    List.ext_getElem (by rw [List.length_map, heightsLength, cLength]) fun i h₁ h₂ => by
      rw [List.getElem_map, (heightAt i (by simpa using h₁)).2.2.2.2, getElem!_pos c.tableLogHeights i h₂]
  have grown : s.values.size ≤ s₃.values.size := ss₁.trans (ss₂.trans ss₃)
  refine (rows_replay hs₃ w₃ (fun x hx => valBound_grow (ha x (by simp [hx])) grown) heightBounds
    heightsSmall (fun w aw => (decoded w (b₁ w (b₂ w (b₃ w aw)))).2.1) heightsReads classes
    (by rw [nc, heightsLength]) (by rw [heightsLength]; decide)).bind
    fun rows s₄ hs₄ w₄ ss₄ b₄ ⟨rowsBound, rowsBits⟩ => ?_
  simp only [counts_form, bind_assoc, pure_bind]
  have mBound₄ := mBound.grow (ss₂.trans (ss₃.trans ss₄))
  have hBound₄ : ∀ o ∈ heights, OneHotBound o s₄ := fun o ho => (heightBounds o ho).grow ss₄
  have mReads₄ (w) (aw : Agrees w s₄) := mReads w (b₂ w (b₃ w (b₄ w aw)))
  have hReads₄ (w) (aw : Agrees w s₄) := heightsReads w (b₄ w aw)
  refine ((stacking_blocks_replay hs₄ stackWindow pushLength mBound₄ hBound₄ mReads₄ hReads₄ fitsStack
    (stacking_replay hs₄ w₄ stackWindow pushLength (range_layout_pull hr) mBound₄ hBound₄ heightsLength.ge
      (announcedSize_value mRun) heightValues mReads₄ hReads₄ fitsStack)).both
    (stacking_values_replay hs₄ w₄ stackWindow pushLength (range_layout_pull hr) mBound₄ hBound₄ heightsLength.ge
      (announcedSize_value mRun) heightValues mReads₄ hReads₄ fitsStack)).bind
    fun st s₅ hs₅ w₅ ss₅ b₅ ⟨⟨⟨stBound, stackLow, stackHigh, stReads⟩, stBlocks⟩, stackValue, lanesValue⟩ => ?_
  have rateHigh' : rateHot.high = r.high.logInvRate := by unfold OneHot.high; omega
  refine (ladder.replay hs₅ w₅ stBound.1 (ρBound.grow (ss₃.trans (ss₄.trans ss₅))) stBound.2.1
    (fun w aw => (stReads w aw).1) (fun w aw => ρReads w (b₃ w (b₄ w (b₅ w aw)))) (fun w aw => (stReads w aw).2.1)
    fun k' kLow kHigh ρ' ρLow' ρHigh' => ladder_admissible ⟨by omega, by omega, by omega, by omega⟩).bind
    fun ladderValue s₆ hs₆ w₆ ss₆ b₆ ⟨ladderBound, ladderReads⟩ => ?_
  obtain ⟨lc', layout', bytecode, -, lanes⟩ := class_layout hr has cLength (stackLog ▸ fits)
  obtain rfl : lc' = lc := Option.some.inj (layout'.symm.trans fixed)
  obtain ⟨built, sameHeights, -, -⟩ := fixed_facts fixed
  obtain ⟨_, _, -, -, -, -, -, -, -, -, sameMemory, -, -⟩ := buildLayout_parts built
  refine HonestBuild.pure hs₆ w₆ ⟨⟨mBound.grow (ss₂.trans (ss₃.trans (ss₄.trans (ss₅.trans ss₆)))),
    fun o ho => (heightBounds o ho).grow (ss₄.trans (ss₅.trans ss₆)),
    ρBound.grow (ss₃.trans (ss₄.trans (ss₅.trans ss₆))), stBound.grow ss₆⟩, ladderBound,
    fun row hr => listBound_grow (rowsBound row hr) (ss₅.trans ss₆), stackValue.trans stackLog.symm,
    announcedSize_value ρRun, by rw [lanes, stackLog]; exact lanesValue, fun w aw => ?_⟩
  have a₅ := b₆ w aw
  have a₄ := b₅ w a₅
  obtain ⟨stackReads, lanesReads, depthReads⟩ := stReads w a₅
  refine ⟨⟨mReads w (b₂ w (b₃ w (b₄ w a₄))), heightsReads w (b₄ w a₄), ρReads w (b₃ w (b₄ w a₄)),
    stackLog ▸ stackReads, ?_, ?_⟩, stBlocks w a₅ code ns _ (layout_of_row_classes fixed ns len classes) bytecode
    sameHeights, ladderReads w aw, rowsBits w a₄⟩
  · rw [lanes, stackLog]
    exact lanesReads
  · rw [pushDepth built, bytecode, sameMemory, sameHeights]
    exact depthReads

/-- The honest size gadget of the universal circuit, as `readAnnouncedU_replay`. The run also writes the stack log, the
rate and the level-0 lanes of the class as the values of their one-hots, and each assignment that agrees with its end
reads the blocks of the stacking as the stock placements of the layout `withRows lc ns`. -/
theorem readAnnouncedU_honest {Bound : Universal.Whir.Ladder → Builder → Prop}
    {Reads : (Word → UInt64) → OneHot → OneHot → OneHot → Universal.Whir.Ladder → Prop}
    (ladder : LadderReplay Bound Reads) {r : Range}
    {code : List K} {l : Layout} (hr : r.layout code = some l) {s : Builder} {tr : Transcript} (alloc : Allocated s)
    (honest : Honest s) (ready : Ready tr s) {c : Shape} {lc : Layout} (has : r.has c = true)
    (fixed : c.layout code = some lc) (fits : lc.stackLog ≤ r.capacity) (ns : List Nat)
    (len : ns.length = tables.length) (classes : rowHeights ns = c.tableLogHeights) {stop : Bytes}
    (consumed : ScalarPrefix (eOfNat c.logMemory :: (ns.map eOfNat ++ [eOfNat c.logInvRate])) tr.cursor.proof stop) :
    ∃ counts rows u t, ((Universal.readAnnounced l r).run tr).run s = some (((counts, rows), u), t) ∧ Allocated t ∧
      Honest t ∧ Ready u t ∧ u.cursor = ⟨stop, tr.cursor.exhausted⟩ ∧ s.values.size ≤ t.values.size ∧
      (∀ w, Agrees w t → Agrees w s) ∧ CountsBound counts t ∧ Bound counts.ladder t ∧
      (∀ row ∈ rows, ListBound row t) ∧ counts.stacking.stack.value = lc.stackLog ∧
      counts.rate.value = c.logInvRate ∧ counts.stacking.lanes.value = lc.stackLanes ∧
      ∀ w, Agrees w t → CountsRead w counts c lc ∧
        StackingBlocks w (kappaValue c.logMemory c.tableLogHeights) counts.stacking (withRows lc ns) ∧
        Reads w counts.stacking.stack counts.rate counts.stacking.lanes counts.ladder ∧
        rows.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) counts.heights ns := by
  obtain ⟨⟨vs, y⟩, b, read, ab, g, ry, bv, cursor, values⟩ := scalar_prefix_replay alloc ready consumed
  have size : (eOfNat c.logMemory :: (ns.map eOfNat ++ [eOfNat c.logInvRate])).length = 2 + tables.length := by
    simp [len]
    omega
  rw [size] at read
  have hb : Honest b := fun w aw =>
    let prev := honest w (g.agrees aw)
    ⟨g.raw w aw prev.1, (g.copies w).mpr prev.2⟩
  have found : (r.find vs l.bytecode).run b = some (some c, b) := by
    rw [layout_bytecode hr]
    exact find_replay has fixed fits len classes (values _ fun _ _ => rfl)
  obtain ⟨x, t, sized, ht, wt, bt, back, countsBound, ladderBound, rowsBound, stackValue, rateValue, lanesValue,
    reads⟩ := sizesHonest_replay ladder hr ab hb has fixed fits len classes bv values
  refine ⟨x.1, x.2, y, t, ?_, ht, wt, ry.grow bt, cursor, g.size.trans bt, fun w aw => g.agrees (back w aw),
    countsBound, ladderBound, rowsBound, stackValue, rateValue, lanesValue, reads⟩
  rw [readAnnouncedU_form, StateT.run_bind, StateT.run_bind, read]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [StateT.run_bind, StateT.run_bind, chooseClass_found found]
  simp [StateT.run_monadLift, sized]

/-- A proof that the stock verifier admits with a stack log at most the capacity has an honest run of the size gadget
as `readAnnouncedU_honest`, the twin of `fitsU_replay_sizes`. -/
theorem fitsU_honest_sizes {Bound : Universal.Whir.Ladder → Builder → Prop}
    {Reads : (Word → UInt64) → OneHot → OneHot → OneHot → Universal.Whir.Ladder → Prop}
    (ladder : LadderReplay Bound Reads) (p : LeanIsaProgram)
    {cap : Nat} {r : Range} (hr : Range.ofCapacity (bytecodeWords p) cap = some r) {l : Layout}
    (hl : r.layout (bytecodeWords p) = some l) {s : Builder} {tr : Transcript} (alloc : Allocated s)
    (honest : Honest s) (ready : Ready tr s) {layout : Layout} {rate : Nat}
    (announced : announcedLayoutAndRate (bytecodeWords p) tr.cursor.proof = some (layout, rate))
    (stack : layout.stackLog ≤ cap) :
    ∃ c lc ns stop counts rows u t, r.has c = true ∧ c.layout (bytecodeWords p) = some lc ∧ lc.stackLog ≤ cap ∧
      layout = withRows lc ns ∧ c.logInvRate = rate ∧ ns.length = tables.length ∧ rowHeights ns = c.tableLogHeights ∧
      ScalarPrefix (eOfNat c.logMemory :: (ns.map eOfNat ++ [eOfNat c.logInvRate])) tr.cursor.proof stop ∧
      ((Universal.readAnnounced l r).run tr).run s = some (((counts, rows), u), t) ∧ Allocated t ∧ Honest t ∧
      Ready u t ∧ u.cursor = ⟨stop, tr.cursor.exhausted⟩ ∧ s.values.size ≤ t.values.size ∧
      (∀ w, Agrees w t → Agrees w s) ∧ CountsBound counts t ∧ Bound counts.ladder t ∧
      (∀ row ∈ rows, ListBound row t) ∧ counts.stacking.stack.value = lc.stackLog ∧
      counts.rate.value = c.logInvRate ∧ counts.stacking.lanes.value = lc.stackLanes ∧
      ∀ w, Agrees w t → CountsRead w counts c lc ∧
        StackingBlocks w (kappaValue c.logMemory c.tableLogHeights) counts.stacking (withRows lc ns) ∧
        Reads w counts.stacking.stack counts.rate counts.stacking.lanes counts.ladder ∧
        rows.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) counts.heights ns := by
  obtain ⟨c, lc, ns, stop, has, fixed, fits, same, rateEq, len, classes, consumed⟩ :=
    fitsU_prefix p hr announced stack
  obtain ⟨counts, rows, u, t, rest⟩ := readAnnouncedU_honest ladder hl alloc honest ready has fixed
    ((ofCapacity_capacity hr).symm ▸ fits) ns len classes consumed
  exact ⟨c, lc, ns, stop, counts, rows, u, t, has, fixed, fits, same, rateEq, len, classes, consumed, rest⟩

end VerifierCircuit.Proof
