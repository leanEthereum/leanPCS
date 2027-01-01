module

public import VerifierCircuit.Proof.SizesUStack
public import VerifierCircuit.Proof.SizesULogReplay
public import VerifierCircuit.Proof.SizesUOrderReplay
import VerifierCircuit.Proof.SizesUClass
import Mathlib.Data.List.ReduceOption

/-! # The honest recording of the stacking

At the hints of a class, `Stacking.new` records a run that leaves an honest builder (`stacking_replay`). The readings
of the stack log, the level-0 lanes and the bus depth come from the extract lemma `stacking_checked`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout)

/-- A step with a known honest run continues from its end. -/
theorem bind_run {α β : Type} {s t : Builder} {f : Build α} {g : α → Build β} {a : α}
    {C : β → Builder → Prop} (run : f.run s = some (a, t)) (ht : Allocated t) (wt : Honest t)
    (st : s.values.size ≤ t.values.size) (ag : ∀ w, Agrees w t → Agrees w s) (h : HonestBuild t (g a) C) :
    HonestBuild s (f >>= g) C :=
  HonestBuild.bind (B := fun x u => x = a ∧ u = t) ⟨a, t, run, ht, wt, st, ag, rfl, rfl⟩
    fun _ _ _ _ _ _ ⟨ea, et⟩ => ea ▸ et ▸ h

/-- The push side and the pull side of the bus have the same blocks. -/
theorem push_eq_pull (b : Nat) {pushCount pullCount : Nat}
    (push : pushCount = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)
    (pull : pullCount = (LeanVM.Protocol.Verifier.tables.map (·.flushes.pull.length)).sum) :
    (List.splitAt (4 + pushCount) (Universal.blockKappaSources b)).1 =
      (List.splitAt (4 + pullCount) (List.splitAt (4 + pushCount) (Universal.blockKappaSources b)).2).1 := by
  have same : (LeanVM.Protocol.Verifier.tables.flatMap fun table =>
      List.replicate table.flushes.pull.length ((2 + table.opcode, 0) : Universal.Source)) =
      LeanVM.Protocol.Verifier.tables.flatMap fun table =>
        List.replicate table.flushes.push.length (2 + table.opcode, 0) := by
    decide +kernel
  have length : (LeanVM.Protocol.Verifier.tables.flatMap fun table =>
      List.replicate table.flushes.push.length ((2 + table.opcode, 0) : Universal.Source)).length = 56 := by
    decide +kernel
  have pushSum : (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum = 56 := by decide +kernel
  have pullSum : (LeanVM.Protocol.Verifier.tables.map (·.flushes.pull.length)).sum = 56 := by decide +kernel
  subst push pull
  unfold Universal.blockKappaSources
  simp only [same, pushSum, pullSum, List.splitAt_eq, List.append_assoc]
  simp [length]

/-- Each source of a column or a bus block is a constant, the memory log or the height of a table. -/
theorem sources_inside (b : Nat) :
    ∀ source ∈ (Universal.columnKappaSources b).reduceOption ++ Universal.blockKappaSources b,
      source.1 < 2 + LeanVM.Protocol.Verifier.tables.length := by
  have opcodes : ∀ table ∈ LeanVM.Protocol.Verifier.tables, table.opcode < LeanVM.Protocol.Verifier.tables.length := by
    decide +kernel
  have six : LeanVM.Protocol.Verifier.tables.length = 6 := by decide +kernel
  intro source mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨⟨src, column⟩, hp, e⟩ := List.mem_map.mp (List.reduceOption_mem_iff.mp mem)
    simp only at e
    split at e
    · cases e
    injection e with e
    subst e
    have inList := List.fst_mem_of_mem_zipIdx hp
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_replicate, List.not_mem_nil,
      or_false] at inList
    rcases inList with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨⟨_, table⟩, ht, _, rfl⟩
    · simp [six]
    · simp [six]
    · simp [six]
    · simp [six]
    · simp [six]
    · simp [six, LeanVM.Protocol.Verifier.opKeccak]
    · have := (List.mem_zipIdx ht).2.1
      simp only at this ⊢
      omega
  · unfold Universal.blockKappaSources at mem
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_replicate, List.not_mem_nil,
      or_false] at mem
    rcases mem with (((rfl | rfl | rfl | rfl) | ⟨table, ht, _, rfl⟩) |
      ((rfl | rfl | rfl | rfl) | ⟨table, ht, _, rfl⟩)) | ⟨table, ht, _, rfl⟩
    all_goals first
      | (simp [six]; done)
      | (have := opcodes table ht; simp only; omega)

/-- Column `qkeccak` has a block of its own, at the kappa of the slot height. -/
theorem qkeccak_source (b : Nat) : (Universal.columnKappaSources b)[LeanVM.Protocol.Verifier.qkeccak]? = some (some (2
                                                                                                                      +
                                                                                                                          LeanVM.Protocol.Verifier.opKeccak, LeanVM.Protocol.Verifier.qkeccakSlotBits)) := by
  unfold Universal.columnKappaSources
  simp only [List.getElem?_map, List.getElem?_zipIdx, LeanVM.Protocol.Verifier.qkeccak]
  simp
  decide +kernel

/-- With a block for each source, the run of `next` over the columns hands a block of the list to each column with a
source. -/
theorem next_run (sources : List (Option Universal.Source)) :
    ∀ (blocks : List Universal.Block), sources.reduceOption.length ≤ blocks.length →
      ∃ columns rest, (sources.mapM fun (source : Option Universal.Source) => source.mapM fun _ => (do
        let state ← get
        match state with
        | block :: rest => do
          set rest
          pure block
        | _ => failure : StateT (List Universal.Block) Option Universal.Block)).run blocks = some (columns, rest) ∧
      ∀ (i : Nat) (source : Universal.Source), sources[i]? = some (some source) →
        ∃ block ∈ blocks, columns[i]? = some (some block) := by
  induction sources with
  | nil => exact fun blocks _ => ⟨[], blocks, rfl, by simp⟩
  | cons source sources ih =>
    intro blocks room
    cases source with
    | none =>
      obtain ⟨columns, rest, run, placed⟩ := ih blocks (by simpa [List.reduceOption_cons_of_none] using room)
      refine ⟨none :: columns, rest, ?_, fun i source found => ?_⟩
      · simp only [bind_pure_comp] at run
        simp [List.mapM_cons, run]
      · cases i with
        | zero => simp at found
        | succ i => simpa using placed i source (by simpa using found)
    | some source =>
      cases blocks with
      | nil => simp [List.reduceOption_cons_of_some] at room
      | cons block blocks =>
        obtain ⟨columns, rest, run, placed⟩ := ih blocks (by simpa [List.reduceOption_cons_of_some] using room)
        refine ⟨some block :: columns, rest, ?_, fun i source found => ?_⟩
        · simp only [bind_pure_comp] at run
          simp [List.mapM_cons, run]
        · cases i with
          | zero => exact ⟨block, List.mem_cons_self, rfl⟩
          | succ i =>
            obtain ⟨b, hb, e⟩ := placed i source (by simpa using found)
            exact ⟨b, List.mem_cons_of_mem _ hb, by simpa using e⟩

/-- The total of a layout at the values of its kappas. -/
theorem total_value {order : Universal.Order} {value : Universal.Source → Nat}
    (values : ∀ (source : Universal.Source) kappa, order.kappas[source]? = some kappa →
      kappa.oneHot.value = value source) {kappas : List Universal.Source} {sizes : List OneHot}
    (found : List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes) :
    (sizes.map fun o => 2 ^ o.value).sum = (kappas.map fun k => 2 ^ value k).sum := by
  refine congrArg List.sum (map_of_forall₂ (found.imp fun k o e => ?_))
  obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp e
  rw [values k kappa hk]

theorem one_le_sum {α : Type} (f : α → Nat) {xs : List α} (h : xs ≠ []) :
    1 ≤ (xs.map fun x => 2 ^ f x).sum := by
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  have := Nat.one_le_two_pow (n := f x)
  simp only [List.map_cons, List.sum_cons]
  omega

/-- At the hints of a class, `Stacking.new` records a run that leaves an honest builder and reads the stack log, the
level-0 lanes and the bus depth of the class. `l` is the layout of the range, with the push and the pull blocks of the
tables. The one-hots hold the memory log `m` and a height of `hs` for each table. The stack of the class fits the stack
log of the circuit. -/
theorem stacking_replay {s : Builder} (hs : Allocated s) (honest : Honest s) {memory : OneHot}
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
    HonestBuild s (Universal.Stacking.new memory heights l) (fun st t => StackingBound st t ∧
      LeanVM.Parameters.Whir.minLogStack ≤ st.stack.low ∧ st.stack.high ≤ l.stackLog ∧ ∀ w, Agrees w t →
      OneHotReads w st.stack (max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode m hs'))) ∧
      OneHotReads w st.lanes (LeanVM.Protocol.Verifier.committedLanes (stackTotal l.logBytecode m hs')
        (max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode m hs')))) ∧
      OneHotReads w st.depth (log2Ceil (pushTotal l.logBytecode m hs'))) := by
  have lt := pushTotal_lt l.logBytecode m hs'
  have pushPositive : 1 ≤ pushTotal l.logBytecode m hs' := by
    rw [pushTotal_value]
    omega
  have capacity : 2 ^ l.stackLog ≤ 2 ^ LeanVM.Parameters.Whir.maxLogStack := Nat.pow_le_pow_right (by omega) window.2
  have capped (high : Nat) : log2Ceil (min high (2 ^ l.stackLog)) ≤ l.stackLog :=
    (log2Ceil_le _ _).mpr (Nat.min_le_right _ _)
  have small : l.stackLog ≤ 63 := window.2.trans (by decide)
  have runs : HonestBuild s (Universal.Stacking.new memory heights l) (fun st _ =>
      LeanVM.Parameters.Whir.minLogStack ≤ st.stack.low ∧ st.stack.high ≤ l.stackLog) := by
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
    have heightAt : LeanVM.Protocol.Verifier.opKeccak < heights.length :=
      (by decide : LeanVM.Protocol.Verifier.opKeccak < 6).trans_le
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
    · exact stackLowEq ▸ le_max_left _ _
    · exact stackHighEq.trans_le (bitsLength.trans_le (Nat.max_le.mpr ⟨window.1, capped _⟩))
  have stackSmall : stackTotal l.logBytecode m hs' < 2 ^ 64 := fits.trans_lt (capacity.trans_lt (by decide))
  obtain ⟨st, t, run, ht, wt, sz, ag, ⟨stackLow, stackHigh⟩, bound, reading⟩ :=
    HonestBuild.extract runs (stacking_checked hs window push hm hh)
  refine ⟨st, t, run, ht, wt, sz, ag, bound, stackLow, stackHigh, fun w hw => ?_⟩
  obtain ⟨-, stackRead, lanesRead, depthRead⟩ := reading w hw m hs' (memoryReads w (ag w hw))
    (heightsReads w (ag w hw)) stackSmall (lt.trans stackSmall)
  exact ⟨stackRead, lanesRead, depthRead⟩

end VerifierCircuit.Proof
