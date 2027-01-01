module

public import VerifierCircuit.Proof.SizesUStack
public import VerifierCircuit.Proof.SizesUBlocksColumns
public import VerifierCircuit.Proof.SizesUBlocksBus
public import VerifierCircuit.Proof.SizesUBaseReplay
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

/-! # The blocks of the stacking read as the stock placements

A satisfying assignment of `Stacking.new` reads, besides the sizes of `stacking_checked`, the blocks of the stacking
as the stock placements of each stock layout of the class whose memory log and table heights the one-hots read
(`stacking_blocks_checked`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout buildLayout gpow)

/-- The bus sources have the push blocks, then the pull blocks of the same count, then the count blocks. -/
private theorem blockSources_length (b : Nat) :
    (Universal.blockKappaSources b).length =
      2 * (4 + (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum) +
        (LeanVM.Protocol.Verifier.tables.map (·.countColumns.length)).sum := by
  have pull : (LeanVM.Protocol.Verifier.tables.map (·.flushes.pull.length)).sum = (LeanVM.Protocol.Verifier.tables.map
                                                                                    (·.flushes.push.length)).sum := by
                                                                                                                     decide +kernel
  simp only [Universal.blockKappaSources, List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.length_replicate, pull]
  omega

/-- A satisfying assignment reads the derived sizes of the class whose memory log and table heights the one-hots read,
as `stacking_checked` does. It also reads the blocks of the stacking as the stock placements of each stock layout `lc`
of that class, whose kappa of each source is `kappaValue m hs`. `lc` has the bytecode log of `l`, which places the
bytecode block. -/
theorem stacking_blocks_checked {s : Builder} (hs : Allocated s) {memory : OneHot} {heights : List OneHot}
    {l : Layout}
    (window : LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (push : l.push.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) :
    Checked s (Universal.Stacking.new memory heights l) StackingBound
      (fun w st => ∀ m hs, OneHotReads w memory m → List.Forall₂ (OneHotReads w) heights hs →
        stackTotal l.logBytecode m hs < 2 ^ 64 → pushTotal l.logBytecode m hs < 2 ^ 64 →
        ((∃ high, stackTotal l.logBytecode m hs ≤
          2 ^ max LeanVM.Parameters.Whir.minLogStack (log2Ceil (min high (2 ^ l.stackLog)))) ∧
        OneHotReads w st.stack (max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode m hs))) ∧
        OneHotReads w st.lanes (LeanVM.Protocol.Verifier.committedLanes (stackTotal l.logBytecode m hs)
          (max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode m hs)))) ∧
        OneHotReads w st.depth (log2Ceil (pushTotal l.logBytecode m hs))) ∧
        ∀ (code : List K) (rows : List Nat) (lc : Layout), buildLayout code m rows = some lc →
          lc.logBytecode = l.logBytecode → lc.tableLogHeights = hs → StackingBlocks w (kappaValue m hs) st lc) := by
  unfold Universal.Stacking.new
  dsimp only
  refine Checked.guard fun pushPull => ?_
  refine Checked.seq (order_new_checked hs hm hh _) fun order t ht st ⟨hob, _⟩ => ?_
  let stacked := (Universal.columnKappaSources l.logBytecode).reduceOption
  let pushed := (List.splitAt (3 + l.push.length) (Universal.blockKappaSources l.logBytecode)).1
  let counted := (List.splitAt (3 + l.pull.length)
    (List.splitAt (3 + l.push.length) (Universal.blockKappaSources l.logBytecode)).2).2
  let total := fun (kappas : List Universal.Source) (value : Universal.Source → Nat) =>
    (kappas.map fun k => 2 ^ value k).sum
  let layOutBound := fun (r : List Universal.Block × Universal.Total × List Universal.Block × Universal.Total ×
      List Universal.Block) (t : Builder) =>
    (∀ block ∈ r.1, ValBound block.power t) ∧ ValBound r.2.1.power t ∧ (∀ block ∈ r.2.2.1, ValBound block.power t) ∧
      ValBound r.2.2.2.1.power t ∧ (∀ block ∈ r.2.2.2.2, ValBound block.power t) ∧
      (∃ high, r.2.1.high = min high (2 ^ l.stackLog)) ∧ (∃ high, r.2.2.2.1.high = min high (2 ^ l.stackLog)) ∧
      r.1.map (·.kappa) = stacked ∧ r.2.2.1.map (·.kappa) = pushed ∧ r.2.2.2.2.map (·.kappa) = counted
  let offsets := fun (w : Word → UInt64) (value : Universal.Source → Nat) (blocks : List Universal.Block)
      (kappas : List Universal.Source) =>
    blocks.map (fun block => eval w block.power) = (LeanVM.Protocol.Verifier.stackOffsets (kappas.map value)).1.map gpow
  let layOutReads := fun (w : Word → UInt64) (value : Universal.Source → Nat) (r : List Universal.Block ×
      Universal.Total × List Universal.Block × Universal.Total × List Universal.Block) =>
    (r.2.1.low ≤ total stacked value ∧ (total stacked value ≤ 2 ^ l.stackLog → total stacked value ≤ r.2.1.high) ∧
      eval w r.2.1.power = LeanVM.Protocol.Verifier.gpow (total stacked value)) ∧
    (r.2.2.2.1.low ≤ total pushed value ∧ eval w r.2.2.2.1.power = LeanVM.Protocol.Verifier.gpow (total pushed value)) ∧
    offsets w value r.1 stacked ∧ offsets w value r.2.2.1 pushed ∧ offsets w value r.2.2.2.2 counted
  refine Checked.seq (B := fun r t => r.2.kappas = order.kappas ∧ OrderBound r.2 t ∧ layOutBound r.1 t)
    (P := fun w r => ∀ value, OrderReads w value order → OrderReads w value r.2 ∧ layOutReads w value r.1) ?_
    fun x u hu tu ⟨_, hob', hx⟩ => ?_
  · show Ordered t order _ layOutBound layOutReads
    refine Ordered.seq (layOut_offsets ht stacked hob) fun a t1 o1 ht1 s1 hk1 hob1 ⟨ka, ha, hpa, _⟩ => ?_
    refine Ordered.seq (layOut_offsets ht1 pushed hob1) fun b t2 o2 ht2 s2 hk2 hob2 ⟨kb, hb, hpb, _⟩ => ?_
    refine Ordered.seq (layOut_offsets ht2 counted hob2) fun c t3 o3 ht3 s3 hk3 hob3 ⟨kc, hc, hpc, _⟩ => ?_
    refine Ordered.pure ht3 hob3 ⟨fun block h => valBound_grow (ha block h) (s2.trans s3),
      valBound_grow hpa (s2.trans s3), fun block h => valBound_grow (hb block h) s3, valBound_grow hpb s3, hc,
      ⟨_, rfl⟩, ⟨_, rfl⟩, ka, kb, kc⟩ fun w value _ _ ⟨_, _, _, offC⟩ ⟨lowB, _, powerB, offB⟩
        ⟨lowA, highA, powerA, offA⟩ => ⟨⟨lowA, fun cap => le_min highA cap, powerA⟩, ⟨lowB, powerB⟩, offA, offB, offC⟩
  obtain ⟨stackedBound, stackPower, pushedBound, pushPower, countBound, ⟨stackHigh, capStack⟩,
    ⟨pushHigh, capPush⟩, stackedKappas, pushedKappas, countedKappas⟩ := hx
  have smallStack : max LeanVM.Parameters.Whir.minLogStack (log2Ceil x.1.2.1.high) ≤ 63 := by
    rw [capStack]
    exact (log_capped_le window.1 _).trans (window.2.trans (by decide))
  refine Checked.seq (logSize_checked hu stackPower _ smallStack) fun sb v hv uv hsb => ?_
  obtain ⟨stack, bits⟩ := sb
  obtain ⟨hstack, hbits, _, hlen⟩ := hsb
  have cap : x.1.2.1.high ≤ 2 ^ LeanVM.Parameters.Whir.maxLogStack := by
    rw [capStack]
    exact (Nat.min_le_right _ _).trans (Nat.pow_le_pow_right (by omega) window.2)
  refine Checked.seq (lanes_checked hv x.1.2.1 hstack hbits cap) fun lanes v2 hv2 uv2 hlanes => ?_
  refine Checked.seq (logSize_checked hv2 (valBound_grow pushPower (uv.trans uv2)) 0
    (by rw [capPush]; exact (log_capped_le (Nat.zero_le _) _).trans (window.2.trans (by decide))))
    fun db v3 hv3 uv3 hdb => ?_
  obtain ⟨depth, _⟩ := db
  refine Checked.seq (Checked.option hv3 _) fun byColumn v4 hv4 v34 hbyColumn => ?_
  obtain ⟨⟨columns', rest⟩, run, e⟩ := Option.map_eq_some_iff.mp hbyColumn
  cases e
  change (nextBlocks (Universal.columnKappaSources l.logBytecode)).run x.1.1 = some (columns', rest) at run
  have fromStack : ∀ column ∈ columns', ∀ block ∈ column, block ∈ x.1.1 := by
    intro column hc block hb
    obtain ⟨c, hcl, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨len, at'⟩ := nextBlocks_at run
    have := at' c (len ▸ hcl)
    rw [List.getElem?_eq_getElem hcl, Option.some_inj] at this
    rw [this] at hb
    obtain ⟨_, -, found⟩ := Option.bind_eq_some_iff.mp hb
    exact List.mem_of_getElem? found
  refine Checked.seq (Checked.option hv4 _) fun qkeccak v5 hv5 v45 hqk => ?_
  have qkeccakBound : ValBound qkeccak.power v5 := by
    cases found : columns'[LeanVM.Protocol.Verifier.qkeccak]? with
    | none => simp [found] at hqk
    | some column =>
      have e : column = some qkeccak := by simpa [found] using hqk
      subst e
      exact valBound_grow (stackedBound _ (fromStack _ (List.mem_of_getElem? found) _ rfl)) (by omega)
  refine Checked.seq (Checked.option hv5 _) fun height v6 hv6 v56 hheight => ?_
  have heightBound : OneHotBound height v6 := (hh height (List.mem_of_getElem? hheight)).grow (by omega)
  refine Checked.seq (Checked.mapM _ (fun (column : Option Universal.Block) t => ∀ block ∈ column,
      ValBound block.power t) (fun w y column => ∀ h, OneHotReads w height h → ColumnBlock w qkeccak h y column)
      (fun _ _ _ h g block hb => valBound_grow (h block hb) g) _ hv6
      fun y hy t ht s6 => ?_) fun columns v7 hv7 v67 ⟨_, hcolumns⟩ => ?_
  · split
    · rename_i block e
      have mem : some block ∈ columns' := e ▸ List.zipIdx_map_fst 0 columns' ▸ List.mem_map_of_mem hy
      refine Checked.pure ht (fun b hb => by
        cases Option.mem_def.mp hb
        exact valBound_grow (stackedBound _ (fromStack _ mem _ rfl)) (by omega)) fun _ _ _ _ => ?_
      refine ⟨fun b hb => ?_, fun h => ?_, fun _ h => ?_⟩
      · rw [e] at hb
        rw [hb]
      · rw [e] at h
        cases h
      · rw [e] at h
        cases h
    · rename_i e
      cases slot : LeanVM.Protocol.Verifier.keccakSlot y.2 with
      | none =>
        refine Checked.pure ht (fun b hb => by cases hb) fun _ _ _ _ => ?_
        refine ⟨fun b hb => ?_, fun _ _ => rfl, fun _ _ h => ?_⟩
        · rw [e] at hb
          cases hb
        · rw [slot] at h
          cases h
      | some slotIndex =>
        simp only [Option.mapM, map_eq_pure_bind, bind_assoc, pure_bind]
        refine Checked.seq (oneHot_select_reads ht (heightBound.grow s6) fun c hc => ?_)
          fun sel t1 ht1 s1 hsel => ?_
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
          exact constant_bound _ t
        refine Checked.seq (mul_checked ht1 (valBound_grow qkeccakBound (by omega)) hsel)
          fun power t2 ht2 s2 hpower => ?_
        refine Checked.pure ht2 (fun b hb => by cases Option.mem_def.mp hb; exact hpower)
          fun w _ powerReads selReads h reads => ?_
        refine ⟨fun b hb => ?_, fun _ h => ?_, fun s _ h => ?_⟩
        · rw [e] at hb
          cases hb
        · rw [slot] at h
          cases h
        rw [slot, Option.some_inj] at h
        subst h
        refine ⟨_, rfl, rfl, ?_⟩
        rw [powerReads, selReads h reads]
        have inside : h - height.low < height.high + 1 - height.low := by
          have := reads.1
          have := reads.2.1
          unfold OneHot.high
          omega
        have shift : height.low + 1 * (h - height.low) = h := by
          have := reads.1
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' inside]
        simp only [Option.map_some, Option.getD_some, eval_constant, shift]
  refine Checked.pure hv7 ⟨hstack.grow (by omega), hlanes.grow (by omega), hdb.1.grow (by omega),
    fun source kappa e => (hob'.grow (by omega)).1 source kappa e, hcolumns, fun side hside block hb => ?_⟩
    fun w _ columnReads _ _ _ depthReads lanesReads stackReads layOutReads newReads m hs hmr hhr fitsStack
      fitsPush => ?_
  · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hside
    rcases hside with rfl | rfl
    · exact valBound_grow (pushedBound block hb) (by omega)
    · exact valBound_grow (countBound block hb) (by omega)
  obtain ⟨orderReads, ⟨lowStack, highStack, powerStack⟩, ⟨lowPush, powerPush⟩, offStack, offPush, offCount⟩ :=
    layOutReads _ (newReads m hs hmr hhr)
  have pushTotal_eq : total pushed (kappaValue m hs) = pushTotal l.logBytecode m hs := by
    simp only [pushed, total, List.splitAt_eq, push]
    rfl
  obtain ⟨fits, stackRead, bitsRead⟩ := stackReads (stackTotal l.logBytecode m hs) lowStack fitsStack powerStack
  have below : stackTotal l.logBytecode m hs ≤ 2 ^ l.stackLog :=
    fits.trans (Nat.pow_le_pow_right (by omega) (by rw [hlen, capStack]; exact log_capped_le window.1 _))
  refine ⟨⟨⟨stackHigh, by rw [← capStack, ← hlen]; exact fits⟩, stackRead,
    lanesReads _ lowStack (highStack below) stackRead bitsRead, ?_⟩,
      fun code rows lc built sameBytecode sameHeights => ?_⟩
  · simpa using (depthReads _ (pushTotal_eq ▸ lowPush) fitsPush (pushTotal_eq ▸ powerPush)).2.1
  subst sameHeights
  obtain ⟨heightValue, heightAt, heightReads⟩ := forall₂_getElem? hhr hheight
  have heightValue' : lc.tableLogHeights.getD LeanVM.Protocol.Verifier.opKeccak 0 = heightValue := by
    simp [List.getD_eq_getElem?_getD, heightAt]
  have pushedTake : pushed = (Universal.blockKappaSources l.logBytecode).take
      (4 + (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum) := by
    simp [pushed, push]
  have countedDrop : counted = ((Universal.blockKappaSources l.logBytecode).drop
      (4 + (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)).drop
      (4 + (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum) := by
    have total := blockSources_length l.logBytecode
    have lengths := congrArg List.length pushPull
    simp only [List.splitAt_eq, List.length_take, List.length_drop, total, push] at lengths
    simp only [counted, List.splitAt_eq, push]
    by_cases same : l.pull.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum
    · rw [same]
    · rw [List.drop_eq_nil_of_le, List.drop_eq_nil_of_le] <;> simp only [List.length_drop, total] <;> omega
  refine ⟨fun source kappa e => orderReads.1 source kappa e, ?_, ?_, ?_, ?_⟩
  · rw [stock_placements built, sameBytecode]
    exact columns_read stackedKappas offStack run hqk (columnReads.imp fun _ _ h => heightValue' ▸ h _ heightReads)
  · rw [stockPush_closed built]
    simp only [sameBytecode]
    rw [← pushedTake]
    exact blocks_read (by rw [← pushedKappas, List.map_map]; rfl) offPush
  · rw [stockCount_closed built]
    simp only [sameBytecode]
    rw [← countedDrop]
    exact blocks_read (by rw [← countedKappas, List.map_map]; rfl) offCount
  · exact stock_small built (by rw [sameBytecode]; exact below.trans (Nat.pow_le_pow_right (by omega) window.2))


/-- At an honest run of `Stacking.new` whose one-hots hold the memory log `m` and the heights `hs'`, each assignment
that agrees with its end reads the blocks of the stacking as the stock placements of each stock layout `lc` of the
class (`stacking_blocks_checked`). The stack of the class fits the stack log of the circuit. -/
theorem stacking_blocks_replay {s : Builder} (hs : Allocated s) {memory : OneHot} {heights : List OneHot} {l : Layout}
    (window : LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (push : l.push.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) {m : Nat} {hs' : List Nat}
    (memoryReads : ∀ w, Agrees w s → OneHotReads w memory m)
    (heightsReads : ∀ w, Agrees w s → List.Forall₂ (OneHotReads w) heights hs')
    (fits : stackTotal l.logBytecode m hs' ≤ 2 ^ l.stackLog) {B : Universal.Stacking → Builder → Prop}
    (honest : HonestBuild s (Universal.Stacking.new memory heights l) B) :
    HonestBuild s (Universal.Stacking.new memory heights l) (fun st t => B st t ∧ ∀ w, Agrees w t →
      ∀ (code : List K) (rows : List Nat) (lc : Layout), buildLayout code m rows = some lc →
        lc.logBytecode = l.logBytecode → lc.tableLogHeights = hs' → StackingBlocks w (kappaValue m hs') st lc) := by
  obtain ⟨st, t, run, ht, wt, sz, ag, hb⟩ := honest
  refine ⟨st, t, run, ht, wt, sz, ag, hb, fun w hw => ?_⟩
  have stackSmall : stackTotal l.logBytecode m hs' < 2 ^ 64 :=
    fits.trans_lt ((Nat.pow_le_pow_right (by decide) window.2).trans_lt (by decide))
  exact (((stacking_blocks_checked hs window push hm hh).check run).2.2.2 w (baseWords_of_agrees ht hw)
    (wt w hw)).2 m hs' (memoryReads w (ag w hw)) (heightsReads w (ag w hw)) stackSmall
    ((pushTotal_lt _ _ _).trans stackSmall) |>.2

/-- The hypotheses of `stacking_blocks_checked` hold together at the capacity 27: a bytecode of one tuple, a
memory of `2^16` words and tables of `2^10` rows give a stock layout `lc`, and the layout `l` of stack log 27 with the
blocks of `lc` fits its stack. -/
theorem stacking_blocks_guard : ∃ (code : List K) (m : Nat) (rows : List Nat) (lc l : Layout),
    buildLayout code m rows = some lc ∧ l.stackLog = 27 ∧
    (LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack) ∧
    l.push.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum ∧ lc.logBytecode = l.logBytecode ∧
    stackTotal l.logBytecode m lc.tableLogHeights ≤ 2 ^ l.stackLog ∧
    stackTotal l.logBytecode m lc.tableLogHeights < 2 ^ 64 ∧ pushTotal l.logBytecode m lc.tableLogHeights < 2 ^ 64 := by
  have built : (buildLayout (List.replicate 16 (0 : K)) 16 (List.replicate 6 (2 ^ 10))).isSome := by decide +kernel
  obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp built
  obtain ⟨logLength, hlog, -, -, -, -, -, -, heights, -, -, bytecode, buses⟩ := buildLayout_parts hlc
  have four : LeanVM.Protocol.Verifier.log2Strict (List.replicate 16 (0 : K)).length = some 4 := by decide +kernel
  rw [four, Option.some_inj] at hlog
  subst hlog
  have ten : lc.tableLogHeights = List.replicate 6 10 := by rw [heights]; decide +kernel
  have pushLength : lc.push.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum := by
    have := congrArg (·.1.length) buses
    rw [ten] at this
    simp only at this
    rw [this]
    decide +kernel
  refine ⟨_, 16, _, lc, { lc with stackLog := 27 }, hlc, rfl,
    ⟨show 16 ≤ 27 by decide, show 27 ≤ 32 by decide⟩, pushLength, rfl, ?_⟩
  simp only [bytecode, ten, stackTotal_groups, pushTotal_value, stackGroups]
  decide

end VerifierCircuit.Proof
