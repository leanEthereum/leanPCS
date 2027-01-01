module

public import VerifierCircuit.Proof.SizesUAnnouncedPlaceParts
public import VerifierCircuit.Proof.StackUPlaceReplay
public import VerifierCircuit.Proof.SizesUStackReplay
import Batteries.Control.Lemmas
import Mathlib.Data.List.ReduceOption

/-! # The honest values of the stacking

At an honest run of `Stacking.new` whose one-hots hold a class with a stock layout, each assignment that agrees with the
end reads the stacking as `Placements.new` needs (`StackingHonest`) and the power of each column block as `x^index`
(`stacking_honest`). The proof reads the blocks as the stock placements (`stacking_blocks_replay`) and compares the
indices of the stock placements with those of the blocks: the indices of the stacked columns go through `columns_read`
at blocks whose powers are the constants `x^index`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout Placement buildLayout gpow keccakSlot opKeccak qkeccak stackOffsets tables)

attribute [local instance] lexOrd

/-- The indices of laid-out blocks are the offsets of `stackOffsets` at the values of their sources. -/
theorem laidOut_index {kappas : Std.TreeMap Source Kappa} {sources : List Source} {blocks : List Block}
    {total : Total} (laid : LaidOut kappas sources blocks total) {value : Source → Nat}
    (values : ∀ k kappa, kappas[k]? = some kappa → kappa.oneHot.value = value k) :
    blocks.map (·.index) = (stackOffsets (sources.map value)).1 := by
  obtain ⟨-, sizes, found, indices, -⟩ := laid
  rw [indices, map_of_forall₂ (found.imp fun {k o} h => ?_)]
  obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  exact values k kappa hk

/-- Laid-out blocks that read as the closed-form placements of the values of their sources read as `x^index`. -/
private theorem side_honest {w : Word → UInt64} {value : Source → Nat} {kappas : Std.TreeMap Source Kappa}
    {sources : List Source} {blocks : List Block} {total : Total} (laid : LaidOut kappas sources blocks total)
    (values : ∀ k kappa, kappas[k]? = some kappa → kappa.oneHot.value = value k)
    (reads : List.Forall₂ (BlockReads w value) blocks ((List.range (sources.map value).length).map fun i =>
      ({ variableCount := (sources.map value).getD i 0, index := blockOffset (sources.map value) i } : Placement))) :
    ∀ b ∈ blocks, eval w b.power = gpow b.index := by
  intro b mem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨p, hp, read⟩ := forall₂_getElem? reads (List.getElem?_eq_getElem hi)
  have lengths : blocks.length = (sources.map value).length := by
    simpa using reads.length_eq
  simp only [List.getElem?_map, List.getElem?_range (lengths ▸ hi), Option.map_some, Option.some_inj] at hp
  subst hp
  have index := congrArg (·[i]?) (laidOut_index laid values)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at index
  rw [stackOffsets_getElem? _ i (lengths ▸ hi), Option.some_inj] at index
  rw [read.2, index]

/-- A run of `next` over blocks changed by `f` hands out the changed blocks. -/
private theorem nextBlocks_map (f : Block → Block) :
    ∀ (sources : List (Option Source)) {blocks : List Block} {columns : List (Option Block)} {rest : List Block},
      (nextBlocks sources).run blocks = some (columns, rest) →
      (nextBlocks sources).run (blocks.map f) = some (columns.map (Option.map f), rest.map f)
  | [], _, _, _, hrun => by cases hrun; rfl
  | source :: sources, blocks, columns, rest, hrun => by
    have run := hrun
    unfold nextBlocks at run
    rw [List.mapM_cons, StateT.run_bind] at run
    obtain ⟨⟨column, mid⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at run
    obtain ⟨⟨columns', rest'⟩, others, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    have mapped := nextBlocks_map f sources (show (nextBlocks sources).run mid = _ from others)
    have head : ((source.mapM fun _ => (do
        let state ← get
        match state with
        | block :: rest => do
          set rest
          pure block
        | _ => failure : StateT (List Block) Option Block)).run (blocks.map f)) =
        some (column.map f, mid.map f) := by
      cases source with
      | none =>
        cases first
        rfl
      | some k =>
        cases blocks with
        | nil => simp [Option.mapM, StateT.run_failure] at first
        | cons b bs =>
          cases first
          rfl
    unfold nextBlocks
    rw [List.mapM_cons, StateT.run_bind]
    erw [head]
    show (do let p ← (nextBlocks sources).run (mid.map f); pure (column.map f :: p.1, p.2)) = _
    rw [mapped]
    rfl

/-- At an honest run of `Stacking.new` whose one-hots hold the memory log `m` and the heights `hs'` of a class with the
stock layout `lc`, each assignment that agrees with the end reads the stacking as `Placements.new` needs and the power
of each column block as `x^index`. The hypotheses are those of `stacking_replay` and `stacking_blocks_replay`. -/
theorem stacking_honest {s : Builder} (hs : Allocated s) (honest : Honest s) {memory : OneHot}
    {heights : List OneHot} {l : Layout}
    (window : LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (push : l.push.length = (tables.map (·.flushes.push.length)).sum)
    (pull : l.pull.length = (tables.map (·.flushes.pull.length)).sum)
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) (heightCount : tables.length ≤ heights.length)
    {m : Nat} {hs' : List Nat} (memoryValue : memory.value = m) (heightValues : heights.map (·.value) = hs')
    (memoryReads : ∀ w, Agrees w s → OneHotReads w memory m)
    (heightsReads : ∀ w, Agrees w s → List.Forall₂ (OneHotReads w) heights hs')
    (fits : stackTotal l.logBytecode m hs' ≤ 2 ^ l.stackLog) {code : List K} {rows : List Nat} {lc : Layout}
    (built : buildLayout code m rows = some lc) (sameBytecode : lc.logBytecode = l.logBytecode)
    (sameHeights : lc.tableLogHeights = hs') {st : Stacking} {t : Builder}
    (run : (Stacking.new memory heights l).run s = some (st, t)) :
    ∀ w, Agrees w t → StackingHonest w st ∧
      ∀ (c : Nat) (b : Block), st.columns[c]? = some (some b) → eval w b.power = gpow b.index := by
  obtain ⟨st', t', run', -, -, -, -, -, blocksOf⟩ := stacking_blocks_replay hs window push hm hh memoryReads
    heightsReads fits (stacking_replay hs honest window push pull hm hh heightCount memoryValue heightValues
      memoryReads heightsReads fits)
  rw [run] at run'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run')
  intro w hw
  have sb := blocksOf w hw code rows lc built sameBytecode sameHeights
  have parts := stacking_parts hs hm hh run
  let V := kappaValue m hs'
  have values : ∀ k kappa, st.kappas[k]? = some kappa → kappa.oneHot.value = V k := fun k kappa found =>
    (parts.values k kappa found).trans (by rw [memoryValue, heightValues])
  -- The column blocks, through `columns_read` at blocks whose powers are the constants `x^index`.
  have columns : ∀ (c : Nat) (b : Block), st.columns[c]? = some (some b) → eval w b.power = gpow b.index := by
    obtain ⟨blocks, total, byColumn, rest, qk, height, laid, nextRun, qkAt, heightAt, shapes, -, -⟩ := parts.stacked
    let f : Block → Block := fun b => { b with power := .constant (gpow b.index) }
    have heightValue : hs'.getD opKeccak 0 = height.value := by
      rw [← heightValues]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, heightAt]
    have each : List.Forall₂ (ColumnBlock w (f qk) (hs'.getD opKeccak 0)) (byColumn.map (Option.map f)).zipIdx
        (st.columns.map (Option.map f)) := by
      rw [List.zipIdx_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine shapes.imp fun {y column} ⟨kept, none_, slots⟩ => ⟨fun block e => ?_, fun e slot => ?_,
        fun slot e inSlot => ?_⟩
      · obtain ⟨b0, h0, rfl⟩ := Option.map_eq_some_iff.mp e
        rw [kept b0 h0]
        rfl
      · rw [none_ (Option.map_eq_none_iff.mp e) slot]
        rfl
      · obtain ⟨power, hc⟩ := slots slot (Option.map_eq_none_iff.mp e) inSlot
        refine ⟨_, by rw [hc]; rfl, rfl, ?_⟩
        simp only [f, eval_constant, heightValue, gpow, pow_add]
    have fake := columns_read (w := w) (m := m) (hs := hs') (blocks := blocks.map f)
      (by rw [List.map_map]; exact laid.1)
      (by
        have := laidOut_index laid values
        rw [List.map_map]
        simp only [Function.comp_def, f, eval_constant]
        rw [← this, List.map_map]
        rfl)
      (nextBlocks_map f _ nextRun) (by
        have e : byColumn[qkeccak]? = some (some qk) := Option.join_eq_some_iff.mp qkAt
        simp [List.getElem?_map, e]) each
    have real := sb.columns
    rw [stock_placements built, sameBytecode, sameHeights] at real
    intro c b hb
    obtain ⟨p, hp, rb⟩ := forall₂_getElem? real hb
    obtain ⟨p', hp', rf⟩ := forall₂_getElem? fake (show (st.columns.map (Option.map f))[c]? = some (some (f b)) by
      simp [List.getElem?_map, hb])
    rw [hp, Option.some_inj] at hp'
    subst hp'
    cases rb with
    | some rb =>
      cases rf with
      | some rf =>
        rw [rb.2]
        simpa [f] using rf.2.symm
  have pullPush : (tables.map (·.flushes.pull.length)).sum = (tables.map (·.flushes.push.length)).sum := by decide
  refine ⟨⟨fun source kappa found k hk low high _ => ?_, fun source kappa found => ?_, fun b mem => ?_,
    fun side b mem => ?_⟩, columns⟩
  · obtain ⟨-, masks, -⟩ := sb.kappas source kappa found
    have at' := congrArg (·[k]?) masks
    have hHigh : k < kappa.oneHot.high := high
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_range hHigh, Option.map_some,
      Option.some_inj] at at'
    rw [at', values source kappa found]
  · rw [(sb.kappas source kappa found).2.2, values source kappa found]
  · simp only [stackedBlocks, committedBlocks, List.mem_map, List.mem_filter, List.mem_filterMap] at mem
    obtain ⟨⟨c, b'⟩, ⟨⟨⟨x, index⟩, hx, e⟩, -⟩, rfl⟩ := mem
    obtain ⟨block, rfl, e'⟩ := Option.map_eq_some_iff.mp e
    cases e'
    obtain ⟨lt, h⟩ := List.mem_zipIdx' hx
    exact columns _ _ (by rw [List.getElem?_eq_getElem lt, h])
  · match side, mem with
    | ⟨0, _⟩, mem =>
      obtain ⟨total, laid, -⟩ := parts.push
      have reads := sb.push
      rw [stockPush_closed built] at reads
      simp only [sameBytecode, sameHeights, ← push] at reads
      exact side_honest laid values reads b mem
    | ⟨1, _⟩, mem =>
      obtain ⟨total, laid⟩ := parts.count
      have reads := sb.count
      rw [stockCount_closed built] at reads
      simp only [sameBytecode, sameHeights, ← push] at reads
      rw [pull, pullPush, ← push] at laid
      exact side_honest laid values reads b mem

end VerifierCircuit.Proof
