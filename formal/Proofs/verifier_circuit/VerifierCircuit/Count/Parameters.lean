module

public import VerifierCircuit.Statement
public import VerifierCircuit.Count.Placements
public import VerifierCircuit.Count.Bus
public import VerifierCircuit.Count.Whir
public import VerifierCircuit.Count.Merkle
import VerifierCircuit.Proof.SizesUClass
import VerifierCircuit.Proof.BusOffsetsRange
import Mathlib.Tactic.IntervalCases

/-!
# The parameters of an admitted range

The layout of each admitted program of at most `2^27` instructions, and the WHIR ladder of each stack range at the four
rates, have bounded sizes. Each bound is a small closed table, checked by `decide`.
-/

@[expose] public section

namespace VerifierCircuit.Count

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Proof

/-- The bounds of the layout `l` of the range `r` that the counts read. -/
structure LayoutBounds (r : Range) (l : LeanVM.Protocol.Verifier.Layout) : Prop where
  logBytecode : l.logBytecode ≤ 27
  stackLog : l.stackLog ≤ 30
  heightsLength : l.tableLogHeights.length = LeanVM.Protocol.Verifier.tables.length
  heights : ∀ h ∈ l.tableLogHeights, h ≤ 30
  range : RangeBounded r
  stacking : stackingCost l ≤ ⟨48696, 0, 0⟩
  placements : placementsCost l ≤ ⟨52240, 0, 0⟩
  columns : (columnKappaSources l.logBytecode).length ≤ 256
  pushSide : (sideSources l).1.length ≤ 256
  countSide : (sideSources l).2.length ≤ 256
  groups : runs (stackedSources l) + 1 ≤ 11
  kappas : (stackingSources l).eraseDups.length ≤ 11
  sideRuns : max (runs (sideSources l).1) (runs (sideSources l).2) ≤ 11
  sideLength : max (sideSources l).1.length (sideSources l).2.length ≤ 60
  bus : ∀ k ≤ 30, busCost l k ≤ ⟨40000, 0, 0⟩
  blocks : BlocksWithin l 2
  balance : busBalanceCost l 30 32 LeanVM.Protocol.Verifier.tables.length ⟨40000, 0, 0⟩ 60 2 ≤ ⟨157932, 1754, 0⟩
  table : tableCost LeanVM.Protocol.Verifier.tables LeanVM.Protocol.Verifier.tables.length 30 32 (formsBound l) 2 3 ≤
      ⟨17245, 384, 0⟩

/-- The 6 tables have at most 137 columns each. -/
theorem tables_bounds : LeanVM.Protocol.Verifier.tables.length = 6 ∧ ∀ t ∈ LeanVM.Protocol.Verifier.tables, t.width ≤ 137 := by
  decide +kernel

private theorem logBytecode_eq {p : LeanIsaProgram} {r : Range} {l : LeanVM.Protocol.Verifier.Layout}
    (hr : r.layout (bytecodeWords p) = some l) : l.logBytecode = p.logSize := by
  obtain ⟨-, -, -, -, top, built, rfl⟩ := range_layout_facts hr
  obtain ⟨n, hn, -, -, -, -, -, -, -, -, -, eq, -⟩ := buildLayout_parts built
  have length : (bytecodeWords p).length = 2 ^ (p.logSize + 4) := by
    simp [bytecodeWords, List.length_flatMap, pow_add]
    omega
  rw [LeanVM.Protocol.Verifier.log2Strict, length] at hn
  split at hn
  · cases hn
    change top.logBytecode = _
    simp [eq, bitLength, LeanVM.Protocol.Verifier.busBits]
  · contradiction

private theorem largest_le {start stop v : Nat} {p : Nat → Bool}
    (h : ((List.range' start (stop + 1 - start)).takeWhile p).getLast? = some v) : v ≤ stop := by
  have := List.mem_range'_1.mp ((List.takeWhile_sublist _).subset (List.mem_of_getLast? h))
  omega

private theorem ofCapacity_bounded {code : List K} {cap : Nat} {r : Range} (hr : Range.ofCapacity code cap = some r) :
    RangeBounded r := by
  unfold Range.ofCapacity at hr
  simp only [guard, bind] at hr
  obtain ⟨_, h₁, hr⟩ := Option.bind_eq_some_iff.mp hr
  split_ifs at h₁
  obtain ⟨M, hM, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨HS, hHS, hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  have each := option_mapM (Q := fun _ height ↦ height ≤ 30) (fun _ _ h ↦ largest_le h) _ _ hHS
  refine ⟨largest_le hM, rfl, rfl, fun t ↦ ?_⟩
  simp only [List.getElem!_eq_getElem?_getD]
  cases h : HS[t]? with
  | none => simp
  | some v => obtain ⟨_, _, hv⟩ := each.2 v (List.mem_of_getElem? h); simpa using hv

/-- Each bus block of the tables holds the tuple of a flush of its table. -/
private theorem busBlocks_mem (hs rows : List Nat) :
    ∀ b ∈ (LeanVM.Protocol.Verifier.busBlocks hs rows).1 ++ (LeanVM.Protocol.Verifier.busBlocks hs rows).2.1 ++
        (LeanVM.Protocol.Verifier.busBlocks hs rows).2.2,
      ∃ t ∈ LeanVM.Protocol.Verifier.tables, b.coordinates ∈ t.flushes.push ++ t.flushes.pull ++
        t.countColumns.map fun c ↦ [LeanVM.Protocol.Verifier.Form.col c] := by
  intro b hb
  simp only [LeanVM.Protocol.Verifier.busBlocks, List.mem_append, List.mem_flatMap, List.mem_map] at hb
  rcases hb with (⟨⟨t, h, n⟩, hx, c, hc, rfl⟩ | ⟨⟨t, h, n⟩, hx, c, hc, rfl⟩) | ⟨⟨t, h, n⟩, hx, c, hc, rfl⟩
  all_goals refine ⟨t, (List.of_mem_zip hx).1, ?_⟩
  · simp [hc]
  · simp [hc]
  · exact List.mem_append_right _ (List.mem_map_of_mem hc)

private theorem keccak_sizes : LeanVM.Protocol.Verifier.keccakOutputWords = 36 ∧
    LeanVM.Protocol.Verifier.keccakInputWords = 27 ∧ LeanVM.Protocol.Verifier.keccakCounts = 30 := by decide +kernel

private theorem countColumns_lengths : LeanVM.Protocol.Verifier.tables.map (·.countColumns.length) = [4, 4, 2, 4, 4,
                                                                                                       31] := by
  simp [LeanVM.Protocol.Verifier.tables, LeanVM.Protocol.Verifier.Table.countColumns,
         LeanVM.Protocol.Verifier.arithColumns, LeanVM.Protocol.Verifier.setColumns,
    LeanVM.Protocol.Verifier.derefColumns, LeanVM.Protocol.Verifier.jumpColumns,
        LeanVM.Protocol.Verifier.keccakColumns, LeanVM.Protocol.Verifier.keccakHead, LeanVM.Protocol.Verifier.laneNames,
    LeanVM.Protocol.Verifier.decimalNumeral, keccak_sizes, List.range_succ]

private theorem countSources : (LeanVM.Protocol.Verifier.tables.flatMap fun t =>
    List.replicate t.countColumns.length ((2 + t.opcode, 0) : Source)) =
    List.replicate 4 (2, 0) ++ List.replicate 4 (3, 0) ++ List.replicate 2 (4, 0) ++ List.replicate 4 (5, 0) ++
      List.replicate 4 (6, 0) ++ List.replicate 31 (7, 0) := by
  simp [LeanVM.Protocol.Verifier.tables, LeanVM.Protocol.Verifier.Table.countColumns,
         LeanVM.Protocol.Verifier.arithColumns, LeanVM.Protocol.Verifier.setColumns,
    LeanVM.Protocol.Verifier.derefColumns, LeanVM.Protocol.Verifier.jumpColumns,
        LeanVM.Protocol.Verifier.keccakColumns, LeanVM.Protocol.Verifier.keccakHead, LeanVM.Protocol.Verifier.laneNames,
    LeanVM.Protocol.Verifier.decimalNumeral, keccak_sizes, List.range_succ, LeanVM.Protocol.Verifier.opXor,
        LeanVM.Protocol.Verifier.opMul, LeanVM.Protocol.Verifier.opSet,
    LeanVM.Protocol.Verifier.opDeref, LeanVM.Protocol.Verifier.opJump, LeanVM.Protocol.Verifier.opKeccak]

private theorem busBlocks_lengths (hs rows : List Nat) (hh : hs.length = LeanVM.Protocol.Verifier.tables.length) (hr :
                                                                                                                   rows.length = LeanVM.Protocol.Verifier.tables.length) : (LeanVM.Protocol.Verifier.busBlocks hs rows).1.length = 55 ∧ (LeanVM.Protocol.Verifier.busBlocks hs rows).2.1.length = 55 ∧ (LeanVM.Protocol.Verifier.busBlocks hs rows).2.2.length = 49 := by
  have z : (LeanVM.Protocol.Verifier.tables.zip (hs.zip rows)).map Prod.fst = LeanVM.Protocol.Verifier.tables :=
    List.map_fst_zip (by simp; omega)
  have sums : (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum = 55 ∧
      (LeanVM.Protocol.Verifier.tables.map (·.flushes.pull.length)).sum = 55 ∧ (LeanVM.Protocol.Verifier.tables.map
                                                                                 (·.countColumns.length)).sum = 49 := by
    rw [countColumns_lengths]; decide +kernel
  simp only [LeanVM.Protocol.Verifier.busBlocks, List.length_flatMap, List.length_map]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sums.1]; conv_rhs => rw [← z]
    simp [List.map_map, Function.comp_def]
  · rw [← sums.2.1]; conv_rhs => rw [← z]
    simp [List.map_map, Function.comp_def]
  · rw [← sums.2.2]; conv_rhs => rw [← z]
    simp [List.map_map, Function.comp_def]

/-- The coordinates of the push and pull bus blocks of the tables. -/
def flushCoordinates : List (List LeanVM.Protocol.Verifier.Form) :=
  LeanVM.Protocol.Verifier.tables.flatMap (·.flushes.push) ++ LeanVM.Protocol.Verifier.tables.flatMap (·.flushes.pull)

/-- The push and pull bus blocks of each layout have the coordinates `flushCoordinates`, and each count block holds
one column. -/
private theorem busBlocks_coordinates (hs rows : List Nat) (hh : hs.length = LeanVM.Protocol.Verifier.tables.length)
    (hr : rows.length = LeanVM.Protocol.Verifier.tables.length) : ((LeanVM.Protocol.Verifier.busBlocks hs rows).1 ++
                                                                    (LeanVM.Protocol.Verifier.busBlocks hs
                                                                        rows).2.1).map (·.coordinates) =
                                                                            flushCoordinates ∧ ∀ b ∈
                                                                                (LeanVM.Protocol.Verifier.busBlocks hs
                                                                                    rows).2.2, ∃ c, b.coordinates =
                                                                                        [LeanVM.Protocol.Verifier.Form.col c] := by
  have z : (LeanVM.Protocol.Verifier.tables.zip (hs.zip rows)).map Prod.fst = LeanVM.Protocol.Verifier.tables :=
    List.map_fst_zip (by simp; omega)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · simp only [flushCoordinates, LeanVM.Protocol.Verifier.busBlocks, List.map_append, List.map_flatMap, List.map_map,
      Function.comp_def]
    conv_rhs => rw [← z]
    simp [List.flatMap_map]
  · simp only [LeanVM.Protocol.Verifier.busBlocks, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨⟨t, h, n⟩, -, c, -, rfl⟩ := hb
    exact ⟨c, rfl⟩

private theorem flush_sums :
    (flushCoordinates.map fun cs ↦ 2 * (cs.map (·.terms.length)).sum + (1 + (cs.map (·.terms.length)).sum) * (2 + 5) +
      8).sum = 11064 ∧ (flushCoordinates.map fun cs ↦ 1 + (cs.map (·.terms.length)).sum).sum = 1156 := by
  decide +kernel

/-- The layout of each admitted program of at most `2^27` instructions has the bounds of `LayoutBounds`. -/
theorem layout_bounds {p : LeanIsaProgram} {cap : Security.Pi1.Capacity} {r : Range} {l :
                                                                                          LeanVM.Protocol.Verifier.Layout}
    (hlog : p.logSize ≤ 27) (hr : Range.ofCapacity (bytecodeWords p) cap = some r)
    (hl : r.layout (bytecodeWords p) = some l) : LayoutBounds r l := by
  have hb : l.logBytecode ≤ 27 := logBytecode_eq hl ▸ hlog
  have window := range_layout_window hl
  obtain ⟨-, -, -, -, top, built, eq⟩ := range_layout_facts hl
  obtain ⟨_, _, -, -, -, -, rowsBounded, rowsLength, heights, -, -, -, blocks⟩ := buildLayout_parts built
  have floors : LeanVM.Protocol.Verifier.tableLogFloors.length = LeanVM.Protocol.Verifier.tables.length := by decide
  have heightsLength : l.tableLogHeights.length = LeanVM.Protocol.Verifier.tables.length := by
    rw [eq, heights, List.length_zipWith, rowsLength, floors, Nat.min_self]
  have lblocks : (l.push, l.pull, l.count) = LeanVM.Protocol.Verifier.busBlocks l.tableLogHeights
      (r.high.tableLogHeights.map (2 ^ ·)) := by rw [eq]; exact blocks
  obtain ⟨hpush, hpull, hcount⟩ := busBlocks_lengths _ _ heightsLength rowsLength
  obtain ⟨coordinates, columns⟩ := busBlocks_coordinates _ _ heightsLength rowsLength
  simp only [← lblocks] at hpush hpull hcount coordinates columns
  have hcol : ∀ c, (LeanVM.Protocol.Verifier.Form.col c).terms.length = 1 := fun c ↦ by simp
                                                                                         [LeanVM.Protocol.Verifier.Form.col]
  have countSum : ∀ f : LeanVM.Protocol.Verifier.BusBlock → Nat, (∀ b ∈ l.count, f b = f ⟨0, 0,
                                                                                           [LeanVM.Protocol.Verifier.Form.col 0], 0⟩) → (l.count.map f).sum = 49 * f ⟨0, 0, [LeanVM.Protocol.Verifier.Form.col 0], 0⟩ := fun f hf ↦ by
    rw [List.map_congr_left hf, List.map_const', List.sum_replicate, hcount, smul_eq_mul]
  have hgates : ((l.push ++ l.pull ++ l.count).map (blockGates 2)).sum = 12240 := by
    rw [List.map_append, List.sum_append, countSum _ fun b hb ↦ by
      obtain ⟨c, hc⟩ := columns b hb; simp [blockGates, termCount, hc, hcol]]
    have e : (l.push ++ l.pull).map (blockGates 2) = ((l.push ++ l.pull).map (·.coordinates)).map fun cs ↦
        2 * (cs.map (·.terms.length)).sum + (1 + (cs.map (·.terms.length)).sum) * (2 + 5) + 8 := by
      rw [List.map_map]; rfl
    rw [e, coordinates, flush_sums.1]
    simp [blockGates, termCount, hcol]
  have hforms : formsBound l = 1254 := by
    rw [formsBound, List.map_append, List.sum_append, countSum _ fun b hb ↦ by
      obtain ⟨c, hc⟩ := columns b hb; simp [termCount, hc, hcol]]
    have e : (l.push ++ l.pull).map (fun b ↦ 1 + termCount b) = ((l.push ++ l.pull).map (·.coordinates)).map fun cs ↦
        1 + (cs.map (·.terms.length)).sum := by
      rw [List.map_map]; rfl
    rw [e, coordinates, flush_sums.2]
    simp [termCount, hcol]
  have src : (columnKappaSources l.logBytecode).length = 210 ∧ (stackedSources l).length = 108 ∧
      (sideSources l).1.length = 58 ∧
      (sideSources l).2.length = 49 ∧ runs (stackedSources l) = 9 ∧ runs (sideSources l).1 = 9 ∧
      runs (sideSources l).2 = 6 ∧ (stackingSources l).eraseDups.length ≤ 10 := by
    simp only [stackedSources, sideSources, stackingSources, blockKappaSources, countSources, hpush, hpull]
    generalize l.logBytecode = b at hb ⊢
    revert b; decide +kernel
  obtain ⟨hcolumns, hstacked, hside1, hside2, hruns0, hruns1, hruns2, hkappas⟩ := src
  have hslots : slotColumns l = 39 := by rw [slotColumns, hcolumns]; decide +kernel
  have flushed : ∀ t ∈ LeanVM.Protocol.Verifier.tables, ∀ cs ∈ t.flushes.push ++ t.flushes.pull,
      ∀ c ∈ cs, ∀ x ∈ c.terms, x.1.length ≤ 2 := by decide +kernel
  have flushes : ∀ t ∈ LeanVM.Protocol.Verifier.tables, ∀ cs ∈ t.flushes.push ++ t.flushes.pull ++ t.countColumns.map
      (fun c ↦ [LeanVM.Protocol.Verifier.Form.col c]), ∀ c ∈ cs, ∀ x ∈ c.terms, x.1.length ≤ 2 := by
    intro t ht cs hcs
    rcases List.mem_append.mp hcs with hcs | hcs
    · exact flushed t ht cs hcs
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hcs
      simp [LeanVM.Protocol.Verifier.Form.col]
  have max1 : max 58 49 = 58 := rfl
  have max2 : max 9 6 = 9 := rfl
  refine ⟨hb, window.1.2, heightsLength, fun h hh ↦ ?_, ofCapacity_bounded hr, ?_, ?_, by omega, by omega, by omega,
    by omega, by omega, by simp only [hruns1, hruns2, max2]; omega, by simp only [hside1, hside2, max1]; omega,
    fun k hk ↦ ?_, fun b mem c hc t ht ↦ ?_, ?_, ?_⟩
  · rw [eq, heights] at hh
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hh
    simp only [List.getElem_zipWith]
    have hrow := List.all_eq_true.mp rowsBounded _
      (List.getElem_mem (l := r.high.tableLogHeights.map (2 ^ ·)) (n := i)
        (by simp only [List.length_zipWith, List.length_map] at hi ⊢; omega))
    have low : ∀ x ∈ LeanVM.Protocol.Verifier.tableLogFloors, x ≤ 30 := by decide
    exact max_le ((Proof.log2Ceil_le _ _).mpr (by simpa using hrow)) (low _ (List.getElem_mem _))
  · simp only [stackingCost, layOutCost, hstacked, hside1, hside2, hruns0, hruns1, hruns2, hslots]
    sizes_le
  · simp only [placementsCost, hruns0, hruns1, hruns2, hstacked, hside1, hside2]
    sizes_le
  · simp only [busCost, sideBlocks, atCost, weightCost, hruns1, hruns2, hside1, hside2, max1, max2]
    sizes_le
  · obtain ⟨t', ht', hc'⟩ := busBlocks_mem _ _ b (by rw [← lblocks]; exact mem)
    exact flushes t' ht' _ hc' c hc t ht
  · unfold busBalanceCost
    rw [hgates, Sizes.le_def]
    decide +kernel
  · rw [hforms, Sizes.le_def]
    decide +kernel

/-- The configurations of the stack logs `low..=high` at the rates `1..=4`, as `Counts.new` makes them. -/
def grid (low high : Nat) : Option (List (List Whir.Config)) :=
  (List.range' low (high + 1 - low)).mapM fun k => (List.range' 1 4).mapM fun r => do
    return (⟨k, ← LeanVM.Parameters.Whir.ladder k r⟩ : Whir.Config)

/-- The hash units of the pool of a ladder with these configurations (the `units` of `Ladder.pool`). -/
def poolNodes (c : Whir.Config) : Nat :=
  ((List.range c.folds.length).map fun level =>
    let height := c.logN - (c.folds.take (level + 1)).sum + c.logInvRates[level]!
    ((List.range height).map fun depth => min (2 ^ depth) c.queries[level]!).sum).sum

/-- The sizes of a Merkle opening of a level with the list lengths `l`. -/
def openBound (l : LevelSizes) : Sizes :=
  openingCost l.queries l.heights 64 (max 64 (3 * 2 ^ l.count)) (2 ^ l.count • ⟨4, 0, 0⟩)

/-- The sizes of the close of the pool of a ladder with the list lengths `s` and `units` hash units. -/
def closeBound (s : WhirSizes) (units : Nat) : Sizes :=
  let q := (s.levels.map (·.queries)).sum
  closeCost q ⟨units, units + s.levels.length + 1, q + 1⟩

/-- The facts of `ladder_bounds` but the pool for one pair of stack logs, as a kernel check. -/
private def ladderCheck (low high : Nat) : Bool :=
  match grid low high with
  | none => true
  | some configs => configs.isEmpty ||
    match ladderSizes low 1 64 configs with
    | none => false
    | some s => s.levels.all (fun l => 0 < l.low && 1 ≤ l.queries) && s.high ≤ 30 &&
      let w := whirCost s openBound 0 (closeBound s 7000)
      w.gates ≤ 1250000 && w.calls ≤ 11000 && w.records ≤ 15000 && s.lanes ≤ 64 &&
      let n := newCost s
      n.gates ≤ 210000 && n.calls ≤ 0 && n.records ≤ 0

private theorem ladderCheck_true : ∀ high < 31, ∀ low < 31, ladderCheck low high = true := by
  intro high h
  interval_cases high <;> decide +kernel

private theorem poolNodes_le : ∀ k < 31, ∀ r < 5,
    (LeanVM.Parameters.Whir.ladder k r).all (fun ls => poolNodes ⟨k, ls⟩ ≤ 7000) = true := by
  decide +kernel

private theorem mem_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by cases h; cases hy
  | x :: xs, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hzs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hz⟩
    · obtain ⟨x', hx', h'⟩ := mem_of_mapM hzs y hy
      exact ⟨x', List.mem_cons_of_mem x hx', h'⟩

theorem ladder_bounds {low high : Nat} {configs : List (List Whir.Config)} (hhigh : high ≤ 30)
    (hne : configs ≠ []) (hg : grid low high = some configs) :
    (∀ c ∈ configs.flatten, poolNodes c ≤ 7000) ∧
    ∃ s, ladderSizes low 1 64 configs = some s ∧ (∀ l ∈ s.levels, 0 < l.low ∧ 1 ≤ l.queries) ∧
      s.high ≤ 30 ∧ whirCost s openBound 0 (closeBound s 7000) ≤ ⟨1250000, 11000, 15000⟩ ∧ s.lanes ≤ 64 ∧
      newCost s ≤ ⟨210000, 0, 0⟩ := by
  have hlow : low ≤ high := by
    refine Nat.le_of_not_lt fun h => hne ?_
    rw [grid, show high + 1 - low = 0 by omega] at hg
    exact (Option.some.inj hg).symm
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨row, hrow, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨k, hk, hrow⟩ := mem_of_mapM hg row hrow
    obtain ⟨r, hr, hc⟩ := mem_of_mapM hrow c hc
    obtain ⟨ls, hls, rfl⟩ : ∃ ls, LeanVM.Parameters.Whir.ladder k r = some ls ∧ ⟨k, ls⟩ = c := by
      simpa [Option.bind_eq_some_iff] using hc
    have := poolNodes_le k (by simp at hk; omega) r (by simp at hr; omega)
    simpa [hls] using this
  · have h := ladderCheck_true high (by omega) low (by omega)
    simp only [ladderCheck, hg, List.isEmpty_eq_false_iff.mpr hne, Bool.false_or] at h
    split at h
    · simp at h
    · rename_i s hs
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hl, hh⟩, ⟨⟨⟨w1, w2⟩, w3⟩, hlanes⟩, ⟨n1, n2⟩, n3⟩ := h
      exact ⟨s, hs, hl, hh, ⟨w1, w2, w3⟩, hlanes, n1, n2, n3⟩

end VerifierCircuit.Count

end
