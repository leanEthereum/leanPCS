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

/-- The gate budget of the stacking of an admitted layout. The source lengths and runs of `layout_bounds` give at most
52,272 gates, a margin of 728. -/
def stackingBudget : Sizes := ⟨53000, 0, 0⟩

/-- The gate budget of the placements of an admitted layout. The source lengths and runs of `layout_bounds` give at
most 53,592 gates, a margin of 408. -/
def placementsBudget : Sizes := ⟨54000, 0, 0⟩

/-- The bounds of the layout `l` of the range `r` that the counts read. -/
structure LayoutBounds (r : Range) (l : LeanVM.Protocol.Verifier.Layout) : Prop where
  logBytecode : l.logBytecode ≤ 27
  stackLog : l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack
  heightsLength : l.tableLogHeights.length = LeanVM.Protocol.Verifier.tables.length
  heights : ∀ h ∈ l.tableLogHeights, h ≤ 30
  range : RangeBounded r
  stacking : stackingCost l ≤ stackingBudget
  placements : placementsCost l ≤ placementsBudget
  columns : (columnKappaSources l.logBytecode).length ≤ 256
  pushSide : (sideSources l).1.length ≤ 256
  countSide : (sideSources l).2.length ≤ 256
  groups : runs (stackedSources l) + 1 ≤ 11
  kappas : (stackingSources l).eraseDups.length ≤ 11
  sideRuns : max (runs (sideSources l).1) (runs (sideSources l).2) ≤ 11
  sideLength : max (sideSources l).1.length (sideSources l).2.length ≤ 60
  bus : ∀ k ≤ 32, busCost l k ≤ ⟨40000, 0, 0⟩
  blocks : BlocksWithin l 2
  balance : busBalanceCost l 32 32 LeanVM.Protocol.Verifier.tables.length ⟨40000, 0, 0⟩ 60 2 ≤ ⟨161000, 2000, 0⟩
  table : tableCost LeanVM.Protocol.Verifier.tables LeanVM.Protocol.Verifier.tables.length 30 32 (formsBound l) 2 3 ≤
      ⟨17245, 384, 0⟩

/-- The 6 tables have at most 137 columns each. -/
theorem tables_bounds : LeanVM.Protocol.Verifier.tables.length = 6 ∧
    ∀ t ∈ LeanVM.Protocol.Verifier.tables, t.width ≤ 137 := by
  decide +kernel

private theorem bytecodeWords_length (p : LeanIsaProgram) : (bytecodeWords p).length = 2 ^ (p.logSize + 4) := by
  simp only [bytecodeWords, List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate, smul_eq_mul, pow_add]
  omega

private theorem logBytecode_eq {p : LeanIsaProgram} {r : Range} {l : LeanVM.Protocol.Verifier.Layout}
    (hr : r.layout (bytecodeWords p) = some l) : l.logBytecode = p.logSize := by
  obtain ⟨-, -, -, -, top, built, rfl⟩ := range_layout_facts hr
  obtain ⟨n, hn, -, -, -, -, -, -, -, -, -, eq, -⟩ := buildLayout_parts built
  have length := bytecodeWords_length p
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
      8).sum = 11022 ∧ (flushCoordinates.map fun cs ↦ 1 + (cs.map (·.terms.length)).sum).sum = 1150 := by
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
  obtain ⟨hpush, hpull, hcount⟩ := busBlocks_length_sums _ _ heightsLength rowsLength
  rw [busBlock_totals.1] at hpush; rw [busBlock_totals.2.1] at hpull; rw [busBlock_totals.2.2] at hcount
  obtain ⟨coordinates, columns⟩ := busBlocks_coordinates _ _ heightsLength rowsLength
  simp only [← lblocks] at hpush hpull hcount coordinates columns
  have hcol : ∀ c, (LeanVM.Protocol.Verifier.Form.col c).terms.length = 1 := fun c ↦ by simp
      [LeanVM.Protocol.Verifier.Form.col]
  have countSum : ∀ f : LeanVM.Protocol.Verifier.BusBlock → Nat, (∀ b ∈ l.count, f b = f ⟨0, 0,
      [LeanVM.Protocol.Verifier.Form.col 0], 0⟩) →
      (l.count.map f).sum = 49 * f ⟨0, 0, [LeanVM.Protocol.Verifier.Form.col 0], 0⟩ := fun f hf ↦ by
    rw [List.map_congr_left hf, List.map_const', List.sum_replicate, hcount, smul_eq_mul]
  have hgates : ((l.push ++ l.pull ++ l.count).map (blockGates 2)).sum = 12198 := by
    rw [List.map_append, List.sum_append, countSum _ fun b hb ↦ by
      obtain ⟨c, hc⟩ := columns b hb; simp [blockGates, termCount, hc, hcol]]
    have e : (l.push ++ l.pull).map (blockGates 2) = ((l.push ++ l.pull).map (·.coordinates)).map fun cs ↦
        2 * (cs.map (·.terms.length)).sum + (1 + (cs.map (·.terms.length)).sum) * (2 + 5) + 8 := by
      rw [List.map_map]; rfl
    rw [e, coordinates, flush_sums.1]
    simp [blockGates, termCount, hcol]
  have hforms : formsBound l = 1248 := by
    rw [formsBound, List.map_append, List.sum_append, countSum _ fun b hb ↦ by
      obtain ⟨c, hc⟩ := columns b hb; simp [termCount, hc, hcol]]
    have e : (l.push ++ l.pull).map (fun b ↦ 1 + termCount b) = ((l.push ++ l.pull).map (·.coordinates)).map fun cs ↦
        1 + (cs.map (·.terms.length)).sum := by
      rw [List.map_map]; rfl
    rw [e, coordinates, flush_sums.2]
    simp [termCount, hcol]
  have src : (columnKappaSources l.logBytecode).length = 208 ∧ (stackedSources l).length = 106 ∧
      (sideSources l).1.length = 60 ∧
      (sideSources l).2.length = 49 ∧ runs (stackedSources l) = 9 ∧ runs (sideSources l).1 = 10 ∧
      runs (sideSources l).2 = 6 ∧ (stackingSources l).eraseDups.length ≤ 11 := by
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
  have max1 : max 60 49 = 60 := rfl
  have max2 : max 10 6 = 10 := rfl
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
  · simp only [stackingCost, stackingBudget, layOutCost, hstacked, hside1, hside2, hruns0, hruns1, hruns2, hslots]
    sizes_le
  · simp only [placementsCost, placementsBudget, hruns0, hruns1, hruns2, hstacked, hside1, hside2]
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

/-- The bound of `poolNodes` at each stack log and rate. The largest value is 7,655, at stack log 32 and rate 1, a
margin of 345. -/
def poolBound : Nat := 8000

example : (LeanVM.Parameters.Whir.ladder 32 1).map (fun ls => poolNodes ⟨32, ls⟩) = some 7655 := by decide +kernel

/-- The sizes of a Merkle opening of a level with the list lengths `l`. -/
def openBound (l : LevelSizes) : Sizes :=
  openingCost l.queries l.heights 64 (max 64 (3 * 2 ^ l.count)) (2 ^ l.count • ⟨4, 0, 0⟩)

/-- The sizes of the close of the pool of a ladder with the list lengths `s` and `units` hash units. -/
def closeBound (s : WhirSizes) (units : Nat) : Sizes :=
  let q := (s.levels.map (·.queries)).sum
  closeCost q ⟨units, units + s.levels.length + 1, q + 1⟩

/-- The facts of `ladder_bounds` but the pool for the configurations `configs` from the stack log `low`, as a kernel
check. -/
private def ladderCheck (low : Nat) (configs : List (List Whir.Config)) : Bool :=
  match ladderSizes low 1 64 configs with
  | none => false
  | some s => s.levels.all (fun l => 0 < l.low && 1 ≤ l.queries) && s.high ≤ 32 &&
    let w := whirCost s openBound 0 (closeBound s poolBound)
    w.gates ≤ 1250000 && w.calls ≤ 12000 && w.records ≤ 17000 && s.lanes ≤ 64 &&
    let n := newCost s
    n.gates ≤ 260000 && n.calls ≤ 0 && n.records ≤ 0

/-- `ladderCheck` for each range `low..=high` of the stack logs `16..=32`. The ranges share the configurations of one
grid. -/
private def ladderChecks : Bool :=
  match grid 16 32 with
  | none => false
  | some g => (List.range' 16 17).all fun high => (List.range' 16 (high - 15)).all fun low =>
    ladderCheck low ((g.take (high - 15)).drop (low - 16))

private theorem ladderChecks_true : ladderChecks = true := by
  decide +kernel

/-- The grid of the stack logs `low..=high` is a part of the grid of the stack logs `16..=32`. -/
private theorem grid_part {low high : Nat} {g : List (List Whir.Config)} (hg : grid 16 32 = some g)
    (h16 : 16 ≤ low) (hlow : low ≤ high) (h32 : high ≤ 32) :
    grid low high = some ((g.take (high - 15)).drop (low - 16)) := by
  obtain ⟨a, rfl⟩ : ∃ a, low = 16 + a := ⟨low - 16, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, high + 1 - (16 + a) = b := ⟨_, rfl⟩
  unfold grid at hg ⊢
  rw [show 32 + 1 - 16 = a + (b + (32 - high)) by omega, ← List.range'_append_1, ← List.range'_append_1,
    show 16 + a + b = high + 1 by omega, List.mapM_append, List.mapM_append] at hg
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
  obtain ⟨x, hx, yz, ⟨y, hy, z, -, rfl⟩, rfl⟩ := hg
  have lx := (option_mapM (Q := fun _ _ => True) (fun _ _ _ => trivial) _ _ hx).1
  have ly := (option_mapM (Q := fun _ _ => True) (fun _ _ _ => trivial) _ _ hy).1
  rw [List.length_range'] at lx ly
  rw [hb, show high - 15 = x.length + y.length by omega, show 16 + a - 16 = x.length by omega,
    ← List.append_assoc, List.take_left' List.length_append, List.drop_left]
  exact hy

/-- The grid of a nonempty range starts at an admissible stack log. -/
private theorem low_admitted {low high : Nat} {configs : List (List Whir.Config)} (hlow : low ≤ high)
    (hg : grid low high = some configs) : 16 ≤ low := by
  refine Nat.le_of_not_lt fun h => ?_
  have none : LeanVM.Parameters.Whir.ladder low 1 = none := by
    simp [LeanVM.Parameters.Whir.ladder, LeanVM.Parameters.Whir.Admissible,
      Nat.not_le.mpr (show low < LeanVM.Parameters.Whir.minLogStack from h)]
  rw [grid, show high + 1 - low = (high - low) + 1 by omega, List.range'_succ (s := low), List.mapM_cons,
    show List.range' 1 4 = 1 :: List.range' 2 3 from rfl, List.mapM_cons] at hg
  simp [none] at hg

private theorem poolNodes_le : ∀ k < 33, ∀ r < 5,
    (LeanVM.Parameters.Whir.ladder k r).all (fun ls => poolNodes ⟨k, ls⟩ ≤ poolBound) = true := by
  decide +kernel

theorem ladder_bounds {low high : Nat} {configs : List (List Whir.Config)}
    (hhigh : high ≤ LeanVM.Parameters.Whir.maxLogStack) (hne : configs ≠ []) (hg : grid low high = some configs) :
    (∀ c ∈ configs.flatten, poolNodes c ≤ poolBound) ∧
    ∃ s, ladderSizes low 1 64 configs = some s ∧ (∀ l ∈ s.levels, 0 < l.low ∧ 1 ≤ l.queries) ∧
      s.high ≤ 32 ∧ whirCost s openBound 0 (closeBound s poolBound) ≤ ⟨1250000, 12000, 17000⟩ ∧ s.lanes ≤ 64 ∧
      newCost s ≤ ⟨260000, 0, 0⟩ := by
  have hmax : LeanVM.Parameters.Whir.maxLogStack = 32 := rfl
  have hlow : low ≤ high := by
    refine Nat.le_of_not_lt fun h => hne ?_
    rw [grid, show high + 1 - low = 0 by omega] at hg
    exact (Option.some.inj hg).symm
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨row, hrow, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨k, hk, hrow⟩ := (option_mapM (fun _ _ h ↦ h) _ _ hg).2 row hrow
    obtain ⟨r, hr, hc⟩ := (option_mapM (fun _ _ h ↦ h) _ _ hrow).2 c hc
    obtain ⟨ls, hls, rfl⟩ : ∃ ls, LeanVM.Parameters.Whir.ladder k r = some ls ∧ ⟨k, ls⟩ = c := by
      simpa [Option.bind_eq_some_iff] using hc
    have := poolNodes_le k (by simp at hk; omega) r (by simp at hr; omega)
    simpa [hls] using this
  · have h16 := low_admitted hlow hg
    have checks := ladderChecks_true
    unfold ladderChecks at checks
    split at checks
    · contradiction
    rename_i g hg16
    simp only [List.all_eq_true, List.mem_range'_1] at checks
    have h := checks high (by omega) low (by omega)
    rw [Option.some.inj ((grid_part hg16 h16 hlow (by omega)).symm.trans hg)] at h
    simp only [ladderCheck] at h
    split at h
    · simp at h
    · rename_i s hs
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hl, hh⟩, ⟨⟨⟨w1, w2⟩, w3⟩, hlanes⟩, ⟨n1, n2⟩, n3⟩ := h
      exact ⟨s, hs, hl, hh, ⟨w1, w2, w3⟩, hlanes, n1, n2, n3⟩

end VerifierCircuit.Count

end
