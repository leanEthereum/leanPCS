module

public import VerifierCircuit.Proof.SizesUBase
public import VerifierCircuit.Proof.BusOffsetsRange
public import VerifierCircuit.Proof.ComposeRowLayout
public import Spec.VerifierCircuit.Universal.Shape

/-! # The class of a range that the stock verifier admits

A range that `Range.layout` admits gives its bounds as stock facts (`range_layout_facts`). A class between the bounds
whose stack fits the capacity is admitted by the stock verifier (`class_layout`). The stack of a class is the sum of
`2^kappa` over the sources of the stacked columns of the circuit (`stackTotal`), which is the total of the stock
stack groups (`stackTotal_groups`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout buildLayout busBits columnKappas placementsOf tableLogFloors tables)
open Spec.VerifierCircuit.Universal (Range)

/-- Each admissible stack log and rate has a WHIR ladder. -/
theorem ladder_admissible {logN rate : Nat} (h : LeanVM.Parameters.Whir.Admissible logN rate) :
    (LeanVM.Parameters.Whir.ladder logN rate).isSome := by
  have table : ∀ logN < 33, ∀ rate < 5, LeanVM.Parameters.Whir.Admissible logN rate → (LeanVM.Parameters.Whir.ladder
                                                                                        logN rate).isSome := by
    decide +kernel
  have := h.2.1
  have := h.2.2.2
  exact table logN (by unfold LeanVM.Parameters.Whir.maxLogStack at *; omega) rate (by omega) h

private def bytecodeAt (b : Nat) (source : Universal.Source) : Universal.Source :=
  if source.1 = 0 then (0, b) else source

private theorem columnKappaSources_at (b : Nat) :
    Universal.columnKappaSources b = (Universal.columnKappaSources 0).map (Option.map (bytecodeAt b)) := by
  have keep : (LeanVM.Protocol.Verifier.tables.zipIdx.flatMap fun (t, table) =>
      List.replicate t.width ((2 + table, 0) : Universal.Source)).map (bytecodeAt b) =
      LeanVM.Protocol.Verifier.tables.zipIdx.flatMap fun (t, table) =>
        List.replicate t.width ((2 + table, 0) : Universal.Source) := by
    refine List.map_congr_left (fun x hx => ?_) |>.trans (List.map_id _)
    simp only [List.mem_flatMap, List.mem_replicate] at hx
    obtain ⟨_, _, _, rfl⟩ := hx
    simp [bytecodeAt]
  have globals : ([(1, 0), (1, 0), (1, 0), (1, 0), (0, b),
      (2 + LeanVM.Protocol.Verifier.opKeccak, LeanVM.Protocol.Verifier.qkeccakSlotBits)] : List Universal.Source) =
      ([(1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (2 + LeanVM.Protocol.Verifier.opKeccak,
                                                  LeanVM.Protocol.Verifier.qkeccakSlotBits)] :
        List Universal.Source).map (bytecodeAt b) := by
    simp [bytecodeAt, LeanVM.Protocol.Verifier.opKeccak]
  unfold Universal.columnKappaSources
  dsimp only
  conv_lhs => rw [globals, ← keep, ← List.map_append, List.zipIdx_map, List.map_map]
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨source, column⟩ _
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  split <;> rfl

private theorem reduceOption_map {α β : Type} (f : α → β) (l : List (Option α)) :
    (l.map (Option.map f)).reduceOption = l.reduceOption.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [List.reduceOption] at ih ⊢ <;> exact ih

private theorem stackSources (b : Nat) :
    (Universal.columnKappaSources b).reduceOption =
      List.replicate 4 (1, 0) ++ [(0, b), (2 + LeanVM.Protocol.Verifier.opKeccak,
                                            LeanVM.Protocol.Verifier.qkeccakSlotBits)] ++
        List.replicate 15 (2, 0) ++ List.replicate 15 (3, 0) ++ List.replicate 8 (4, 0) ++ List.replicate 13 (5, 0) ++
        List.replicate 14 (6, 0) ++ List.replicate 35 (7, 0) := by
  have table : (Universal.columnKappaSources 0).reduceOption =
      List.replicate 4 (1, 0) ++ [(0, 0), (2 + LeanVM.Protocol.Verifier.opKeccak,
                                            LeanVM.Protocol.Verifier.qkeccakSlotBits)] ++
        List.replicate 15 (2, 0) ++ List.replicate 15 (3, 0) ++ List.replicate 8 (4, 0) ++ List.replicate 13 (5, 0) ++
        List.replicate 14 (6, 0) ++ List.replicate 35 (7, 0) := by
    decide +kernel
  rw [columnKappaSources_at, reduceOption_map, table]
  simp [bytecodeAt, LeanVM.Protocol.Verifier.opKeccak]

/-- The stack of a class is the total of the stock stack groups. -/
theorem stackTotal_groups (b m : Nat) (hs : List Nat) :
    stackTotal b m hs = ((stackGroups m b hs).map fun g => g.1 * 2 ^ g.2).sum := by
  rw [stackTotal, stackSources]
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append, List.sum_replicate,
    List.sum_cons, List.sum_nil, kappaValue, stackGroups, LeanVM.Protocol.Verifier.opKeccak, smul_eq_mul]
  simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, Nat.one_mul]
  omega

/-- The push, pull and count bus blocks of the tables have one block for each push flush, pull flush and count column
of each table. -/
theorem busBlocks_length_sums (heights rows : List Nat) (hh : heights.length = tables.length)
    (hr : rows.length = tables.length) :
    (LeanVM.Protocol.Verifier.busBlocks heights rows).1.length = (tables.map (·.flushes.push.length)).sum ∧
      (LeanVM.Protocol.Verifier.busBlocks heights rows).2.1.length = (tables.map (·.flushes.pull.length)).sum ∧
      (LeanVM.Protocol.Verifier.busBlocks heights rows).2.2.length = (tables.map (·.countColumns.length)).sum := by
  have z : (tables.zip (heights.zip rows)).map Prod.fst = tables := List.map_fst_zip (by simp; omega)
  simp only [LeanVM.Protocol.Verifier.busBlocks, List.length_flatMap, List.length_map]
  refine ⟨?_, ?_, ?_⟩ <;> (conv_rhs => rw [← z]) <;> simp [List.map_map, Function.comp_def]

/-- The tables have 56 push flushes, 56 pull flushes and 49 count columns. -/
theorem busBlock_totals : (tables.map (·.flushes.push.length)).sum = 56 ∧
    (tables.map (·.flushes.pull.length)).sum = 56 ∧ (tables.map (·.countColumns.length)).sum = 49 := by
  have keccak : LeanVM.Protocol.Verifier.keccakOutputWords = 36 ∧ LeanVM.Protocol.Verifier.keccakInputWords = 27 ∧
      LeanVM.Protocol.Verifier.keccakCounts = 30 := by decide +kernel
  have counts : tables.map (·.countColumns.length) = [4, 4, 2, 4, 4, 31] := by
    simp [tables, LeanVM.Protocol.Verifier.Table.countColumns, LeanVM.Protocol.Verifier.arithColumns,
      LeanVM.Protocol.Verifier.setColumns, LeanVM.Protocol.Verifier.derefColumns, LeanVM.Protocol.Verifier.jumpColumns,
      LeanVM.Protocol.Verifier.keccakColumns, LeanVM.Protocol.Verifier.keccakHead, LeanVM.Protocol.Verifier.laneNames,
      LeanVM.Protocol.Verifier.decimalNumeral, keccak, List.range_succ]
  exact ⟨by decide +kernel, by decide +kernel, by rw [counts]; rfl⟩

/-- The bus blocks of the tables for the count `f` of each table, as kappa sources. -/
def tableSources (f : LeanVM.Protocol.Verifier.Table → Nat) : List Universal.Source :=
  tables.flatMap fun t => List.replicate (f t) (2 + t.opcode, 0)

theorem tableSources_length (f : LeanVM.Protocol.Verifier.Table → Nat) :
    (tableSources f).length = (tables.map f).sum := by
  simp [tableSources, List.length_flatMap]

theorem sources_shape (b : Nat) :
    Universal.blockKappaSources b = ([(0, 0), (0, 1), (1, 0), (0, b)] ++ tableSources (·.flushes.push.length)) ++
      (([(0, 0), (0, 1), (1, 0), (0, b)] ++ tableSources (·.flushes.pull.length)) ++
        tableSources (·.countColumns.length)) := by
  unfold Universal.blockKappaSources tableSources
  simp only [List.append_assoc]

theorem pushSources (b : Nat) :
    (Universal.blockKappaSources b).take (4 + (tables.map (·.flushes.push.length)).sum) =
      [(0, 0), (0, 1), (1, 0), (0, b)] ++ tableSources (·.flushes.push.length) := by
  rw [sources_shape, List.take_left' (by rw [List.length_append, tableSources_length]; rfl)]

/-- The push side of a class is the four framework blocks and the push blocks of each table. -/
theorem pushTotal_value (b m : Nat) (hs : List Nat) :
    pushTotal b m hs = 1 + 2 + 2 ^ m + 2 ^ b + 5 * 2 ^ hs.getD 0 0 + 5 * 2 ^ hs.getD 1 0 + 3 * 2 ^ hs.getD 2 0 +
      5 * 2 ^ hs.getD 3 0 + 6 * 2 ^ hs.getD 4 0 + 32 * 2 ^ hs.getD 5 0 := by
  have blocks : tableSources (·.flushes.push.length) = List.replicate 5 (2, 0) ++ List.replicate 5 (3, 0) ++
      List.replicate 3 (4, 0) ++ List.replicate 5 (5, 0) ++ List.replicate 6 (6, 0) ++ List.replicate 32 (7, 0) := by
    decide +kernel
  rw [pushTotal, pushSources, blocks]
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append, List.sum_replicate,
    List.sum_cons, List.sum_nil, kappaValue, smul_eq_mul]
  simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub, Nat.add_zero, Nat.zero_add, Nat.pow_zero]
  omega

/-- The stack and the push side of a class with sizes at most 30 have fewer than `2^64` words. -/
theorem totals_small {b m : Nat} {hs : List Nat} (hb : b ≤ 30) (hm : m ≤ 30) (hh : ∀ i, hs.getD i 0 ≤ 30) :
    stackTotal b m hs < 2 ^ 64 ∧ pushTotal b m hs < 2 ^ 64 := by
  have power (k : Nat) (hk : k ≤ 36) : 2 ^ k ≤ 2 ^ 36 := Nat.pow_le_pow_right (by decide) hk
  have := power m (by omega)
  have := power b (by omega)
  have each (i : Nat) : 2 ^ hs.getD i 0 ≤ 2 ^ 36 := power _ (by have := hh i; omega)
  have slot : 2 ^ (hs.getD LeanVM.Protocol.Verifier.opKeccak 0 + LeanVM.Protocol.Verifier.qkeccakSlotBits) ≤ 2 ^ 36 :=
    power _ (by
      have := hh LeanVM.Protocol.Verifier.opKeccak
      have : LeanVM.Protocol.Verifier.qkeccakSlotBits = 6 := by decide
      omega)
  have := each 0; have := each 1; have := each 2; have := each 3; have := each 4; have := each 5
  rw [stackTotal_groups, pushTotal_value]
  simp only [stackGroups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LeanVM.Protocol.Verifier.opKeccak]
      at slot ⊢
  constructor <;> omega

/-- The push side of a class is smaller than its stack, so a bus side is no deeper than the stack. -/
theorem pushTotal_lt (b m : Nat) (hs : List Nat) : pushTotal b m hs < stackTotal b m hs := by
  rw [stackTotal_groups, pushTotal_value]
  have := Nat.two_pow_pos m
  have := Nat.two_pow_pos (hs.getD LeanVM.Protocol.Verifier.opKeccak 0 + LeanVM.Protocol.Verifier.qkeccakSlotBits)
  simp only [stackGroups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LeanVM.Protocol.Verifier.opKeccak]
      at this ⊢
  omega

/-- The facts of a range that `Range.layout` admits. The class `low` lies in the range and is admitted within the
capacity, the capacity and the rate of `high` lie in the window, and the layout is the one of `high` with the stack log
clipped at the capacity. -/
theorem range_layout_facts {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) :
    r.has r.low = true ∧ (∃ lowLayout, r.low.layout code = some lowLayout ∧ lowLayout.stackLog ≤ r.capacity) ∧
      r.capacity ≤ LeanVM.Parameters.Whir.maxLogStack ∧ r.high.logInvRate ≤ 4 ∧
      ∃ highLayout, buildLayout code r.high.logMemory (r.high.tableLogHeights.map (2 ^ ·)) = some highLayout ∧
        l = { highLayout with stackLog := min highLayout.stackLog r.capacity } := by
  unfold Range.layout at hr
  simp only [guard, bind] at hr
  obtain ⟨_, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
  split_ifs at h1 with has
  obtain ⟨low, hlow, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨_, h2, hr⟩ := Option.bind_eq_some_iff.mp hr
  split_ifs at h2 with cap
  obtain ⟨_, h3, hr⟩ := Option.bind_eq_some_iff.mp hr
  split_ifs at h3 with rate
  obtain ⟨high, hhigh, hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  exact ⟨has, ⟨low, hlow, cap.1⟩, cap.2, rate, high, hhigh, rfl⟩

theorem log2Ceil_pow (h : Nat) : log2Ceil (2 ^ h) = h := by
  apply Nat.le_antisymm ((log2Ceil_le _ _).mpr (Nat.le_refl _))
  by_contra small
  have below := (log2Ceil_le (2 ^ h) (h - 1)).mp (by omega)
  have double : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have := Nat.two_pow_pos (h - 1)
  omega

/-- The heights of the three lists lie in order at each table. -/
private theorem between_at {low c high : List Nat} (lowLength : low.length = tables.length)
    (cLength : c.length = tables.length) (highLength : high.length = tables.length)
    (between : ∀ x ∈ (low.zip c).zip high, x.1.1 ≤ x.1.2 ∧ x.1.2 ≤ x.2)
    (i : Nat) (hi : i < tables.length) :
    low[i]'(by omega) ≤ c[i]'(by omega) ∧ c[i]'(by omega) ≤ high[i]'(by omega) := by
  have member := List.getElem_mem (l := (low.zip c).zip high) (n := i) (by simp; omega)
  have := between _ member
  simpa using this

/-- The sizes of a class of an admitted range lie between the bounds, and the bounds lie in the window of the stock
verifier. The memory log lies between its limits, each table height between its floor and 30, the rate between 1 and
4. -/
theorem class_window {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) {c : Shape}
    (has : r.has c = true) (heights : c.tableLogHeights.length = tables.length) :
    r.low.tableLogHeights.length = tables.length ∧ r.high.tableLogHeights.length = tables.length ∧
      LeanVM.Parameters.minLogMem ≤ r.low.logMemory ∧ r.low.logMemory ≤ c.logMemory ∧ c.logMemory ≤ r.high.logMemory ∧
      r.high.logMemory ≤ LeanVM.Parameters.maxLogMem ∧ 1 ≤ r.low.logInvRate ∧ r.low.logInvRate ≤ c.logInvRate ∧
      c.logInvRate ≤ r.high.logInvRate ∧ r.high.logInvRate ≤ 4 ∧
      ∀ i < tables.length, tableLogFloors[i]! ≤ r.low.tableLogHeights[i]! ∧
        r.low.tableLogHeights[i]! ≤ c.tableLogHeights[i]! ∧ c.tableLogHeights[i]! ≤ r.high.tableLogHeights[i]! ∧
        r.high.tableLogHeights[i]! ≤ 30 := by
  obtain ⟨_, ⟨lowLayout, lowFixed, _⟩, -, rateHigh, highLayout, highBuilt, -⟩ := range_layout_facts hr
  obtain ⟨lowBuilt, lowHeights, lowRate, _⟩ := fixed_facts lowFixed
  obtain ⟨_, _, -, -, memoryLow, -, -, lowLength, lowZip, -, -⟩ := buildLayout_parts lowBuilt
  obtain ⟨_, _, -, -, -, memoryHigh, highFit, highLength, -, -, -, -, -⟩ := buildLayout_parts highBuilt
  simp only [Range.has, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at has
  obtain ⟨⟨⟨rateAbove, rateBelow⟩, memoryAbove, memoryBelow⟩, between⟩ := has
  simp only [List.length_map] at lowLength highLength
  have floors : tableLogFloors.length = tables.length := by decide
  refine ⟨lowLength, highLength, memoryLow, memoryAbove, memoryBelow, memoryHigh, lowRate.1, rateAbove, rateBelow,
    rateHigh, fun i hi => ?_⟩
  have order := between_at lowLength heights highLength between i hi
  have entry := List.getElem_of_eq (lowZip.symm.trans lowHeights) (i := i) (by simp [lowLength, floors, hi])
  rw [List.getElem_zipWith] at entry
  simp only [List.getElem_map, log2Ceil_pow] at entry
  have row := List.all_eq_true.mp highFit _ (List.getElem_mem (l := r.high.tableLogHeights.map (2 ^ ·))
    (n := i) (by simp; omega))
  simp only [List.getElem_map, decide_eq_true_eq] at row
  have small := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp row
  simp only [getElem!_pos tableLogFloors i (by omega), getElem!_pos r.low.tableLogHeights i (by omega),
    getElem!_pos c.tableLogHeights i (by omega), getElem!_pos r.high.tableLogHeights i (by omega)]
  omega

private theorem buildLayout_lanes {code : List K} {m : Nat} {rows : List Nat} {l : Layout}
    (built : buildLayout code m rows = some l) :
    l.stackLanes = (placementsOf (columnKappas m l.logBytecode l.tableLogHeights)).2.2 := by
  unfold buildLayout at built
  split at built
  · contradiction
  · split at built
    · cases built; rfl
    · contradiction

/-- The bounds of an admitted range lie in the window of the stock verifier, and `low` lies below `high`. -/
theorem range_window {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) :
    r.low.tableLogHeights.length = tables.length ∧ r.high.tableLogHeights.length = tables.length ∧
      r.low.logMemory ≤ r.high.logMemory ∧ r.low.logInvRate ≤ r.high.logInvRate ∧
      ∀ i < tables.length, tableLogFloors[i]! ≤ r.low.tableLogHeights[i]! ∧
        r.low.tableLogHeights[i]! ≤ r.high.tableLogHeights[i]! ∧ r.high.tableLogHeights[i]! ≤ 30 := by
  obtain ⟨has, ⟨lowLayout, lowFixed, _⟩, -⟩ := range_layout_facts hr
  obtain ⟨lowBuilt, -⟩ := fixed_facts lowFixed
  obtain ⟨_, _, -, -, -, -, -, lowLength, -⟩ := buildLayout_parts lowBuilt
  obtain ⟨lowLength, highLength, -, -, memory, -, -, -, rate, -, window⟩ :=
    class_window hr has (by simpa using lowLength)
  exact ⟨lowLength, highLength, memory, rate, fun i hi =>
    ⟨(window i hi).1, (window i hi).2.2.1, (window i hi).2.2.2⟩⟩

/-- A class whose sizes lie between the bounds lies in the range. -/
theorem has_of_window {r : Range} {c : Shape} (memory : r.low.logMemory ≤ c.logMemory ∧ c.logMemory ≤ r.high.logMemory)
    (rate : r.low.logInvRate ≤ c.logInvRate ∧ c.logInvRate ≤ r.high.logInvRate)
    (lowLength : r.low.tableLogHeights.length = tables.length) (length : c.tableLogHeights.length = tables.length)
    (highLength : r.high.tableLogHeights.length = tables.length)
    (heights : ∀ i < tables.length, r.low.tableLogHeights[i]! ≤ c.tableLogHeights[i]! ∧
      c.tableLogHeights[i]! ≤ r.high.tableLogHeights[i]!) :
    r.has c = true := by
  simp only [Range.has, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨rate, memory⟩, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_zip, lowLength, length, highLength, Nat.min_self] at hi
  have := heights i hi
  simp only [getElem!_pos r.low.tableLogHeights i (by omega), getElem!_pos c.tableLogHeights i (by omega),
    getElem!_pos r.high.tableLogHeights i (by omega)] at this
  simpa using this

/-- A class between the bounds of an admitted range, whose stack log is at most the capacity, is admitted by the stock
verifier, with the stack log and the lanes of its stack. -/
theorem class_layout {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) {c : Shape}
    (has : r.has c = true) (heights : c.tableLogHeights.length = tables.length)
    (fits : max LeanVM.Parameters.Whir.minLogStack (log2Ceil (stackTotal l.logBytecode c.logMemory c.tableLogHeights)) ≤
      r.capacity) :
    ∃ lc, c.layout code = some lc ∧ lc.logBytecode = l.logBytecode ∧
      lc.stackLog = max LeanVM.Parameters.Whir.minLogStack
        (log2Ceil (stackTotal l.logBytecode c.logMemory c.tableLogHeights)) ∧
      lc.stackLanes = LeanVM.Protocol.Verifier.committedLanes (stackTotal l.logBytecode c.logMemory c.tableLogHeights)
        lc.stackLog := by
  obtain ⟨_, _, -, memoryAbove, memoryBelow, memoryHigh, -, rateAbove, rateBelow, rateHigh, window⟩ :=
    class_window hr has heights
  obtain ⟨_, ⟨lowLayout, lowFixed, _⟩, capacity, -, highLayout, highBuilt, rfl⟩ := range_layout_facts hr
  obtain ⟨lowBuilt, -, lowRate, _⟩ := fixed_facts lowFixed
  obtain ⟨logLength, hlog, bus, bytecode, memoryLow, -, -, -, -, -, -⟩ := buildLayout_parts lowBuilt
  obtain ⟨logLength', hlog', -, -, -, -, -, -, -, -, -, highBytecode, -⟩ := buildLayout_parts highBuilt
  rw [hlog] at hlog'
  cases hlog'
  have floors : tableLogFloors.length = tables.length := by decide
  have floorBelow (i : Nat) (hi : i < tables.length) :
      tableLogFloors[i]'(by omega) ≤ c.tableLogHeights[i]'(by omega) := by
    have := window i hi
    simp only [getElem!_pos tableLogFloors i (by omega), getElem!_pos c.tableLogHeights i (by omega)] at this
    omega
  have smallHeight (i : Nat) (hi : i < tables.length) : c.tableLogHeights[i]'(by omega) ≤ 30 := by
    have := window i hi
    simp only [getElem!_pos c.tableLogHeights i (by omega)] at this
    omega
  have rowsFit (h : Nat) (member : h ∈ c.tableLogHeights) : 2 ^ h ≤ 2 ^ 30 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
    exact Nat.pow_le_pow_right (by decide) (smallHeight i (by omega))
  have built : (buildLayout code c.logMemory (c.tableLogHeights.map (2 ^ ·))).isSome := by
    unfold buildLayout
    rw [hlog]
    simp [bus, heights, show LeanVM.Parameters.minLogMem ≤ c.logMemory by omega,
      show c.logMemory ≤ LeanVM.Parameters.maxLogMem by omega]
    exact ⟨rowsFit, Nat.sub_le_iff_le_add.mp bytecode⟩
  obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp built
  obtain ⟨logLength', hlog', -, -, -, -, -, -, zip, stack, -, lcBytecode, -⟩ := buildLayout_parts hlc
  rw [hlog] at hlog'
  cases hlog'
  have sameHeights : lc.tableLogHeights = c.tableLogHeights := by
    rw [zip]
    apply List.ext_getElem (by simp [heights, floors])
    intro i h₁ h₂
    simp only [List.getElem_zipWith, List.getElem_map, log2Ceil_pow]
    have := floorBelow i (by simp at h₁; omega)
    omega
  have stackLog : lc.stackLog = max LeanVM.Parameters.Whir.minLogStack
      (log2Ceil (stackTotal (logLength - busBits) c.logMemory c.tableLogHeights)) := by
    rw [stack, sameHeights, (placementsOf_stack _ _ _).1, stackTotal_groups]
    rfl
  have rate : 1 ≤ c.logInvRate ∧ c.logInvRate ≤ 4 := ⟨by omega, by omega⟩
  obtain ⟨ladder, hladder⟩ := Option.isSome_iff_exists.mp (ladder_admissible (logN := lc.stackLog)
    (rate := c.logInvRate) ⟨by rw [stackLog]; exact Nat.le_max_left _ _, by
      rw [stackLog, ← highBytecode]; exact fits.trans capacity, rate.1, rate.2⟩)
  have positive : 0 < stackTotal (logLength - busBits) c.logMemory c.tableLogHeights := by
    rw [stackTotal_groups]
    have := Nat.two_pow_pos c.logMemory
    simp only [stackGroups, List.map_cons, List.sum_cons]
    omega
  have lanes : lc.stackLanes = LeanVM.Protocol.Verifier.committedLanes
      (stackTotal (logLength - busBits) c.logMemory c.tableLogHeights) lc.stackLog := by
    rw [buildLayout_lanes hlc, lcBytecode, sameHeights, (placementsOf_stack _ _ _).2,
      committedLanes_shift _ _ positive, ← stackTotal_groups, stack, sameHeights]
  refine ⟨lc, ?_, by rw [lcBytecode, highBytecode], by rw [stackLog, highBytecode],
    by rw [lanes, highBytecode]⟩
  simp [Shape.layout, rate, hlc, sameHeights, hladder, discard]
  rfl

/-- A stack whose total the bits of the circuit write, at most `2^stackLog` for the stack log of the circuit capped at
the total of the largest class, fits the capacity. -/
theorem stack_fits_capacity {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) (high T : Nat)
    (bound : T ≤ 2 ^ max LeanVM.Parameters.Whir.minLogStack (log2Ceil (min high (2 ^ l.stackLog)))) :
    max LeanVM.Parameters.Whir.minLogStack (log2Ceil T) ≤ r.capacity := by
  obtain ⟨_, ⟨lowLayout, lowFixed, lowFits⟩, -, -, highLayout, highBuilt, rfl⟩ := range_layout_facts hr
  obtain ⟨-, -, lowFloor, -⟩ := fixed_layout_limits lowFixed
  obtain ⟨_, _, -, -, -, -, -, -, -, highStack, -⟩ := buildLayout_parts highBuilt
  have highFloor : LeanVM.Parameters.Whir.minLogStack ≤ highLayout.stackLog := by
    rw [highStack]; simp only [placementsOf]; omega
  have capped := (log2Ceil_le _ _).mpr (Nat.min_le_right high (2 ^ min highLayout.stackLog r.capacity))
  have total := (log2Ceil_le _ _).mpr bound
  simp only at capped total ⊢
  omega

/-- The layout of an admitted range has a stack log in the window, the push blocks of the tables and a bytecode log at
most 30. -/
theorem range_layout_window {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) :
    (LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack) ∧
      l.push.length = (tables.map (·.flushes.push.length)).sum ∧ l.logBytecode ≤ 30 := by
  obtain ⟨_, ⟨lowLayout, lowFixed, lowFits⟩, capacity, -, highLayout, highBuilt, rfl⟩ := range_layout_facts hr
  obtain ⟨-, -, lowFloor, -⟩ := fixed_layout_limits lowFixed
  obtain ⟨_, _, -, bytecode, -, -, -, rowsLength, heights, highStack, -, highBytecode, blocks⟩ :=
    buildLayout_parts highBuilt
  have highFloor : LeanVM.Parameters.Whir.minLogStack ≤ highLayout.stackLog := by
    rw [highStack]; simp only [placementsOf]; omega
  refine ⟨⟨by simp only; omega, by simp only; omega⟩, ?_, by simp only; omega⟩
  have pushes := congrArg (·.1) blocks
  simp only at pushes
  have lengths : highLayout.tableLogHeights.length ≤ (r.high.tableLogHeights.map (2 ^ ·)).length := by
    rw [heights]; simp
  have groups := congrArg List.length (busBlocks_groups _ _ lengths).1
  simp only [List.length_map] at groups
  simp only [pushes, groups, groupSizes, List.length_flatMap, List.length_replicate, List.map_map]
  have heightsLength : highLayout.tableLogHeights.length = tables.length := by
    rw [heights]; simp only [List.length_zipWith, List.length_map] at rowsLength ⊢
    rw [rowsLength]; decide
  have first : ((fun a => a.1) ∘ fun x : LeanVM.Protocol.Verifier.Table × Nat => (x.1.flushes.push.length, x.2)) =
      (·.flushes.push.length) ∘ Prod.fst := rfl
  rw [first, ← List.map_map, List.map_fst_zip (by omega)]

/-- The depth of the push side of the stock layout of a class is the stock height of its push total. -/
theorem pushDepth {code : List K} {m : Nat} {rows : List Nat} {lc : Layout}
    (built : buildLayout code m rows = some lc) :
    (LeanVM.Protocol.Verifier.busLayout [0, 1, lc.logMemory, lc.logBytecode] lc.push).depth =
      log2Ceil (pushTotal lc.logBytecode lc.logMemory lc.tableLogHeights) := by
  obtain ⟨_, _, -, -, -, -, -, rowsLength, heights, -, -, -, blocks⟩ := buildLayout_parts built
  have heightsLength : lc.tableLogHeights.length = 6 := by
    rw [heights, List.length_zipWith, rowsLength]; decide
  have pushes := congrArg (·.1) blocks
  simp only at pushes
  rw [(busLayout_closed _ _).2.2, pushTotal_value, pushes,
    (busBlocks_groups _ _ (by rw [heightsLength, rowsLength]; decide)).1]
  obtain ⟨h0, h1, h2, h3, h4, h5, same⟩ : ∃ h0 h1 h2 h3 h4 h5, lc.tableLogHeights = [h0, h1, h2, h3, h4, h5] := by
    match lc.tableLogHeights, heightsLength with
    | [h0, h1, h2, h3, h4, h5], _ => exact ⟨h0, h1, h2, h3, h4, h5, rfl⟩
  have tablesPush : tables.map (·.flushes.push.length) = [5, 5, 3, 5, 6, 32] := by decide +kernel
  have zipped : (tables.zip lc.tableLogHeights).map (fun x => (x.1.flushes.push.length, x.2)) =
      (tables.map (·.flushes.push.length)).zip lc.tableLogHeights := by
    rw [List.zip_map_left]; rfl
  rw [zipped, tablesPush, same]
  simp only [groupSizes, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_append, List.map_replicate, List.sum_cons,
    List.sum_append, List.sum_replicate, List.map_nil, List.sum_nil, List.getD_cons_zero, List.getD_cons_succ,
    smul_eq_mul, Nat.pow_zero]
  unfold log2Ceil
  congr 1
  omega

end VerifierCircuit.Proof
