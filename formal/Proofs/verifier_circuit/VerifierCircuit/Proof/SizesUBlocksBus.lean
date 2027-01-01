module

public import VerifierCircuit.Proof.StackUReads
public import VerifierCircuit.Proof.SizesUClass

/-! # The stock layout of a class in closed form

At a stock layout `lc` of a class, the column placements are those of `placementsOf` at the column sizes
(`stock_placements`). The placements of the push side and of the count side are the blocks of the bus sources at their
kappa values, each at its closed-form offset (`stockPush_closed`, `stockCount_closed`). Where the stack of the class
fits `2^maxLogStack`, each stock index is below `2^32` (`stock_small`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout Placement buildLayout columnKappas placementsOf tables)

/-- The bus blocks of the tables for the count `f` of each table, as kappa sources. -/
def tableSources (f : LeanVM.Protocol.Verifier.Table → Nat) : List Universal.Source :=
  tables.flatMap fun t => List.replicate (f t) (2 + t.opcode, 0)

theorem tableSources_length (f : LeanVM.Protocol.Verifier.Table → Nat) :
    (tableSources f).length = (tables.map f).sum := by
  simp [tableSources, List.length_flatMap]

private theorem sources_shape (b : Nat) :
    Universal.blockKappaSources b = ([(0, 0), (0, 1), (1, 0), (0, b)] ++ tableSources (·.flushes.push.length)) ++
      (([(0, 0), (0, 1), (1, 0), (0, b)] ++ tableSources (·.flushes.pull.length)) ++
        tableSources (·.countColumns.length)) := by
  unfold Universal.blockKappaSources tableSources
  simp only [List.append_assoc]

theorem pushSources (b : Nat) :
    (Universal.blockKappaSources b).take (4 + (tables.map (·.flushes.push.length)).sum) =
      [(0, 0), (0, 1), (1, 0), (0, b)] ++ tableSources (·.flushes.push.length) := by
  rw [sources_shape, List.take_left' (by rw [List.length_append, tableSources_length]; rfl)]

theorem countSources (b : Nat) :
    ((Universal.blockKappaSources b).drop (4 + (tables.map (·.flushes.push.length)).sum)).drop
      (4 + (tables.map (·.flushes.push.length)).sum) = tableSources (·.countColumns.length) := by
  have pairs : (tables.map (·.flushes.pull.length)).sum = (tables.map (·.flushes.push.length)).sum := by
    decide +kernel
  rw [sources_shape, List.drop_left' (by rw [List.length_append, tableSources_length]; rfl),
    List.drop_left' (by rw [List.length_append, tableSources_length, pairs]; rfl)]

/-- The kappa values of the table blocks are the groups of each table's blocks at its height. -/
private theorem tableSources_values (f : LeanVM.Protocol.Verifier.Table → Nat) (m : Nat) (hs : List Nat)
    (length : hs.length = tables.length) :
    (tableSources f).map (kappaValue m hs) = groupSizes ((tables.zip hs).map fun x => (f x.1, x.2)) := by
  match hs, length with
  | [_, _, _, _, _, _], _ =>
    simp [tableSources, tables, groupSizes, kappaValue, LeanVM.Protocol.Verifier.opXor, LeanVM.Protocol.Verifier.opMul,
      LeanVM.Protocol.Verifier.opSet, LeanVM.Protocol.Verifier.opDeref, LeanVM.Protocol.Verifier.opJump,
          LeanVM.Protocol.Verifier.opKeccak]

theorem tableSources_le (w : Universal.Source → Nat) (f g : LeanVM.Protocol.Verifier.Table → Nat)
    (le : ∀ t ∈ tables, f t ≤ g t) : ((tableSources f).map w).sum ≤ ((tableSources g).map w).sum := by
  unfold tableSources
  generalize tables = ts at le ⊢
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le t (by simp))) (ih fun u hu => le u (by simp [hu]))

/-- Each table has fewer count columns than pushes. -/
theorem countColumns_le_push : ∀ t ∈ tables, t.countColumns.length ≤ t.flushes.push.length := by
  have push : (tables.map fun t => t.flushes.push.length) = [5, 5, 3, 5, 6, 32] := by decide +kernel
  have sizes : LeanVM.Protocol.Verifier.keccakOutputWords = 36 ∧ LeanVM.Protocol.Verifier.keccakInputWords = 27 ∧
      LeanVM.Protocol.Verifier.keccakCounts = 30 := by decide +kernel
  simp only [tables, List.map_cons, List.map_nil, List.cons.injEq] at push
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, push]
  simp [LeanVM.Protocol.Verifier.Table.countColumns, LeanVM.Protocol.Verifier.arithColumns,
         LeanVM.Protocol.Verifier.setColumns,
    LeanVM.Protocol.Verifier.derefColumns, LeanVM.Protocol.Verifier.jumpColumns,
        LeanVM.Protocol.Verifier.keccakColumns, LeanVM.Protocol.Verifier.keccakHead,
    LeanVM.Protocol.Verifier.laneNames, LeanVM.Protocol.Verifier.decimalNumeral, sizes, List.range_succ]

/-- The table heights of a stock layout, one per table, and its block sizes by table. -/
theorem stock_heights {code : List K} {m : Nat} {rows : List Nat} {lc : Layout}
    (built : buildLayout code m rows = some lc) :
    lc.tableLogHeights.length = tables.length ∧ lc.logMemory = m ∧
      lc.push.map (·.logRows) = groupSizes ((tables.zip lc.tableLogHeights).map fun x =>
        (x.1.flushes.push.length, x.2)) ∧
      lc.count.map (·.logRows) = groupSizes ((tables.zip lc.tableLogHeights).map fun x =>
        (x.1.countColumns.length, x.2)) := by
  obtain ⟨_, _, _, _, _, _, _, rowsLength, heights, _, memory, _, blocks⟩ := buildLayout_parts built
  have length : lc.tableLogHeights.length = tables.length := by
    rw [heights, List.length_zipWith, rowsLength]
    decide +kernel
  have groups := busBlocks_groups lc.tableLogHeights rows (by omega)
  simp only [← blocks] at groups
  exact ⟨length, memory, groups.1, groups.2.2⟩

/-- A bit length of a value below `2^32` is at most 32. -/
private theorem bitLength_le {v : Nat} (h : v < 2 ^ 32) : bitLength v ≤ 32 := by
  unfold bitLength
  split
  · omega
  · have := (Nat.log2_lt (by assumption)).mpr h
    omega

/-- A block of a bus side lies below the side's total. -/
private theorem block_below (sizes : List Nat) (p : Placement)
    (mem : p ∈ (List.range sizes.length).map fun i =>
      ({ variableCount := sizes.getD i 0, index := blockOffset sizes i } : Placement)) :
    p.index < (sizes.map (2 ^ ·)).sum := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  have := blockOffset_fits sizes i (List.mem_range.mp hi)
  have := Nat.two_pow_pos (sizes.getD i 0)
  simp only
  omega

/-- The column placements of a stock layout are those of `placementsOf` at its column sizes. -/
theorem stock_placements {code : List K} {m : Nat} {rows : List Nat} {lc : Layout}
    (built : buildLayout code m rows = some lc) :
    lc.placements = (placementsOf (columnKappas m lc.logBytecode lc.tableLogHeights)).1 := by
  unfold buildLayout at built
  split at built
  · contradiction
  · split at built
    · cases built
      rfl
    · contradiction

/-- The push side of a stock layout is the push sources of the circuit at their kappa values. -/
theorem stockPush_closed {code : List K} {m : Nat} {rows : List Nat} {lc : Layout}
    (built : buildLayout code m rows = some lc) :
    let sizes := ((Universal.blockKappaSources lc.logBytecode).take
      (4 + (tables.map (·.flushes.push.length)).sum)).map (kappaValue m lc.tableLogHeights)
    (stockSide lc 0).framework ++ (stockSide lc 0).tables =
      (List.range sizes.length).map fun i => ({ variableCount := sizes.getD i 0, index := blockOffset sizes i } :
        Placement) := by
  intro sizes
  obtain ⟨length, memory, push, -⟩ := stock_heights built
  have same : [0, 1, lc.logMemory, lc.logBytecode] ++ lc.push.map (·.logRows) = sizes := by
    simp only [sizes, pushSources, List.map_append, tableSources_values _ m _ length, push, memory]
    simp [kappaValue]
  have closed := (busLayout_closed [0, 1, lc.logMemory, lc.logBytecode] lc.push).2.1
  simp only [same] at closed
  exact closed

/-- The count side of a stock layout is the count sources of the circuit, after the push and the pull sources, at their
kappa values. -/
theorem stockCount_closed {code : List K} {m : Nat} {rows : List Nat} {lc : Layout}
    (built : buildLayout code m rows = some lc) :
    let sizes := (((Universal.blockKappaSources lc.logBytecode).drop
      (4 + (tables.map (·.flushes.push.length)).sum)).drop
      (4 + (tables.map (·.flushes.push.length)).sum)).map (kappaValue m lc.tableLogHeights)
    (stockSide lc 2).framework ++ (stockSide lc 2).tables =
      (List.range sizes.length).map fun i => ({ variableCount := sizes.getD i 0, index := blockOffset sizes i } :
        Placement) := by
  intro sizes
  obtain ⟨length, -, -, count⟩ := stock_heights built
  have same : ([] : List Nat) ++ lc.count.map (·.logRows) = sizes := by
    simp only [sizes, countSources, tableSources_values _ m _ length, count, List.nil_append]
  have closed := (busLayout_closed [] lc.count).2.1
  simp only [same] at closed
  exact closed

/-- Where the stack of a class fits `2^maxLogStack`, each index of its stock layout is below `2^32`. -/
theorem stock_small {code : List K} {m : Nat} {rows : List Nat} {lc : Layout}
    (built : buildLayout code m rows = some lc)
    (fits : stackTotal lc.logBytecode m lc.tableLogHeights ≤ 2 ^ LeanVM.Parameters.Whir.maxLogStack) :
    (∀ (c : Nat) (p : Placement), lc.placements[c]? = some (some p) → p.index < 2 ^ 32) ∧
    (∀ p ∈ (stockSide lc 0).framework ++ (stockSide lc 0).tables, p.index < 2 ^ 32) ∧
    ∀ p ∈ (stockSide lc 2).framework ++ (stockSide lc 2).tables, p.index < 2 ^ 32 := by
  have fits32 : stackTotal lc.logBytecode m lc.tableLogHeights ≤ 2 ^ 32 := fits
  have pushBelow := pushTotal_lt lc.logBytecode m lc.tableLogHeights
  have columns (c : Nat) (p : Placement) (placed : lc.placements[c]? = some (some p)) : p.index < 2 ^ 32 := by
    rw [stock_placements built] at placed
    have inside := (placementsOf_aligned _ _ _ c p placed).2
    have log := (placementsOf_stack m lc.logBytecode lc.tableLogHeights).1
    rw [← stackTotal_groups] at log
    have bits := bitLength_le (v := stackTotal lc.logBytecode m lc.tableLogHeights - 1) (by
      have := Nat.two_pow_pos 32
      omega)
    have stack : 2 ^ (placementsOf (columnKappas m lc.logBytecode lc.tableLogHeights)).2.1 ≤ 2 ^ 32 :=
      Nat.pow_le_pow_right (by decide) (by
        rw [log]
        exact Nat.max_le.mpr ⟨by decide, bits⟩)
    have := Nat.two_pow_pos p.variableCount
    omega
  have pushes (p : Placement) (mem : p ∈ (stockSide lc 0).framework ++ (stockSide lc 0).tables) :
      p.index < 2 ^ 32 := by
    have below := block_below _ p ((stockPush_closed built).symm ▸ mem)
    simp only [List.map_map, Function.comp_def] at below
    have : pushTotal lc.logBytecode m lc.tableLogHeights < 2 ^ 32 := by omega
    unfold pushTotal at this
    omega
  have counts (p : Placement) (mem : p ∈ (stockSide lc 2).framework ++ (stockSide lc 2).tables) :
      p.index < 2 ^ 32 := by
    have below := block_below _ p ((stockCount_closed built).symm ▸ mem)
    simp only [List.map_map, Function.comp_def, countSources] at below
    have le := tableSources_le (fun source => 2 ^ kappaValue m lc.tableLogHeights source) _ _ countColumns_le_push
    have total : pushTotal lc.logBytecode m lc.tableLogHeights =
        1 + 2 + 2 ^ m + 2 ^ lc.logBytecode +
          ((tableSources (·.flushes.push.length)).map fun source =>
            2 ^ kappaValue m lc.tableLogHeights source).sum := by
      simp [pushTotal, pushSources, kappaValue]
      omega
    have := Nat.two_pow_pos m
    have := Nat.two_pow_pos lc.logBytecode
    omega
  exact ⟨columns, pushes, counts⟩

end VerifierCircuit.Proof
