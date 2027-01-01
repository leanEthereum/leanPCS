module

public import VerifierCircuit.Proof.BusOffsets

/-! # The placements of the stack in closed form

`placementsOf` stacks the committed columns by `stackOffsets` and puts each column of a `q_keccak` slot at
`q_keccak`'s offset plus its slot. At the column sizes of a layout (`columnKappas`) the committed columns form nine
groups (`stackGroups`), which are the memory, the bytecode counter, `q_keccak` and the columns of each table. Each
column sits at its group's offset plus its place in the group (`placementsOf_group`), a slot column at `q_keccak`'s
offset plus its slot (`placementsOf_slot`), and the stack's log-size and lanes follow from the total
(`placementsOf_stack`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Placement columnKappas committedLanes globalColumnBases keccakSlot keccakVirtualColumns
  opKeccak placementsOf qkeccak qkeccakSlotBits tables)

/-- The committed columns of a layout of `count` columns. These are all columns but the `KECCAK` columns in a
`q_keccak` slot and the `KECCAK` virtual columns. -/
def committedColumns (count : Nat) : List Nat :=
  (List.range count).filter fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns

/-- The groups of committed columns at a memory log `m`, a bytecode log `b` and the table heights `hs`, in column
order. These are the four memory columns, the bytecode counter, `q_keccak` and the committed columns of each table. -/
def stackGroups (m b : Nat) (hs : List Nat) : List (Nat × Nat) :=
  [(4, m), (1, b), (1, hs.getD opKeccak 0 + qkeccakSlotBits), (15, hs.getD 0 0), (15, hs.getD 1 0),
    (8, hs.getD 2 0), (13, hs.getD 3 0), (14, hs.getD 4 0), (35, hs.getD opKeccak 0)]

private theorem idxOf_getElem (l : List Nat) (nodup : l.Nodup) (p : Nat) (hp : p < l.length) : l.idxOf l[p] = p := by
  have inside := List.idxOf_lt_length_of_mem (List.getElem_mem hp)
  have back := List.getElem_idxOf inside
  rw [List.Nodup, List.pairwise_iff_getElem] at nodup
  rcases Nat.lt_trichotomy (l.idxOf l[p]) p with lt | eq | gt
  · exact absurd back (nodup _ _ inside hp lt)
  · exact eq
  · exact absurd back.symm (nodup _ _ hp inside gt)

/-- A committed column sits at the offset of its block among the committed columns, and the stack's log-size and
lanes follow from the total of the committed columns. -/
theorem placementsOf_closed (kappas : List Nat) :
    let columns := committedColumns kappas.length
    let sizes := columns.map (kappas.getD · 0)
    let total := (sizes.map (2 ^ ·)).sum
    (∀ p (hp : p < columns.length), (placementsOf kappas).1[columns[p]]? =
      some (some { variableCount := sizes.getD p 0, index := blockOffset sizes p })) ∧
    (placementsOf kappas).2.1 = max LeanVM.Parameters.Whir.minLogStack (bitLength (total - 1)) ∧
    (placementsOf kappas).2.2 = committedLanes total (placementsOf kappas).2.1 := by
  intro columns sizes total
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have member := List.mem_filter.mp (List.getElem_mem hp)
    simp only [List.mem_range, decide_eq_true_eq, Option.isNone_iff_eq_none] at member
    obtain ⟨inside, free, real⟩ := member
    have place : columns.idxOf columns[p] = p := idxOf_getElem _ (List.nodup_range.sublist List.filter_sublist) p hp
    have offset := stackOffsets_offset sizes p (by simpa [sizes] using hp)
    simp only [placementsOf, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem inside,
      Option.map_some, Nat.zero_add, free, real, ite_false]
    change some (some ({ variableCount := kappas[columns[p]],
                         index := (LeanVM.Protocol.Verifier.stackOffsets sizes).1.getD (columns.idxOf columns[p]) 0 } :
      Placement)) = _
    rw [place, offset]
    simp [sizes, List.getD_eq_getElem?_getD, hp, List.getElem?_eq_getElem inside]
  · simp only [placementsOf]
    rw [(stackOffsets_log _).1]
    rfl
  · simp only [placementsOf, total, sizes, List.map_map]
    rfl

/-- The total of the groups is the sum of `count · 2^size` over the groups. -/
theorem groupSizes_total (groups : List (Nat × Nat)) :
    ((groupSizes groups).map (2 ^ ·)).sum = (groups.map fun g => g.1 * 2 ^ g.2).sum := by
  induction groups with
  | nil => rfl
  | cons g groups ih =>
    simp only [groupSizes, List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate_nat, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

/-- The lanes of a stack with a positive total hold the words up to `total - 1` in lanes of `2^(stackLog - 6)`. -/
theorem committedLanes_shift (total stackLog : Nat) (positive : 0 < total) :
    committedLanes total stackLog = ((total - 1) >>> (stackLog - LeanVM.Parameters.Whir.initialFold)) + 1 := by
  unfold committedLanes
  have := Nat.two_pow_pos (stackLog - LeanVM.Parameters.Whir.initialFold)
  rw [Nat.shiftRight_eq_div_pow, show total + 2 ^ (stackLog - LeanVM.Parameters.Whir.initialFold) - 1 =
    total - 1 + 2 ^ (stackLog - LeanVM.Parameters.Whir.initialFold) by omega, Nat.add_div_right _ (Nat.two_pow_pos _)]

/-- The constants of the column layout. The committed columns are the first `71` columns and `35` of the `137`
`KECCAK` columns, `q_keccak` is the sixth, the `KECCAK` columns start at `71`, and a slot is below `64`. -/
private theorem columns_facts :
    committedColumns 208 = List.range 71 ++ (List.range' 71 137).filter
      (fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns) ∧
    ((List.range' 71 137).filter fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns).length = 35 ∧
    (committedColumns 208).idxOf qkeccak = 5 ∧ globalColumnBases.getD opKeccak 0 = 71 ∧
    tables.map (fun t => (t.width, t.opcode)) = [(15, 0), (15, 1), (8, 2), (13, 3), (14, 4), (137, 5)] ∧
    qkeccakSlotBits = 6 ∧ ∀ c < 208, (keccakSlot c).getD 0 < 64 := by
  decide +kernel

private theorem columnKappas_groups (m b : Nat) (hs : List Nat) :
    columnKappas m b hs = groupSizes ((stackGroups m b hs).take 8 ++ [(137, hs.getD opKeccak 0)]) := by
  have widths := congrArg (List.map fun x : Nat × Nat => (x.1, hs.getD x.2 0)) columns_facts.2.2.2.2.1
  simp only [List.map_map, Function.comp_def] at widths
  have blocks : tables.flatMap (fun t => List.replicate t.width (hs.getD t.opcode 0)) =
      ([(15, 0), (15, 1), (8, 2), (13, 3), (14, 4), (137, 5)].map fun x : Nat × Nat => (x.1, hs.getD x.2 0)).flatMap
        fun x => List.replicate x.1 x.2 := by
    rw [← widths, List.flatMap_map]
  simp only [columnKappas, blocks]
  rfl

private theorem range_getD (left right : List Nat) :
    (List.range left.length).map (fun c => (left ++ right).getD c 0) = left := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp only [List.length_map, List.length_range] at h₁
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h₂, h₂]

/-- The sizes of the committed columns at a layout's column sizes are the blocks of `stackGroups`. -/
theorem committedColumns_groups (m b : Nat) (hs : List Nat) :
    (committedColumns (columnKappas m b hs).length).map ((columnKappas m b hs).getD · 0) =
      groupSizes (stackGroups m b hs) := by
  obtain ⟨columns, tail, -⟩ := columns_facts
  have length : (columnKappas m b hs).length = 208 := by
    rw [columnKappas_groups]
    simp only [groupSizes, List.length_flatMap, List.length_replicate]
    rfl
  have front : (groupSizes ((stackGroups m b hs).take 8)).length = 71 := by
    simp only [groupSizes, List.length_flatMap, List.length_replicate]
    rfl
  rw [length, columns, List.map_append, columnKappas_groups]
  have split : groupSizes ((stackGroups m b hs).take 8 ++ [(137, hs.getD opKeccak 0)]) =
      groupSizes ((stackGroups m b hs).take 8) ++ List.replicate 137 (hs.getD opKeccak 0) := by
    simp [groupSizes]
  rw [split, ← front, range_getD, front]
  have rest : ((List.range' 71 137).filter fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns).map
      (fun c => (groupSizes ((stackGroups m b hs).take 8) ++ List.replicate 137 (hs.getD opKeccak 0)).getD c 0) =
      List.replicate 35 (hs.getD opKeccak 0) := by
    rw [← tail, List.eq_replicate_iff]
    refine ⟨List.length_map _, ?_⟩
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have range := List.mem_range'.mp (List.mem_filter.mp hc).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), front, List.getElem?_replicate]
    simp only [show c - 71 < 137 by omega, ite_true, Option.getD_some]
  rw [rest]
  simp only [groupSizes, stackGroups, List.take, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

/-- Column `j` of group `g` of the stack sits at its group's offset plus `j` columns of the group's size. -/
theorem placementsOf_group (m b : Nat) (hs : List Nat) (g j : Nat) (hg : g < (stackGroups m b hs).length)
    (hj : j < ((stackGroups m b hs).getD g (0, 0)).1) :
    (placementsOf (columnKappas m b hs)).1[(committedColumns (columnKappas m b hs).length).getD
        (groupStart (stackGroups m b hs) g + j) 0]? =
      some (some { variableCount := ((stackGroups m b hs).getD g (0, 0)).2,
                   index := groupOffset (stackGroups m b hs) g + j * 2 ^ ((stackGroups m b hs).getD g (0, 0)).2 }) := by
  obtain ⟨inside, size⟩ := groupSizes_block _ g j hg hj
  have sizes := committedColumns_groups m b hs
  have hp : groupStart (stackGroups m b hs) g + j < (committedColumns (columnKappas m b hs).length).length := by
    simpa [← sizes] using inside
  have closed := (placementsOf_closed (columnKappas m b hs)).1 _ hp
  simp only [sizes] at closed
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, closed, size, blockOffset, size,
    offsetAt_group _ g j hg hj]

private theorem keccakSlot_base (c slot : Nat) (inSlot : keccakSlot c = some slot) : 71 ≤ c := by
  unfold keccakSlot at inSlot
  rw [columns_facts.2.2.2.1] at inSlot
  split at inSlot
  · assumption
  · contradiction

/-- A column in slot `slot` of `q_keccak` sits at `q_keccak`'s offset plus `slot` blocks of the `KECCAK` height. -/
theorem placementsOf_slot (m b : Nat) (hs : List Nat) (c slot : Nat) (hc : c < (columnKappas m b hs).length)
    (inSlot : keccakSlot c = some slot) :
    (placementsOf (columnKappas m b hs)).1[c]? =
      some (some { variableCount := hs.getD opKeccak 0,
                   index := groupOffset (stackGroups m b hs) 2 + slot * 2 ^ hs.getD opKeccak 0 }) := by
  have base := keccakSlot_base c slot inSlot
  have length : (columnKappas m b hs).length = 208 := by
    rw [columnKappas_groups]
    simp only [groupSizes, List.length_flatMap, List.length_replicate]
    rfl
  have kappa : (columnKappas m b hs)[c] = hs.getD opKeccak 0 := by
    have front : (groupSizes ((stackGroups m b hs).take 8)).length = 71 := by
      simp only [groupSizes, List.length_flatMap, List.length_replicate]
      rfl
    have split : columnKappas m b hs =
        groupSizes ((stackGroups m b hs).take 8) ++ List.replicate 137 (hs.getD opKeccak 0) := by
      rw [columnKappas_groups]
      simp [groupSizes]
    simp only [split, List.getElem_append_right (show (groupSizes ((stackGroups m b hs).take 8)).length ≤ c by omega),
      List.getElem_replicate]
  have queue := stackOffsets_group (stackGroups m b hs) 2 0 (by simp [stackGroups]) (by simp [stackGroups])
  simp only [placementsOf, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hc, Option.map_some,
    Nat.zero_add, inSlot, kappa]
  have queueIndex : (committedColumns (columnKappas m b hs).length).idxOf qkeccak = 5 := by
    rw [length]
    exact columns_facts.2.2.1
  change some (some ({ variableCount := hs.getD opKeccak 0,
                       index := (LeanVM.Protocol.Verifier.stackOffsets ((committedColumns (columnKappas m b
                                                                                            hs).length).map
                         ((columnKappas m b hs).getD · 0))).1.getD
                         ((committedColumns (columnKappas m b hs).length).idxOf qkeccak) 0 +
                         slot * 2 ^ hs.getD opKeccak 0 } :
    Placement)) = _
  rw [queueIndex, committedColumns_groups, show 5 = groupStart (stackGroups m b hs) 2 + 0 by rfl, queue]
  simp

/-- The stack's log-size and lanes at a layout's column sizes, from the total `Σ count · 2^size` of its groups. -/
theorem placementsOf_stack (m b : Nat) (hs : List Nat) :
    let total := ((stackGroups m b hs).map fun g => g.1 * 2 ^ g.2).sum
    (placementsOf (columnKappas m b hs)).2.1 = max LeanVM.Parameters.Whir.minLogStack (bitLength (total - 1)) ∧
    (placementsOf (columnKappas m b hs)).2.2 =
      ((total - 1) >>> ((placementsOf (columnKappas m b hs)).2.1 - LeanVM.Parameters.Whir.initialFold)) + 1 := by
  intro total
  obtain ⟨-, log, lanes⟩ := placementsOf_closed (columnKappas m b hs)
  simp only [committedColumns_groups, groupSizes_total] at log lanes
  have positive : 0 < total := by
    have : 4 * 2 ^ m ≤ total := by simp [total, stackGroups]
    have := Nat.two_pow_pos m
    omega
  exact ⟨log, by rw [lanes, committedLanes_shift _ _ positive]⟩

private theorem columnKappas_length (m b : Nat) (hs : List Nat) : (columnKappas m b hs).length = 208 := by
  rw [columnKappas_groups]
  simp only [groupSizes, List.length_flatMap, List.length_replicate]
  rfl

/-- Each placement of the stack at a layout's column sizes is aligned to its size and lies inside the stack. -/
theorem placementsOf_aligned (m b : Nat) (hs : List Nat) (c : Nat) (p : Placement)
    (placed : (placementsOf (columnKappas m b hs)).1[c]? = some (some p)) :
    2 ^ p.variableCount ∣ p.index ∧ p.index + 2 ^ p.variableCount ≤ 2 ^ (placementsOf (columnKappas m b hs)).2.1 := by
  have hc : c < (columnKappas m b hs).length := by
    have := (List.getElem?_eq_some_iff.mp placed).1
    simpa [placementsOf] using this
  obtain ⟨-, log, -⟩ := placementsOf_closed (columnKappas m b hs)
  simp only [committedColumns_groups] at log
  have inside : ((groupSizes (stackGroups m b hs)).map (2 ^ ·)).sum ≤
      2 ^ (placementsOf (columnKappas m b hs)).2.1 := by
    have total := (stackOffsets_log (groupSizes (stackGroups m b hs))).2
    rw [(stackOffsets_log (groupSizes (stackGroups m b hs))).1] at total
    rw [log]
    exact Nat.le_trans total (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  cases slot : keccakSlot c with
  | some s =>
    rw [placementsOf_slot m b hs c s hc slot] at placed
    obtain rfl := Option.some_inj.mp (Option.some_inj.mp placed)
    have small : s < 64 := by
      have := columns_facts.2.2.2.2.2.2 c (by rw [← columnKappas_length m b hs]; exact hc)
      simpa [slot] using this
    have two : 2 < (stackGroups m b hs).length := by simp [stackGroups]
    have one : 0 < ((stackGroups m b hs).getD 2 (0, 0)).1 := by simp [stackGroups]
    obtain ⟨start, size⟩ := groupSizes_block (stackGroups m b hs) 2 0 two one
    have queue := stackOffsets_group (stackGroups m b hs) 2 0 two one
    rw [stackOffsets_offset _ _ start] at queue
    simp only [Nat.zero_mul, Nat.add_zero] at queue start size
    have kappa : ((stackGroups m b hs).getD 2 (0, 0)).2 = hs.getD opKeccak 0 + 6 := by
      simp [stackGroups, columns_facts.2.2.2.2.2.1]
    have aligned := blockOffset_aligned (groupSizes (stackGroups m b hs)) (groupStart (stackGroups m b hs) 2)
    have fits := blockOffset_fits (groupSizes (stackGroups m b hs)) (groupStart (stackGroups m b hs) 2) start
    rw [queue, size, kappa] at aligned fits
    have step : 2 ^ (hs.getD opKeccak 0 + 6) = 64 * 2 ^ hs.getD opKeccak 0 := by rw [Nat.pow_add]; omega
    have room : s * 2 ^ hs.getD opKeccak 0 + 2 ^ hs.getD opKeccak 0 ≤ 64 * 2 ^ hs.getD opKeccak 0 := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ small
    refine ⟨Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right _ 6)) aligned) (Nat.dvd_mul_left _ _), ?_⟩
    dsimp only
    omega
  | none =>
    by_cases virtual : c ∈ LeanVM.Protocol.Verifier.keccakVirtualColumns
    · simp [placementsOf, List.getElem?_zipIdx, List.getElem?_eq_getElem hc, slot, virtual] at placed
    · have member : c ∈ committedColumns (columnKappas m b hs).length := by
        simp [committedColumns, hc, slot, virtual]
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem member
      rw [(placementsOf_closed (columnKappas m b hs)).1 q hq] at placed
      obtain rfl := Option.some_inj.mp (Option.some_inj.mp placed)
      simp only [committedColumns_groups]
      refine ⟨blockOffset_aligned _ _, Nat.le_trans (blockOffset_fits _ _ ?_) inside⟩
      simpa [← committedColumns_groups m b hs] using hq

end VerifierCircuit.Proof
