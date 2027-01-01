module

public import VerifierCircuit.Proof.StackUReads
public import VerifierCircuit.Proof.BusOffsetsStack
import Batteries.Control.Lemmas
import Mathlib.Data.List.ReduceOption
import VerifierCircuit.Proof.SizesUOrderStep

/-! # The blocks of the columns read as the stock column placements

A run of blocks laid out by `Order.layOut` reads as the closed-form placements of its sizes (`blocks_read`). The
columns of `Stacking.new` take the stacked blocks in column order, a column of a `q_keccak` slot takes the block of
`q_keccak` shifted by its slot, and a `KECCAK` virtual column takes no block. They read as the stock column
placements of `placementsOf` (`columns_read`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement columnKappas gpow keccakSlot keccakVirtualColumns opKeccak placementsOf qkeccak
  stackOffsets)

/-- The run of `next` over the column sources of `Stacking.new`, which hands out the stacked blocks in order. -/
def nextBlocks (sources : List (Option Source)) : StateT (List Block) Option (List (Option Block)) :=
  sources.mapM fun (source : Option Source) => source.mapM fun _ => (do
    let state ← get
    match state with
    | block :: rest => do
      set rest
      pure block
    | _ => failure : StateT (List Block) Option Block)

/-- Each source of the run of `next` takes the block after the blocks of the sources before it. -/
theorem nextBlocks_at {sources : List (Option Source)} {blocks : List Block} {columns : List (Option Block)}
    {rest : List Block} (run : (nextBlocks sources).run blocks = some (columns, rest)) :
    columns.length = sources.length ∧ ∀ (c : Nat) (hc : c < sources.length),
      columns[c]? = some (sources[c].bind fun _ => blocks[(sources.take c).reduceOption.length]?) := by
  induction sources generalizing blocks columns rest with
  | nil =>
    cases run
    simp
  | cons source sources ih =>
    unfold nextBlocks at run
    rw [List.mapM_cons, StateT.run_bind] at run
    obtain ⟨⟨column, mid⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at run
    obtain ⟨⟨columns', rest'⟩, others, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    obtain ⟨length, at'⟩ := ih others
    cases source with
    | none =>
      cases first
      refine ⟨by simp [length], fun c hc => ?_⟩
      cases c with
      | zero => rfl
      | succ c => simpa [List.reduceOption_cons_of_none] using at' c (by simpa using hc)
    | some _ =>
      cases blocks with
      | nil => simp [Option.mapM, StateT.run_failure] at first
      | cons block blocks =>
        cases first
        refine ⟨by simp [length], fun c hc => ?_⟩
        cases c with
        | zero => rfl
        | succ c => simpa [List.reduceOption_cons_of_some] using at' c (by simpa using hc)

/-- A column of `Stacking.new` at the column `y.2` with the stacked block `y.1`. A column with a stacked block keeps
it, a column of a slot of `q_keccak` has the block of the `KECCAK` height at `x^(slot 2^h)` times the power of
`qk`, and another column has no block. -/
def ColumnBlock (w : Word → UInt64) (qk : Block) (h : Nat) (y : Option Block × Nat) (column : Option Block) : Prop :=
  (∀ block, y.1 = some block → column = some block) ∧
  (y.1 = none → keccakSlot y.2 = none → column = none) ∧
  ∀ slot, y.1 = none → keccakSlot y.2 = some slot → ∃ block, column = some block ∧
    block.kappa = (2 + opKeccak, 0) ∧ eval w block.power = eval w qk.power * gpow (slot * 2 ^ h)

/-- Blocks whose kappas read as `sizes` and whose powers read as the offsets of `stackOffsets sizes` read as the
closed-form placements of `sizes`. -/
theorem blocks_read {w : Word → UInt64} {value : Source → Nat} {blocks : List Block} {sizes : List Nat}
    (kappas : blocks.map (value ·.kappa) = sizes)
    (powers : blocks.map (fun block => eval w block.power) = (stackOffsets sizes).1.map gpow) :
    List.Forall₂ (BlockReads w value) blocks ((List.range sizes.length).map fun i =>
      ({ variableCount := sizes.getD i 0, index := blockOffset sizes i } : Placement)) := by
  subst kappas
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h₁ h₂ => ⟨by simp [List.getD_eq_getElem?_getD, h₁], ?_⟩⟩
  have hi : i < (blocks.map (value ·.kappa)).length := by simpa using h₁
  have at' := congrArg (·[i]?) powers
  simp only [List.getElem?_map, List.getElem?_eq_getElem h₁] at at'
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  rw [← stackOffsets_offset _ i hi, List.getD_eq_getElem?_getD]
  cases e : (stackOffsets (blocks.map (value ·.kappa))).1[i]? with
  | none => simp [e] at at'
  | some x => simpa [e] using at'

/-- The sources of the kept entries of a masked list before `c` are the entries of the unmasked list at the kept
indices below `c`. -/
private theorem masked_take (U : List Source) (q : Nat → Prop) [DecidablePred q] (f : Source → Nat) :
    ∀ c ≤ U.length, ((U.zipIdx.map fun x => if q x.2 then none else some x.1).take c).reduceOption.map f =
      ((List.range c).filter fun i => ¬ q i).map ((U.map f).getD · 0) := by
  intro c
  induction c with
  | zero => simp [List.reduceOption]
  | succ c ih =>
    intro hc
    have inside : c < U.length := by omega
    rw [List.take_add_one, List.reduceOption, List.filterMap_append, ← List.reduceOption, List.map_append,
      ih (by omega), List.range_succ, List.filter_append, List.map_append]
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem inside, Option.map_some,
      Nat.zero_add, Option.toList_some]
    by_cases hq : q c
    · simp [hq, List.reduceOption]
    · simp [hq, List.reduceOption, List.getD_eq_getElem?_getD, inside]

/-- The kept index `c` sits after the kept indices below it. -/
private theorem filter_range_at (p : Nat → Prop) [DecidablePred p] {c n : Nat} (hc : c < n) (keep : p c) :
    ((List.range n).filter fun i => p i)[((List.range c).filter fun i => p i).length]? = some c := by
  have split : List.range n = List.range c ++ c :: List.range' (c + 1) (n - c - 1) := by
    have joined := List.range'_append_1 (s := 0) (m := c) (n := n - c - 1 + 1)
    rw [Nat.zero_add] at joined
    rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ, joined]
    congr 1
    omega
  rw [split, List.filter_append, List.filter_cons_of_pos (by simpa using keep),
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The column sources of `Stacking.new` before the mask of the slot and the virtual columns. -/
private def columnSources (b : Nat) : List Source :=
  [(1, 0), (1, 0), (1, 0), (1, 0), (0, b), (2 + opKeccak, LeanVM.Protocol.Verifier.qkeccakSlotBits)] ++
    LeanVM.Protocol.Verifier.tables.zipIdx.flatMap fun (t, table) => List.replicate t.width (2 + table, 0)

private theorem columnKappaSources_masked (b : Nat) :
    columnKappaSources b = (columnSources b).zipIdx.map fun x =>
      if (keccakSlot x.2).isSome ∨ x.2 ∈ keccakVirtualColumns then none else some x.1 := rfl

/-- The kappa values of the column sources are the stock column sizes. -/
private theorem columnSources_values (b m : Nat) (hs : List Nat) :
    (columnSources b).map (kappaValue m hs) = columnKappas m b hs := by
  have opcodes : (LeanVM.Protocol.Verifier.tables.zipIdx.flatMap fun (t, table) =>
      List.replicate t.width ((2 + table, 0) : Source)) =
      LeanVM.Protocol.Verifier.tables.flatMap fun t => List.replicate t.width (2 + t.opcode, 0) := by
    decide +kernel
  simp only [columnSources, opcodes, columnKappas, List.map_append, List.map_flatMap, List.map_replicate]
  have two : ∀ x : Nat, ¬ 2 + x = 1 := fun x => by omega
  simp [kappaValue, opKeccak, two]

/-- A `KECCAK` virtual column outside the slots has no placement. -/
private theorem placementsOf_virtual (kappas : List Nat) (c : Nat) (hc : c < kappas.length)
    (slot : keccakSlot c = none) (virtual : c ∈ keccakVirtualColumns) : (placementsOf kappas).1[c]? = some none := by
  simp only [placementsOf, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hc, Option.map_some,
    Nat.zero_add, slot]
  simp [virtual]

/-- The columns of `Stacking.new` read as the stock column placements at the memory log `m`, the bytecode log `b` and
the table heights `hs`. -/
theorem columns_read {w : Word → UInt64} {b m : Nat} {hs : List Nat} {blocks : List Block}
    {byColumn columns : List (Option Block)} {rest : List Block} {qk : Block}
    (kappas : blocks.map (·.kappa) = (columnKappaSources b).reduceOption)
    (powers : blocks.map (fun block => eval w block.power) =
      (stackOffsets ((columnKappaSources b).reduceOption.map (kappaValue m hs))).1.map gpow)
    (run : (nextBlocks (columnKappaSources b)).run blocks = some (byColumn, rest))
    (qkAt : byColumn[qkeccak]?.join = some qk)
    (each : List.Forall₂ (ColumnBlock w qk (hs.getD opKeccak 0)) byColumn.zipIdx columns) :
    List.Forall₂ (Option.Rel (BlockReads w (kappaValue m hs))) columns (placementsOf (columnKappas m b hs)).1 := by
  let V := kappaValue m hs
  let K := columnKappas m b hs
  let q := fun c => (keccakSlot c).isSome ∨ c ∈ keccakVirtualColumns
  let C := committedColumns K.length
  let sizes := C.map (K.getD · 0)
  have masked := columnKappaSources_masked b
  have values : (columnSources b).map V = K := columnSources_values b m hs
  have sLength : (columnKappaSources b).length = (columnSources b).length := by rw [masked]; simp
  have kLength : K.length = (columnSources b).length := by rw [← values]; simp
  have pLength : (placementsOf K).1.length = (columnSources b).length := by simp [placementsOf, kLength]
  have committed : C = (List.range (columnSources b).length).filter fun i => ¬ q i := by
    simp only [C, committedColumns, kLength]
    refine List.filter_congr fun c _ => ?_
    simp [q, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]
  have before (c : Nat) (hc : c ≤ (columnSources b).length) :
      ((columnKappaSources b).take c).reduceOption.map V = ((List.range c).filter fun i => ¬ q i).map (K.getD · 0) := by
    rw [masked, ← values]
    exact masked_take _ q V c hc
  have stackSizes : (columnKappaSources b).reduceOption.map V = sizes := by
    have := before _ le_rfl
    rwa [← sLength, List.take_length, sLength, ← committed] at this
  have stacked := blocks_read (w := w) (value := V) (blocks := blocks) (sizes := sizes)
    (by rw [← stackSizes, ← kappas, List.map_map]; simp [Function.comp_def, V])
    (by rw [powers, stackSizes])
  have atStack (k : Nat) (block : Block) (found : blocks[k]? = some block) :
      ∃ hk : k < C.length, (placementsOf K).1[C[k]]? =
        some (some { variableCount := sizes.getD k 0, index := blockOffset sizes k }) ∧
        BlockReads w V block { variableCount := sizes.getD k 0, index := blockOffset sizes k } := by
    obtain ⟨p, hp, reads⟩ := forall₂_getElem? stacked found
    have hk : k < C.length := by simpa [sizes] using (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.getElem?_map, List.getElem?_range (show k < sizes.length by simpa [sizes] using hk),
      Option.map_some, Option.some_inj] at hp
    exact ⟨hk, (placementsOf_closed K).1 k hk, hp ▸ reads⟩
  have position (c : Nat) (hc : c < (columnSources b).length) (keep : ¬ q c) :
      ((columnKappaSources b).take c).reduceOption.length = ((List.range c).filter fun i => ¬ q i).length ∧
        C[((List.range c).filter fun i => ¬ q i).length]? = some c := by
    refine ⟨by simpa using congrArg List.length (before c hc.le), ?_⟩
    rw [committed]
    exact filter_range_at (fun i => ¬ q i) hc keep
  have sourceAt (c : Nat) (hc : c < (columnSources b).length) :
      (columnKappaSources b)[c]? = (columnSources b)[c]?.map fun u => if q c then none else some u := by
    rw [masked]
    simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]
    rfl
  have qkeccakBlock : blocks[5]? = some qk := by
    have hq : (5 : Nat) < (columnSources b).length := by rw [← kLength]; simp [K, columnKappas]
    have keep : ¬ q 5 := by decide
    obtain ⟨k, -⟩ := position 5 hq keep
    have five : ((List.range 5).filter fun i => ¬ q i).length = 5 := by decide
    obtain ⟨len, at'⟩ := nextBlocks_at run
    have := at' 5 (by rw [sLength]; exact hq)
    have source : (columnKappaSources b)[5]'(by rw [sLength]; exact hq) = some (columnSources b)[5] := by
      have := sourceAt 5 hq
      rw [List.getElem?_eq_getElem (by rw [sLength]; exact hq), List.getElem?_eq_getElem hq] at this
      simpa [keep] using this
    rw [source] at this
    simp only [Option.bind_some, k, five] at this
    simpa [qkeccak, this] using qkAt
  obtain ⟨byLength, byAt⟩ := nextBlocks_at run
  have qkeccakPlace : (placementsOf K).1[qkeccak]? =
      some (some { variableCount := sizes.getD 5 0, index := blockOffset sizes 5 }) := by
    obtain ⟨hk, place, -⟩ := atStack 5 qk qkeccakBlock
    have keep : ¬ q 5 := by decide
    have five : ((List.range 5).filter fun i => ¬ q i).length = 5 := by decide
    have at5 := (position 5 (by simpa [C] using Nat.lt_of_lt_of_le hk (List.length_filter_le _ _ |>.trans
      (by simp [kLength]))) keep).2
    rw [five, List.getElem?_eq_getElem hk, Option.some_inj] at at5
    rwa [at5] at place
  have qkeccakReads := (atStack 5 qk qkeccakBlock).2.2
  refine forall₂_of_getElem? (by rw [← each.length_eq, List.length_zipIdx,
    byLength, sLength, ← pLength]) fun c column placement hcol hp => ?_
  have hc : c < (columnSources b).length := by rw [← pLength]; exact (List.getElem?_eq_some_iff.mp hp).1
  have hcS : c < (columnKappaSources b).length := by rw [sLength]; exact hc
  have hcK : c < K.length := by rw [kLength]; exact hc
  obtain ⟨y, hy, step⟩ := forall₂_getElem? each.flip hcol
  obtain ⟨keepBlock, none_none, slotBlock⟩ := step
  have yAt : y = ((columnKappaSources b)[c]'hcS |>.bind fun _ =>
      blocks[((columnKappaSources b).take c).reduceOption.length]?, c) := by
    rw [List.getElem?_zipIdx, byAt c hcS] at hy
    simpa using hy.symm
  have source := sourceAt c hc
  rw [List.getElem?_eq_getElem hcS, List.getElem?_eq_getElem hc, Option.map_some, Option.some_inj] at source
  by_cases hq : q c
  · simp only [source, hq, ↓reduceIte, Option.bind_none] at yAt
    subst yAt
    cases slot : keccakSlot c with
    | none =>
      rw [none_none rfl slot]
      have virtual : c ∈ keccakVirtualColumns := by simpa [q, slot] using hq
      rw [placementsOf_virtual K c hcK slot virtual, Option.some_inj] at hp
      subst hp
      exact Option.Rel.none
    | some slotIndex =>
      obtain ⟨block, rfl, kappa, power⟩ := slotBlock slotIndex rfl slot
      rw [placementsOf_slot m b hs c slotIndex hcK slot, Option.some_inj] at hp
      subst hp
      have group := placementsOf_group m b hs 2 0 (by simp [stackGroups]) (by simp [stackGroups])
      have start : groupStart (stackGroups m b hs) 2 + 0 = 5 := by simp [groupStart, stackGroups]
      have at5 : (committedColumns (columnKappas m b hs).length).getD 5 0 = qkeccak := by
        have keep : ¬ q 5 := by decide
        have five : ((List.range 5).filter fun i => ¬ q i).length = 5 := by decide
        have := (position 5 (by rw [← kLength]; simp [K, columnKappas]) keep).2
        rw [five] at this
        rw [List.getD_eq_getElem?_getD]
        change (C[5]?).getD 0 = 5
        rw [this]
        rfl
      rw [start, at5, qkeccakPlace] at group
      have offset : blockOffset sizes 5 = groupOffset (stackGroups m b hs) 2 := by
        simpa using congrArg (Option.map (Option.map (·.index))) group
      refine Option.Rel.some ⟨by rw [kappa]; simp [kappaValue, opKeccak], ?_⟩
      rw [power, qkeccakReads.2, offset]
      simp [gpow, pow_add]
  · simp only [source, hq, ↓reduceIte, Option.bind_some] at yAt
    obtain ⟨count, at'⟩ := position c hc hq
    have hk := (List.getElem?_eq_some_iff.mp at').1
    have inside : ((List.range c).filter fun i => ¬ q i).length < blocks.length := by
      have := congrArg List.length kappas
      simp only [List.length_map] at this
      rw [this, ← List.length_map (f := V), stackSizes]
      simpa [sizes] using hk
    rw [count, List.getElem?_eq_getElem inside] at yAt
    subst yAt
    obtain ⟨_, place, reads⟩ := atStack _ _ (List.getElem?_eq_getElem inside)
    rw [List.getElem?_eq_getElem hk, Option.some_inj] at at'
    rw [at', hp, Option.some_inj] at place
    rw [keepBlock _ rfl, place]
    exact Option.Rel.some reads

end VerifierCircuit.Proof
