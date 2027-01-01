module

public import VerifierCircuit.Proof.BusSidesUFront
public import VerifierCircuit.Proof.StackUReads
import Mathlib.Data.List.Basic
public import VerifierCircuit.Proof.SizesUBlocksBus

/-! # The stock bus sides at a point continued by zeros

The GKR point of a range is the point of the class continued by zeros. Each placement of a side of a class lies inside
the cube of the bus depth of the class (`stockSide_fits`), so its selector does not change under the zeros
(`eqAbove_zeros`), and the stock sides read the same at both points (`stockThree_zeros`). The pull side has the
placements of the push side (`busBlocks_pull_rows`), and the count side lies inside the cube of the push side, because
each table has fewer count columns than pushes. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout BusBlock Placement busBlocks busLayout eqEval selectorPoint tables)

/-- Zeros after a point leave the selector of a placement inside the cube of the point unchanged. -/
theorem eqAbove_zeros (p : Placement) (y : List E) (k : Nat) (aligned : 2 ^ p.variableCount ∣ p.index)
    (fits : p.index + 2 ^ p.variableCount ≤ 2 ^ y.length) : p.eqAbove (y ++ List.replicate k 0) = p.eqAbove y := by
  have inside : p.index < 2 ^ y.length := by have := Nat.two_pow_pos p.variableCount; omega
  have size : p.variableCount ≤ y.length := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have bits := selectorPoint_aligned p.index p.variableCount y.length p.variableCount (y.length + k) aligned inside
    le_rfl size (by omega)
  have len : (selectorPoint (p.index >>> p.variableCount) (y.length - p.variableCount)).length =
      (y.drop p.variableCount).length := by simp [selectorPoint]
  unfold Placement.eqAbove
  rw [List.length_append, List.length_replicate, bits, List.drop_append_of_le_length size, Nat.sub_self,
    List.replicate_zero, List.nil_append, Nat.add_sub_cancel_left]
  simpa using eqEval_zeros _ _ [] [] k len

/-- Zeros after the point leave a stock side unchanged when its placements lie inside the cube of the point and its
blocks have at most as many variables as the point. -/
theorem accumulateSide_zeros (gs : StockGrid) (side : Nat) (blocks : List BusBlock)
    (layout : LeanVM.Protocol.Verifier.BusLayout) (known ws : List E) (beta : E) (y : List E) (tree : E) (k : Nat)
    (fits : ∀ p ∈ layout.framework ++ layout.tables,
      2 ^ p.variableCount ∣ p.index ∧ p.index + 2 ^ p.variableCount ≤ 2 ^ y.length)
    (rows : ∀ b ∈ blocks, b.logRows ≤ y.length) :
    LeanVM.Protocol.Verifier.accumulateSide gs side blocks layout known ws beta (y ++ List.replicate k 0) tree =
      LeanVM.Protocol.Verifier.accumulateSide gs side blocks layout known ws beta y tree := by
  have select (ps : List Placement) (inside : ∀ p ∈ ps, p ∈ layout.framework ++ layout.tables) :
      ps.map (·.eqAbove (y ++ List.replicate k 0)) = ps.map (·.eqAbove y) :=
    List.map_congr_left fun p hp => eqAbove_zeros p y k (fits p (inside p hp)).1 (fits p (inside p hp)).2
  have form (pt : List E) : LeanVM.Protocol.Verifier.accumulateSide gs side blocks layout known ws beta pt tree =
      ((sideTableValues blocks (layout.tables.map (·.eqAbove pt)) ws beta side pt gs).1,
        tree + LeanVM.Protocol.Verifier.dot (layout.framework.map (·.eqAbove pt)) (known.map (beta + ·)) +
          (LeanVM.Protocol.Verifier.sumE (layout.framework.map (·.eqAbove pt) ++ layout.tables.map (·.eqAbove pt)) + 1)
              +
          (sideTableValues blocks (layout.tables.map (·.eqAbove pt)) ws beta side pt gs).2) :=
    rfl
  have fold (ts : List E) : sideTableValues blocks ts ws beta side (y ++ List.replicate k 0) gs =
      sideTableValues blocks ts ws beta side y gs := by
    unfold sideTableValues
    apply List.foldl_ext
    rintro ⟨_, _⟩ ⟨_, b⟩ hit
    simp only [stockSideBlock, List.take_append_of_le_length (rows b (List.of_mem_zip hit).2)]
  rw [form, form, select _ fun p hp => List.mem_append_left _ hp, select _ fun p hp => List.mem_append_right _ hp,
    fold]

/-- Each table pushes and pulls in pairs, so the pull side has the sizes of the push side. -/
theorem busBlocks_pull_rows (hs ns : List Nat) :
    (busBlocks hs ns).2.1.map (·.logRows) = (busBlocks hs ns).1.map (·.logRows) := by
  have pairs : ∀ t ∈ tables, t.flushes.pull.length = t.flushes.push.length := by decide +kernel
  simp only [busBlocks, List.map_flatMap, List.map_map, Function.comp_def, List.map_const']
  exact List.flatMap_congr fun x hit => by rw [pairs x.1 (List.of_mem_zip hit).1]

private theorem flatMap_sum_le {α : Type} (rows : List α) (f g c : α → Nat) (le : ∀ x ∈ rows, f x ≤ g x) :
    (rows.flatMap fun x => List.replicate (f x) (c x)).sum ≤ (rows.flatMap fun x =>
      List.replicate (g x) (c x)).sum := by
  induction rows with
  | nil => simp
  | cons x rows ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_replicate, smul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le x (by simp))) (ih fun y hy => le y (by simp [hy]))

/-- Each placement of a stock side of a class with the blocks of `busBlocks` is aligned and lies inside the cube of the
bus depth of the class. -/
theorem stockSide_fits (lc : Layout) (ns : List Nat) (blocks : (lc.push, lc.pull, lc.count) =
    busBlocks lc.tableLogHeights ns) (side : Nat) :
    ∀ p ∈ (stockSide lc side).framework ++ (stockSide lc side).tables,
      2 ^ p.variableCount ∣ p.index ∧ p.index + 2 ^ p.variableCount ≤ 2 ^ busDepth lc := by
  have push : lc.push = (busBlocks lc.tableLogHeights ns).1 := congrArg (·.1) blocks
  have pull : lc.pull = (busBlocks lc.tableLogHeights ns).2.1 := congrArg (·.2.1) blocks
  have count : lc.count = (busBlocks lc.tableLogHeights ns).2.2 := congrArg (·.2.2) blocks
  have samePull : busLayout [0, 1, lc.logMemory, lc.logBytecode] lc.pull =
      busLayout [0, 1, lc.logMemory, lc.logBytecode] lc.push := by
    simp only [busLayout, pull, push, busBlocks_pull_rows]
  intro p hp
  match side with
  | 0 => exact busLayout_aligned _ _ p hp
  | 1 =>
    simp only [stockSide, samePull] at hp
    exact busLayout_aligned _ _ p hp
  | side + 2 =>
    simp only [stockSide] at hp
    have countFits : 2 ^ p.variableCount ∣ p.index ∧ p.index + 2 ^ p.variableCount ≤
        ((lc.count.map (·.logRows)).map (2 ^ ·)).sum := by
      have all := (busLayout_closed [] lc.count).2.1
      rw [all] at hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact ⟨blockOffset_aligned _ _, by simpa using blockOffset_fits _ i (List.mem_range.mp hi)⟩
    have pushTotal := (stackOffsets_log ([0, 1, lc.logMemory, lc.logBytecode] ++ lc.push.map (·.logRows))).2
    have below : ((lc.count.map (·.logRows)).map (2 ^ ·)).sum ≤ ((lc.push.map (·.logRows)).map (2 ^ ·)).sum := by
      rw [push, count]
      simp only [busBlocks, List.map_flatMap, List.map_map, Function.comp_def, List.map_const', List.map_replicate]
      exact flatMap_sum_le (tables.zip (lc.tableLogHeights.zip ns)) (fun x => x.1.countColumns.length)
        (fun x => x.1.flushes.push.length) (fun x => 2 ^ x.2.1) fun x hit =>
          countColumns_le_push x.1 (List.of_mem_zip hit).1
    refine ⟨countFits.1, countFits.2.trans (below.trans (le_trans ?_ pushTotal))⟩
    simp only [List.map_append, List.sum_append]
    omega

/-- The stock sides read the same at the point of the class and at the point continued by zeros. -/
theorem stockThree_zeros (lc : Layout) (ns : List Nat) (hh : lc.tableLogHeights.length = tables.length)
    (hn : ns.length = tables.length) (blocks : (lc.push, lc.pull, lc.count) = busBlocks lc.tableLogHeights ns)
    (y ws : List E) (beta : E) (trees push pull : List E) (k : Nat) (depth : y.length = busDepth lc) :
    stockThree lc (y ++ List.replicate k 0) ws beta trees push pull = stockThree lc y ws beta trees push pull := by
  have fits (side : Nat) := depth ▸ stockSide_fits lc ns blocks side
  have push : lc.push = (busBlocks lc.tableLogHeights ns).1 := congrArg (·.1) blocks
  have pull : lc.pull = (busBlocks lc.tableLogHeights ns).2.1 := congrArg (·.2.1) blocks
  have count : lc.count = (busBlocks lc.tableLogHeights ns).2.2 := congrArg (·.2.2) blocks
  have rows : ∀ b ∈ lc.push ++ lc.pull ++ lc.count, b.logRows ≤ y.length := by
    intro b hb
    rw [push, pull, count] at hb
    obtain ⟨owner, height, _⟩ := busBlocks_owner _ ns hh hn b hb
    have mem : lc.tableLogHeights.getD b.owner 0 ∈ lc.tableLogHeights := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hh ▸ owner), Option.getD_some]
      exact List.getElem_mem _
    rw [height, depth, busDepth, push]
    exact busBlocks_depth lc.logMemory lc.logBytecode _ ns hh hn _ mem
  have z₀ := fun gs known ws beta tree => accumulateSide_zeros gs 0 lc.push (stockSide lc 0) known ws beta y tree k
    (fits 0) fun b hb => rows b (by simp [hb])
  have z₁ := fun gs known ws beta tree => accumulateSide_zeros gs 1 lc.pull (stockSide lc 1) known ws beta y tree k
    (fits 1) fun b hb => rows b (by simp [hb])
  have z₂ := fun gs known ws beta tree => accumulateSide_zeros gs 2 lc.count (stockSide lc 2) known ws beta y tree k
    (fits 2) fun b hb => rows b (by simp [hb])
  simp only [stockSide] at z₀ z₁ z₂
  simp only [stockThree, z₀, z₁, z₂]

end VerifierCircuit.Proof
