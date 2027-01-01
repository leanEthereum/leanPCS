module

public import Middle.Proof.WitnessNodes

/-!
# Packed elements and constants of a circuit

Registration adds at most one triple per operand (`packedOf_length_le`). A fully pinned triple is already a constant,
so at most two limbs of each packed element contribute to `constantsOf_length_le`.
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec.Middle Middle.Statement
open LeanPCS.Spec.VerifierCircuit (Circuit Ext Record Gate)

private theorem foldl_cost {α β : Type} (size : β → ℕ) (cost : α → ℕ) {step : β → α → β}
    (h : ∀ b x, size (step b x) ≤ size b + cost x) (xs : List α) (b : β) :
    size (xs.foldl step b) ≤ size b + (xs.map cost).sum := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact (ih _).trans (Nat.add_le_add_right (h b x) _)

private def present {α : Type} (cost : α → ℕ) (x : Option α) : ℕ := (x.map cost).getD 0

private theorem sum_present {α : Type} (xs : List (Option α)) (cost : α → ℕ) :
    ((xs.filterMap id).map cost).sum = (xs.map (present cost)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [← ih, present]

private theorem records_cost (c : Circuit) (k : ℕ) :
    ((recordsOf c).map (present fun _ ↦ k)).sum =
      k * ((c.shuffles.toList.map (·.src.length)).sum + (c.shuffles.toList.map (·.dst.length)).sum) := by
  rw [← sum_present, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  simp [recordsOf, List.rightpad, List.filterMap_flatMap, List.length_flatMap]

private theorem register_le (n : Nodes) (x : Ext) (gate : Bool) :
    (n.register x gate).triples.size ≤ n.triples.size + 1 := by
  unfold Nodes.register
  split <;> simp

private theorem gateStep_le (n : Nodes) (g : Gate) : (gateStep n g).triples.size ≤ n.triples.size + 4 :=
  foldl_cost (fun n : Nodes ↦ n.triples.size) (fun _ : ℕ ↦ 1)
    (step := fun n x ↦ n.register (operandOf g x) true) (fun _ _ ↦ register_le _ _ _) (List.range 4) n

private theorem recordStep_le (n : Nodes) (r : Option Record) :
    (recordStep n r).triples.size ≤ n.triples.size + present (fun _ ↦ 2) r := by
  rcases r with _ | ⟨a, b⟩
  · exact le_rfl
  · exact (register_le _ b false).trans (Nat.add_le_add_right (register_le n a false) 1)

/-- Each gate has four operands, each record on either side of a shuffle has two, and each element port has one. -/
theorem packedOf_length_le (c : Circuit) :
    (packedOf c).length ≤ 4 * c.gates.size +
      2 * ((c.shuffles.toList.map (·.src.length)).sum + (c.shuffles.toList.map (·.dst.length)).sum) +
      (c.ports.size - inputPorts) / 3 := by
  rw [packedOf, List.length_map, packedIdsOf, packed]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_range, nodesOf_eq]
  let size := fun n : Nodes ↦ n.triples.size
  refine (foldl_cost size (fun _ ↦ 1) (step := fun n x ↦ n.register x false)
    (fun n x ↦ register_le n x false) _ _).trans ?_
  refine (Nat.add_le_add_right (foldl_cost size _ recordStep_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (foldl_cost size (fun _ ↦ 4) gateStep_le _ _) _) _).trans ?_
  rw [records_cost, List.map_const', List.map_const']
  simp [size, elementCellsOf, mul_comm]

private def constantCost : Node → ℕ
  | .constant _ => 1
  | _ => 0

private def limbCost (n : Nodes) (j : ℕ) (t : Ext) : ℕ := constantCost (n.word t[j]!)

private def AtMostTwoPinned (n : Nodes) : Prop :=
  ∀ t ∈ n.triples, limbCost n 0 t + limbCost n 1 t + limbCost n 2 t ≤ 2

private theorem AtMostTwoPinned.register {n : Nodes} (h : AtMostTwoPinned n) (x : Ext) (gate : Bool) :
    AtMostTwoPinned (n.register x gate) := by
  unfold Nodes.register
  split
  · exact h
  · next hnew =>
    intro t ht
    rcases Array.mem_push.mp ht with ht | rfl
    · exact h t ht
    · change limbCost n 0 t + limbCost n 1 t + limbCost n 2 t ≤ 2
      cases h0 : n.pinned.lookup t[0] <;> cases h1 : n.pinned.lookup t[1] <;> cases h2 : n.pinned.lookup t[2] <;>
        simp [limbCost, constantCost, Nodes.word, getElem!_pos, h0, h1, h2]
      simp [Nodes.operand, vector_toList, h0, h1, h2] at hnew

private theorem atMostTwoPinned_nodesOf (c : Circuit) : AtMostTwoPinned (nodesOf c) := by
  rw [nodesOf_eq]
  refine foldl_invariant AtMostTwoPinned _ _ (fun _ _ _ h ↦ h.register _ _) _
    (foldl_invariant AtMostTwoPinned _ _ (fun _ r _ h ↦ ?_) _
      (foldl_invariant AtMostTwoPinned _ _ (fun _ _ _ h ↦ ?_) _ (by simp [AtMostTwoPinned])))
  · rcases r with _ | ⟨a, b⟩
    · exact h
    · exact (h.register a false).register b false
  · exact foldl_invariant AtMostTwoPinned _ _ (fun _ _ _ h' ↦ h'.register _ _) _ h

private theorem sum_cost_le {α : Type} {xs : List α} {cost : α → ℕ} {n : ℕ}
    (h : ∀ x ∈ xs, cost x ≤ n) : (xs.map cost).sum ≤ xs.length * n := by
  refine (List.sum_le_sum (g := fun _ ↦ n) h).trans ?_
  simp [List.map_const']

private theorem packed_limbCost (c : Circuit) :
    let n := nodesOf c
    let xs := packedOf c
    (xs.map (limbCost n 0)).sum + (xs.map (limbCost n 1)).sum + (xs.map (limbCost n 2)).sum ≤
      2 * xs.length := by
  dsimp only
  rw [← List.sum_map_add, ← List.sum_map_add, mul_comm]
  refine sum_cost_le fun t ht ↦ ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  have he' := List.mem_range.mp (List.mem_filter.mp he).1
  apply atMostTwoPinned_nodesOf
  rw [getElem!_pos (nodesOf c).triples e he']
  exact Array.getElem_mem he'

private def blockCost (b : ℕ × List (Option Node)) : ℕ := (b.2.map (present constantCost)).sum

private theorem rows_cost {α : Type} (k : ℕ) (xs : List α) (f : Option α → Option Node) (h : f none = none) :
    blockCost (rowsOf k fun i ↦ f xs[i]?) ≤ (xs.map fun x ↦ present constantCost (f (some x))).sum := by
  simp only [blockCost, rowsOf, List.map_map, Function.comp_def]
  generalize 2 ^ k = m
  induction m generalizing xs with
  | zero => simp
  | succ m ih =>
    cases xs with
    | nil => simp [h, present, List.map_const']
    | cons x xs =>
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.sum_cons]
      exact Nat.add_le_add_left (ih xs) _

private theorem map_rows_cost {α : Type} (k : ℕ) (xs : List α) (f : α → Node) :
    blockCost (rowsOf k fun i ↦ xs[i]?.map f) ≤ (xs.map fun x ↦ constantCost (f x)).sum :=
  rows_cost k xs (·.map f) rfl

private theorem constantCost_le (n : Node) : constantCost n ≤ 1 := by cases n <;> simp [constantCost]

private theorem nodes_cost (xs : List Node) : (xs.map constantCost).sum ≤ xs.length :=
  (sum_cost_le fun n _ ↦ constantCost_le n).trans (Nat.le_of_eq (Nat.mul_one _))

private theorem array_rows_cost {α : Type} (k : ℕ) (xs : Array α) (f : α → Node) :
    blockCost (rowsOf k fun i ↦ xs[i]?.map f) ≤ xs.size := by
  have h := map_rows_cost k xs.toList f
  simp only [Array.getElem?_toList] at h
  refine h.trans ?_
  simpa only [List.map_map, Function.comp_def, List.length_map, Array.length_toList] using nodes_cost (xs.toList.map f)

private theorem columns_cost {k n : ℕ} {f : ℕ → ℕ × List (Option Node)}
    (h : ∀ i, blockCost (f i) ≤ n) : (((List.range k).map f).map blockCost).sum ≤ k * n := by
  rw [List.map_map]
  exact (sum_cost_le fun i _ ↦ h i).trans (by simp)

private theorem nodeLists_cost (c : Circuit) :
    ((nodeLists c).map blockCost).sum ≤ 4 * c.gates.size + 50 * c.permutations.size + 2 * (packedOf c).length := by
  simp only [nodeLists, List.map_append, List.sum_append]
  refine (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_).trans (Nat.le_of_eq (Nat.add_zero _))
  · apply Nat.add_le_add <;> exact columns_cost fun _ ↦ array_rows_cost _ _ _
  · rw [show List.range 3 = [0, 1, 2] by rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
    refine (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_).trans (packed_limbCost c) <;> exact map_rows_cost _ _ _
  · rw [List.map_singleton, List.sum_singleton]
    refine (map_rows_cost _ _ _).trans ?_
    simp [constantCost, List.map_const']

private theorem recordLists_cost (c : Circuit) :
    ((recordLists c).map blockCost).sum ≤
      2 * ((c.shuffles.toList.map (·.src.length)).sum + (c.shuffles.toList.map (·.dst.length)).sum) := by
  refine (columns_cost (n := ((recordsOf c).map (present fun _ ↦ 1)).sum) ?_).trans ?_
  · intro k
    let f := fun r : Option (Option Record) ↦ (r.getD none).map fun (a, b) ↦
      (nodesOf c).node (if k = 0 then a else b) false
    refine (rows_cost _ (recordsOf c) f rfl).trans (List.sum_le_sum fun r _ ↦ ?_)
    cases r with
    | none => exact le_rfl
    | some r => exact constantCost_le _
  · rw [records_cost, one_mul]

private theorem blocks_cost (bs : List (ℕ × List (Option Node))) :
    ((bs.flatMap (·.2.filterMap id)).map constantCost).sum = (bs.map blockCost).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, sum_present, List.map_cons, List.sum_cons]
    rfl

/-- The constants come from occupied rows, with at most two constant limbs per pack and none in the element column. -/
theorem constantsOf_length_le (c : Circuit) :
    (constantsOf c).length ≤ 4 * c.gates.size + 50 * c.permutations.size + 2 * (packedOf c).length +
      2 * ((c.shuffles.toList.map (·.src.length)).sum + (c.shuffles.toList.map (·.dst.length)).sum) +
      (portNodes c).length := by
  unfold constantsOf
  refine (foldl_cost List.length constantCost ?_ _ _).trans ?_
  · intro acc node
    cases node with
    | constant v => simp only [constantCost]; split <;> simp
    | _ => exact le_rfl
  · rw [List.length_nil, zero_add, List.map_append, List.sum_append, blocks_cost, List.map_append, List.sum_append]
    exact Nat.add_le_add (Nat.add_le_add (nodeLists_cost c) (recordLists_cost c)) (nodes_cost _)

end Middle.Proof

end
