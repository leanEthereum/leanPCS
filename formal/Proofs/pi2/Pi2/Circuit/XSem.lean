module

public import Spec.Pi1.Record
public import Mathlib.Data.List.GetD

/-!
# π1's recorded graph's values, node by node

`Spec.Pi1.Graph.runWith`'s values, at Keccak-f[1600]: each node's value from those before it (`valuesOf`). A node
reads only its operands (`Node.reads`, `evalWith_congr`), so when they come before it, its value is its evaluation on
the whole array (`valuesOf_get`). π2's compiler expands the graph (`Spec.Pi2.Compile.expand`); the expanded graph's
values are the same function of its nodes (with no ring-weight node, it reads no kernel).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi1

/-- The indices a node's value reads: its operands, a ring weight's kernel. -/
def nodeReads (g : Graph) : Node → List Nat
  | .add a b | .mul a b => [a, b]
  | .hash s _ _ => [s]
  | .low h | .narrow h | .wide h _ => [h]
  | .bits v _ _ => [v]
  | .ringWeight k _ => g.kernels[k]!
  | _ => []

/-- **A node reads only its operands.** -/
theorem evalWith_congr (g : Graph) (iv pub stream : Spec.Bytes) (n : Node) {V V' : Array Value}
    (h : ∀ a ∈ nodeReads g n, V[a]! = V'[a]!) :
    (n.evalWith Spec.keccakPerm g iv pub stream V : Id Value) = n.evalWith Spec.keccakPerm g iv pub stream V' := by
  cases n with
  | add a b => simp only [Node.evalWith, h a (by simp [nodeReads]), h b (by simp [nodeReads])]
  | mul a b => simp only [Node.evalWith, h a (by simp [nodeReads]), h b (by simp [nodeReads])]
  | hash s f t => simp only [Node.evalWith, h s (by simp [nodeReads])]
  | low a => simp only [Node.evalWith, h a (by simp [nodeReads])]
  | narrow a => simp only [Node.evalWith, h a (by simp [nodeReads])]
  | wide a k => simp only [Node.evalWith, h a (by simp [nodeReads])]
  | bits v s w => simp only [Node.evalWith, h v (by simp [nodeReads])]
  | ringWeight k n =>
    simp only [Node.evalWith]
    have : (g.kernels[k]!).map (fun i ↦ V[i]!.toE) = (g.kernels[k]!).map (fun i ↦ V'[i]!.toE) :=
      List.map_congr_left fun i hi ↦ by rw [h i (by simpa [nodeReads] using hi)]
    rw [this]
  | const => rfl
  | statement => rfl
  | input => rfl
  | seed => rfl

/-- One node's value appended. -/
def evalStep (g : Graph) (iv pub stream : Spec.Bytes) (values : Array Value) (n : Node) : Array Value :=
  values.push (Id.run (n.evalWith Spec.keccakPerm g iv pub stream values))

/-- **The values of the nodes `nodes`**, each from those before it (`Graph.runWith`'s, at Keccak-f[1600]). -/
def valuesOf (g : Graph) (nodes : Array Node) (iv pub stream : Spec.Bytes) : Array Value :=
  nodes.foldl (evalStep g iv pub stream) #[]

theorem foldl_evalStep_size (g : Graph) (iv pub stream : Spec.Bytes) (L : List Node) (V : Array Value) :
    (L.foldl (evalStep g iv pub stream) V).size = V.size + L.length := by
  induction L generalizing V with
  | nil => simp
  | cons n L ih => rw [List.foldl_cons, ih]; simp [evalStep]; omega

theorem foldl_evalStep_keep (g : Graph) (iv pub stream : Spec.Bytes) (L : List Node) (V : Array Value) {k : Nat}
    (hk : k < V.size) : (L.foldl (evalStep g iv pub stream) V)[k]! = V[k]! := by
  induction L generalizing V with
  | nil => rfl
  | cons n L ih =>
    rw [List.foldl_cons, ih _ (by simp [evalStep]; omega)]
    simp only [evalStep]
    rw [getElem!_pos (V.push _) k (by simp; omega), getElem!_pos V k hk, Array.getElem_push_lt]

theorem valuesOf_size (g : Graph) (nodes : Array Node) (iv pub stream : Spec.Bytes) :
    (valuesOf g nodes iv pub stream).size = nodes.size := by
  rw [valuesOf, ← Array.foldl_toList, foldl_evalStep_size]
  simp

/-- **A node's value**, its operands before it: its evaluation on all the values. -/
theorem valuesOf_get (g : Graph) (nodes : Array Node) (iv pub stream : Spec.Bytes) {i : Nat} (hi : i < nodes.size)
    (hreads : ∀ a ∈ nodeReads g nodes[i], a < i) :
    (valuesOf g nodes iv pub stream)[i]! =
      Id.run (nodes[i].evalWith Spec.keccakPerm g iv pub stream (valuesOf g nodes iv pub stream)) := by
  have hsplit : nodes.toList = nodes.toList.take i ++ nodes[i] :: nodes.toList.drop (i + 1) := by
    rw [← Array.getElem_toList (h := hi), ← List.drop_eq_getElem_cons, List.take_append_drop]
  obtain ⟨P, hP⟩ : ∃ P, P = (nodes.toList.take i).foldl (evalStep g iv pub stream) #[] := ⟨_, rfl⟩
  have hPs : P.size = i := by rw [hP, foldl_evalStep_size]; simp; omega
  have hfull : valuesOf g nodes iv pub stream =
      (nodes.toList.drop (i + 1)).foldl (evalStep g iv pub stream) (evalStep g iv pub stream P nodes[i]) := by
    rw [valuesOf, ← Array.foldl_toList]
    rw [congrArg (List.foldl (evalStep g iv pub stream) #[]) hsplit, List.foldl_append, List.foldl_cons, ← hP]
  have hagree : ∀ a < i, P[a]! = (valuesOf g nodes iv pub stream)[a]! := by
    intro a ha
    rw [hfull, foldl_evalStep_keep _ _ _ _ _ _ (by simp [evalStep]; omega)]
    simp only [evalStep]
    rw [getElem!_pos (P.push _) a (by simp; omega), getElem!_pos P a (by omega), Array.getElem_push_lt]
  have hv : (valuesOf g nodes iv pub stream)[i]! = Id.run (nodes[i].evalWith Spec.keccakPerm g iv pub stream P) := by
    rw [hfull, foldl_evalStep_keep _ _ _ _ _ _ (by simp [evalStep]; omega)]
    simp only [evalStep]
    rw [getElem!_pos (P.push _) i (by simp; omega)]
    simp [Array.getElem_push, hPs]
  rw [hv]
  exact congrArg Id.run (evalWith_congr g iv pub stream _ fun a ha ↦ hagree a (hreads a ha))

/-- `Graph.runWith`'s values are `valuesOf` (at Keccak-f[1600]). -/
theorem runWith_values (g : Graph) (iv pub stream : Spec.Bytes) :
    (g.nodes.foldlM (m := Id) (fun values n ↦ do pure (values.push (← n.evalWith Spec.keccakPerm g iv pub stream values)))
      #[]) = valuesOf g g.nodes iv pub stream := by
  rw [valuesOf, Array.foldl_eq_foldlM]
  rfl

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.valuesOf_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.valuesOf_get
