module

public import Membership.Contract.Words
public import Spec.Membership.Contract

/-!
# Running the deployed graph, node by node

`Spec.Evm.evalWith` at Keccak-f[1600] computes each node's value from the calldata and the values before it, in
creation order (`go`). Since a node of the deployed graph reads only nodes before it (`operands_lt`), its value is
its operation on the final values of its operands (`vals_getD`), and so: an `add` node's word is the `XOR` of its
operands' (`W_add`), a `mul` node's their `FIELD_MUL` (`W_mul`), a `frob` node the Frobenius code of its operand's
(`W_frob`), a `const` node its constant's (`W_const`), a `low` node its operand's low 192 bits (`W_low`), a calldata
node the number its bytes make (`W_calldata`), and a transcript node a Keccak state (`vals_seed`, `vals_absorb`).
-/

@[expose] public section

namespace Membership.Contract

open Spec Spec.Evm Spec.Membership LeanVM.Parameters LeanVM.Semantics

/-! ## Any graph -/

section Generic

variable (g : Graph) (data : Bytes)

/-- One node's value at Keccak-f[1600]. -/
def step (vals : Array Value) (n : Node) : Value := Id.run (stepWith keccakPerm g data vals n)

/-- The values of the nodes `l`, after `vals`. -/
def go (vals : Array Value) (l : List Node) : Array Value := l.foldl (fun v n ↦ v.push (step g data v n)) vals

theorem evalWith_eq : Id.run (evalWith keccakPerm g data) = go g data #[] g.nodes.toList := by
  rw [go, Array.foldl_toList]
  rfl

variable {g data}

theorem size_go (vals : Array Value) (l : List Node) : (go g data vals l).size = vals.size + l.length := by
  induction l generalizing vals with
  | nil => simp [go]
  | cons n l ih =>
    simp only [go, List.foldl_cons] at ih ⊢
    rw [ih, Array.size_push, List.length_cons]
    omega

theorem go_append (vals : Array Value) (l₁ l₂ : List Node) :
    go g data vals (l₁ ++ l₂) = go g data (go g data vals l₁) l₂ := by
  simp [go, List.foldl_append]

theorem getD_go (vals : Array Value) (l : List Node) {a : Nat} (ha : a < vals.size) (d : Value) :
    (go g data vals l).getD a d = vals.getD a d := by
  induction l generalizing vals with
  | nil => rfl
  | cons n l ih =>
    simp only [go, List.foldl_cons] at ih ⊢
    rw [ih _ (by rw [Array.size_push]; omega)]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, show a ≠ vals.size by omega]

/-- **Node `k`'s value** is its step on the values of the nodes before it. -/
theorem getD_go_self (l : List Node) {k : Nat} (hk : k < l.length) (d : Value) :
    (go g data #[] l).getD k d = step g data (go g data #[] (l.take k)) l[k] := by
  have hl : l = l.take k ++ (l[k] :: l.drop (k + 1)) := by simp
  have hs : (go g data #[] (l.take k)).size = k := by
    rw [size_go, List.length_take]; simp; omega
  conv_lhs => rw [hl, go_append, show l[k] :: l.drop (k + 1) = [l[k]] ++ l.drop (k + 1) from rfl, go_append]
  rw [getD_go _ _ (by rw [size_go]; simp [hs]),
    show go g data (go g data #[] (l.take k)) [l[k]] =
      (go g data #[] (l.take k)).push (step g data (go g data #[] (l.take k)) l[k]) from rfl]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  simp [hs]

/-- The values of a prefix are the values. -/
theorem getD_go_take (l : List Node) {a k : Nat} (ha : a < k) (hk : k ≤ l.length) (d : Value) :
    (go g data #[] (l.take k)).getD a d = (go g data #[] l).getD a d := by
  conv_rhs => rw [← List.take_append_drop k l, go_append]
  rw [getD_go (go g data #[] (l.take k)) (l.drop k) (by rw [size_go, List.length_take]; simp; omega)]

/-- A node's step reads only its operands. -/
theorem step_congr {v₁ v₂ : Array Value} (n : Node)
    (h : ∀ a ∈ n.operands g.kernels, v₁.getD a (.word 0) = v₂.getD a (.word 0)) :
    step g data v₁ n = step g data v₂ n := by
  have hw : ∀ a ∈ n.operands g.kernels, wordAt v₁ a = wordAt v₂ a := fun a ha ↦ by
    simp only [wordAt, h a ha]
  cases n with
  | add a b | mul a b =>
    simp only [Node.operands, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hw
    simp only [step, stepWith, hw.1, hw.2]
  | frob a | low a | narrow a | bits a _ _ | hash a _ _ =>
    simp only [Node.operands, List.mem_singleton, forall_eq] at hw
    simp only [step, stepWith, hw]
  | wide a k =>
    simp only [Node.operands, List.mem_singleton, forall_eq] at h
    simp only [step, stepWith, h]
  | absorb s scalars =>
    have e : ((s :: scalars).flatMap fun i ↦ wordBytes (wordAt v₁ i)) =
        (s :: scalars).flatMap fun i ↦ wordBytes (wordAt v₂ i) :=
      List.flatMap_congr fun i hi ↦ by rw [hw i hi]
    simp only [step, stepWith, e]
  | ringWeight k n =>
    have e : ((g.kernels.getD k []).map fun i ↦ toE (wordAt v₁ i)) =
        (g.kernels.getD k []).map fun i ↦ toE (wordAt v₂ i) :=
      List.map_congr_left fun i hi ↦ by rw [hw i hi]
    simp only [step, stepWith, e]
  | const _ | calldata _ _ | seed => rfl

end Generic

/-! ## The deployed graph -/

/-- The deployed graph's nodes. -/
def nodesL : List Node := Data.graphNodes0 ++ Data.graphNodes1 ++ Data.graphNodes2

theorem graph_nodes : Data.graph.nodes.toList = nodesL := rfl

theorem length_nodesL : nodesL.length = 525 := by decide +kernel

/-- **Every node reads only nodes before it.** -/
theorem operands_lt : ∀ k (hk : k < nodesL.length), ∀ a ∈ nodesL[k].operands #[], a < k := by
  decide +kernel

/-- The values of the deployed graph's nodes on `data`. -/
def vals (data : Bytes) : Array Value := Id.run (evalWith keccakPerm Data.graph data)

/-- **The word of node `k`** on `data`. -/
def W (data : Bytes) (k : Nat) : Nat := wordAt (vals data) k

variable {data : Bytes}

/-- **Node `k`'s value** is its operation on its operands' values. -/
theorem vals_getD {k : Nat} {n : Node} (h : nodesL[k]? = some n) :
    (vals data).getD k (.word 0) = step Data.graph data (vals data) n := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [vals, evalWith_eq, graph_nodes, getD_go_self _ hk]
  apply step_congr
  intro a ha
  exact getD_go_take _ (operands_lt k hk a ha) hk.le _

theorem W_vals (k : Nat) : W data k = ((vals data).getD k (.word 0)).toWord := rfl

theorem W_eq {k : Nat} {n : Node} (h : nodesL[k]? = some n) :
    W data k = (step Data.graph data (vals data) n).toWord := by
  rw [W, wordAt, vals_getD h]

theorem W_const {k : Nat} {x : E} (h : nodesL[k]? = some (.const x)) : W data k = ofE x := W_eq h

theorem W_calldata {k o len : Nat} (h : nodesL[k]? = some (.calldata o len)) :
    W data k = beNat (bytesAt data o len) % wordModulus := W_eq h

theorem W_add {k a b : Nat} (h : nodesL[k]? = some (.add a b)) : W data k = W data a ^^^ W data b := W_eq h

theorem W_mul {k a b : Nat} (h : nodesL[k]? = some (.mul a b)) :
    W data k = fieldMul (W data a) (W data b) := W_eq h

theorem W_frob {k a : Nat} (h : nodesL[k]? = some (.frob a)) : W data k = frobWord (W data a) := W_eq h

theorem W_low {k a : Nat} (h : nodesL[k]? = some (.low a)) : W data k = W data a &&& (2 ^ 192 - 1) := W_eq h

theorem vals_seed {k : Nat} (h : nodesL[k]? = some .seed) :
    (vals data).getD k (.word 0) =
      .sponge (Id.run (keccakStateWith keccakPerm (Data.graph.seedPrefix ++ bytesAt data 0 Data.graph.seedLen))) :=
  vals_getD h

theorem vals_absorb {k s : Nat} {xs : List Nat} (h : nodesL[k]? = some (.absorb s xs)) :
    (vals data).getD k (.word 0) =
      .sponge (Id.run (keccakStateWith keccakPerm ((s :: xs).flatMap fun i ↦ wordBytes (W data i)))) :=
  vals_getD h

attribute [irreducible] W


/-- info: 'Membership.Contract.vals_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.vals_getD

end Membership.Contract

end
