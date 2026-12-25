module

public import Base.Evm.Words

/-!
# Running a graph, node by node

`Spec.Evm.evalWith` at Keccak-f[1600] computes each node's value from the calldata and the values before it, in
creation order (`go`). When every node of a graph reads only nodes before it (`Replayable.before`), a node's value is
its operation on the final values of its operands (`vals_getD`), and so: an `add` node's word is the `XOR` of its
operands' (`W_add`), a `mul` node's their `FIELD_MUL` (`W_mul`), and so on; a transcript node is a Keccak state
(`vals_seed`, `vals_hash`, `vals_absorb`, `vals_shakeSeed`, `vals_shakeAbsorb`). When moreover every value node
reads value nodes (`Replayable.closed`), a value node's word is below `2^192` (`W_lt`), the word of its element `V`
(`ofE_V`).

The graph's facts are a `Replayable g L`, with `L` its nodes as a list: decided by evaluation (`Replayable.of_check`).
-/

@[expose] public section

namespace Base.Evm

open Spec Spec.Evm Spec.Field Spec.LeanIsa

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
  | frob a | low a | bits a _ _ =>
    simp only [Node.operands, List.mem_singleton, forall_eq] at hw
    simp only [step, stepWith, hw]
  | wide a _ | hash a _ _ =>
    simp only [Node.operands, List.mem_singleton, forall_eq] at h
    simp only [step, stepWith, h]
  | absorb s scalars =>
    have e : ((s :: scalars).flatMap fun i ↦ wordBytes (wordAt v₁ i)) =
        (s :: scalars).flatMap fun i ↦ wordBytes (wordAt v₂ i) :=
      List.flatMap_congr fun i hi ↦ by rw [hw i hi]
    simp only [step, stepWith, e]
  | shakeAbsorb s scalars =>
    have e : (scalars.flatMap fun i ↦ wordBytes (wordAt v₁ i)) = scalars.flatMap fun i ↦ wordBytes (wordAt v₂ i) :=
      List.flatMap_congr fun i hi ↦ by rw [hw i (List.mem_cons_of_mem _ hi)]
    simp only [step, stepWith, e, h s List.mem_cons_self]
  | ringWeight k n =>
    have e : ((g.kernels.getD k []).map fun i ↦ toE (wordAt v₁ i)) =
        (g.kernels.getD k []).map fun i ↦ toE (wordAt v₂ i) :=
      List.map_congr_left fun i hi ↦ by rw [hw i hi]
    simp only [step, stepWith, e]
  | const _ | calldata _ _ | seed | shakeSeed => rfl

end Generic

/-! ## A replayable graph -/

/-- The nodes whose words are elements': below `2^192`. -/
def isWord (L : List Node) (k : Nat) : Bool :=
  match L[k]? with
  | some (.const _) | some (.add _ _) | some (.mul _ _) | some (.frob _) | some (.low _)
  | some (.bits _ _ _) | some (.wide _ _) | some (.ringWeight _ _) => true
  | some (.calldata _ len) => decide (len ≤ 24)
  | _ => false

/-- A value node reads value nodes: sums, Frobenius and bit fields of words. -/
def wordClosed (L : List Node) : Node → Bool
  | .add a b => isWord L a && isWord L b
  | .frob a | .bits a _ _ => isWord L a
  | _ => true

/-- The check `Replayable.of_check` evaluates: every node reads only nodes before it, and value nodes value nodes. -/
def checkNodes (L : List Node) (kernels : Array (List Nat)) : Bool :=
  L.zipIdx.all fun (n, k) ↦ (n.operands kernels).all (· < k) && wordClosed L n

/-- **A graph whose nodes are `L`, each reading nodes before it, value nodes value nodes.** -/
structure Replayable (g : Graph) (L : List Node) : Prop where
  nodes : g.nodes.toList = L
  before : ∀ k (hk : k < L.length), ∀ a ∈ L[k].operands g.kernels, a < k
  closed : ∀ k (hk : k < L.length), wordClosed L L[k] = true

theorem Replayable.of_check {g : Graph} {L : List Node} (hL : g.nodes.toList = L)
    (h : checkNodes L g.kernels = true) : Replayable g L := by
  have key : ∀ k (hk : k < L.length), (L[k].operands g.kernels).all (· < k) = true ∧ wordClosed L L[k] = true :=
    fun k hk ↦ by
      have hm : (L[k], k) ∈ L.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hk])
      have := List.all_eq_true.mp h _ hm
      simpa only [Bool.and_eq_true] using this
  refine ⟨hL, fun k hk a ha ↦ ?_, fun k hk ↦ (key k hk).2⟩
  have := List.all_eq_true.mp (key k hk).1 a ha
  simpa using this

section Replayable

variable {g : Graph} {L : List Node} (hg : Replayable g L) (data : Bytes)

include hg

/-- The values of the graph's nodes on `data`. -/
def vals (g : Graph) (data : Bytes) : Array Value := Id.run (evalWith keccakPerm g data)

/-- **The word of node `k`** on `data`. -/
def W (g : Graph) (data : Bytes) (k : Nat) : Nat := wordAt (vals g data) k

/-- **The element node `k` stands for**: its word's low 192 bits. -/
def V (g : Graph) (data : Bytes) (k : Nat) : E := toE (W g data k)

/-- The state of node `k` a transcript step hashes (`Value.state`). -/
def St (g : Graph) (data : Bytes) (k : Nat) : Bytes := ((vals g data).getD k (.word 0)).state

omit hg in
/-- Node `k`'s word is `wordAt` of the graph's values at `k`. -/
theorem W_def (k : Nat) : W g data k = wordAt (vals g data) k := rfl

/-- **Node `k`'s value** is its operation on its operands' values. -/
theorem vals_getD {k : Nat} {n : Node} (h : L[k]? = some n) :
    (vals g data).getD k (.word 0) = step g data (vals g data) n := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have hk' : k < g.nodes.toList.length := by rw [hg.nodes]; exact hk
  rw [vals, evalWith_eq, getD_go_self _ hk']
  simp only [hg.nodes]
  apply step_congr
  intro a ha
  rw [← hg.nodes]
  exact getD_go_take _ (hg.before k hk a ha) hk'.le _

theorem W_eq {k : Nat} {n : Node} (h : L[k]? = some n) : W g data k = (step g data (vals g data) n).toWord := by
  rw [W, wordAt, vals_getD hg data h]

theorem W_const {k : Nat} {x : E} (h : L[k]? = some (.const x)) : W g data k = ofE x := W_eq hg data h

/-- A `calldata` node's word is the calldata's `len` bytes at `o`, read big-endian. -/
theorem W_calldata {k o len : Nat} (h : L[k]? = some (.calldata o len)) :
    W g data k = beNat (bytesAt data o len) % wordModulus := W_eq hg data h

theorem W_add {k a b : Nat} (h : L[k]? = some (.add a b)) : W g data k = W g data a ^^^ W g data b := W_eq hg data h

theorem W_mul {k a b : Nat} (h : L[k]? = some (.mul a b)) :
    W g data k = fieldMul (W g data a) (W g data b) := W_eq hg data h

theorem W_frob {k a : Nat} (h : L[k]? = some (.frob a)) : W g data k = frobWord (W g data a) := W_eq hg data h

/-- A `low` node's word is the low 192 bits of its operand's word. -/
theorem W_low {k a : Nat} (h : L[k]? = some (.low a)) : W g data k = W g data a &&& (2 ^ 192 - 1) := W_eq hg data h

theorem W_bits {k a s w : Nat} (h : L[k]? = some (.bits a s w)) : W g data k = bitsWord (W g data a) s w :=
  W_eq hg data h

/-- The `seed` node is the Keccak state of the seed prefix and the first `seedLen` calldata bytes. -/
theorem vals_seed {k : Nat} (h : L[k]? = some .seed) :
    (vals g data).getD k (.word 0) =
      .sponge (Id.run (keccakStateWith keccakPerm (g.seedPrefix ++ bytesAt data 0 g.seedLen))) :=
  vals_getD hg data h

/-- A `hash` node is the SHAKE256 state of node `s`'s 40 bytes and the calldata from `fr` to `upto`. -/
theorem vals_hash {k s fr upto : Nat} (h : L[k]? = some (.hash s fr upto)) :
    (vals g data).getD k (.word 0) =
      .shake (Id.run (Spec.LeanPcs.shakeStateWith keccakPerm (St g data s ++ bytesAt data fr (upto - fr)))) :=
  vals_getD hg data h

/-- An `absorb` node is the Keccak state of the words of `s` and of the nodes `xs`. -/
theorem vals_absorb {k s : Nat} {xs : List Nat} (h : L[k]? = some (.absorb s xs)) :
    (vals g data).getD k (.word 0) =
      .sponge (Id.run (keccakStateWith keccakPerm ((s :: xs).flatMap fun i ↦ wordBytes (W g data i)))) :=
  vals_getD hg data h

/-- The `shakeSeed` node is the SHAKE256 state of the seed prefix and the first `seedLen` calldata bytes. -/
theorem vals_shakeSeed {k : Nat} (h : L[k]? = some .shakeSeed) :
    (vals g data).getD k (.word 0) =
      .shake (Id.run (Spec.LeanPcs.shakeStateWith keccakPerm (g.seedPrefix ++ bytesAt data 0 g.seedLen))) :=
  vals_getD hg data h

/-- A `shakeAbsorb` node is the SHAKE256 state of node `s`'s 40 bytes and of the words of the nodes `xs`. -/
theorem vals_shakeAbsorb {k s : Nat} {xs : List Nat} (h : L[k]? = some (.shakeAbsorb s xs)) :
    (vals g data).getD k (.word 0) =
      .shake (Id.run (Spec.LeanPcs.shakeStateWith keccakPerm
        (((vals g data).getD s (.word 0)).state ++ xs.flatMap fun i ↦ wordBytes (W g data i)))) :=
  vals_getD hg data h

omit hg in
/-- `bytesAt d o len` has `len` bytes. -/
theorem length_bytesAt (d : Bytes) (o len : Nat) : (bytesAt d o len).length = len := by
  simp only [bytesAt, List.length_append, List.length_take, List.length_drop, List.length_replicate]
  omega

/-- **A value node's word is below `2^192`.** -/
theorem W_lt (k : Nat) (h : isWord L k = true) : W g data k < 2 ^ 192 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases hn : L[k]? with _ | n
  · simp [isWord, hn] at h
  obtain ⟨hk, hkn⟩ := List.getElem?_eq_some_iff.mp hn
  have hc := hg.closed k hk
  have hop := hg.before k hk
  rw [hkn] at hc hop
  cases n with
  | const x => rw [W_const hg data hn]; exact ofE_lt x
  | calldata o len =>
    simp only [isWord, hn, decide_eq_true_eq] at h
    rw [W_calldata hg data hn]
    have := beNat_lt (bytesAt data o len)
    rw [length_bytesAt] at this
    have h24 : 256 ^ len ≤ 2 ^ 192 := by
      calc 256 ^ len ≤ 256 ^ 24 := Nat.pow_le_pow_right (by norm_num) h
        _ = 2 ^ 192 := by norm_num
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  | add a b =>
    simp only [wordClosed, Bool.and_eq_true] at hc
    simp only [Node.operands, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hop
    rw [W_add hg data hn]
    exact Nat.xor_lt_two_pow (ih a hop.1 hc.1) (ih b hop.2 hc.2)
  | mul a b => rw [W_mul hg data hn]; exact ofE_lt _
  | frob a =>
    simp only [wordClosed] at hc
    simp only [Node.operands, List.mem_singleton, forall_eq] at hop
    rw [W_frob hg data hn, ← ofE_toE (ih a hop hc), frobWord_ofE]
    exact ofE_lt _
  | low a =>
    rw [W_low hg data hn, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)
  | bits a s w =>
    simp only [wordClosed] at hc
    simp only [Node.operands, List.mem_singleton, forall_eq] at hop
    rw [W_bits hg data hn]
    have ha := ih a hop hc
    unfold bitsWord
    split_ifs with hw
    · exact lt_of_le_of_lt Nat.and_le_right (by
        have : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) ha
  | wide a j =>
    rw [W_eq hg data hn]
    show beNat _ < 2 ^ 192
    refine lt_of_lt_of_le (beNat_lt _) ?_
    calc 256 ^ _ ≤ 256 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by simp)
      _ = 2 ^ 192 := by norm_num
  | ringWeight j m => rw [W_eq hg data hn]; exact ofE_lt _
  | _ => simp [isWord, hn] at h

/-- **A value node's word is its element's.** -/
theorem ofE_V {k : Nat} (h : isWord L k = true) : W g data k = ofE (V g data k) := (ofE_toE (W_lt hg data k h)).symm

/-- A `const c` node holds `c`. -/
theorem V_const {k : Nat} {c : E} (h : L[k]? = some (.const c)) : V g data k = c := by
  rw [V, W_const hg data h, toE_ofE]

/-- An `add` node holds the sum of its operands. -/
theorem V_add {k a b : Nat} (h : L[k]? = some (.add a b)) : V g data k = V g data a + V g data b := by
  rw [V, W_add hg data h, toE_xor]
  rfl

/-- A `mul` node holds the product of its operands. -/
theorem V_mul {k a b : Nat} (h : L[k]? = some (.mul a b)) : V g data k = V g data a * V g data b := by
  rw [V, W_mul hg data h, fieldMul, toE_ofE]
  rfl

/-- A `frob` node on a value node holds the Frobenius of its operand. -/
theorem V_frob {k a : Nat} (h : L[k]? = some (.frob a)) (ha : isWord L a = true) :
    V g data k = E.frobenius (V g data a) := by
  rw [V, W_frob hg data h, ofE_V hg data ha, frobWord_ofE, toE_ofE]

/-- A `bits a 64 64` node on a value node holds its operand shifted down one coordinate: `⟨c1, c2, 0⟩`. -/
theorem V_bits64 {k a : Nat} (h : L[k]? = some (.bits a 64 64)) (ha : isWord L a = true) :
    V g data k = ⟨(V g data a).c1, (V g data a).c2, 0⟩ := by
  rw [V, W_bits hg data h, ofE_V hg data ha, toE_ofE_shift64]

/-- The 64 bits at `128` of a value node hold its coordinate `c2`. -/
theorem V_bits128 {k a : Nat} (h : L[k]? = some (.bits a 128 64)) (ha : isWord L a = true) :
    V g data k = ⟨(V g data a).c2, 0, 0⟩ := by
  rw [V, W_bits hg data h, ofE_V hg data ha, toE_ofE_shift128]

end Replayable

end Base.Evm

end
