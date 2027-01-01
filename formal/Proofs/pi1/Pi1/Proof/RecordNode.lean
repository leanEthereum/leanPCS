-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Graph/Node.lean` and
-- `Pi1/Graph/Ops.lean` of `formal/Proofs/pi1` at `9c933c59a`.
module

public import Pi1.Proof.RecordBasic
public import Common.FieldLaws
public import Mathlib.Algebra.CharP.Two

/-!
# The recorder's nodes have their operations' values

`Sym.node n` appends `n` (or finds it, hash-consed) and the node's value in the graph is `n` evaluated on the values
before it (`node_spec`, `nodeVal`). From it, each arithmetic operation of the recorder (`Sym.const`, `Sym.add`,
`Sym.mul`) makes a node whose value is the operation's on `E`, constants folded, zeros and ones dropped, `x + x = 0`
(`ScalarSpec`), and simulates the verifier's (`sim_scalar`). An identity required is a zero of both
(`sim_requireZero`).
-/

@[expose] public section

namespace Pi1.Proof.Record

open Spec Spec.Pi1 LeanVM.Parameters Spec.Record
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization

variable {env : Env}

/-! ## A node's value -/

/-- **A node's value** on the values of a recorder's nodes. -/
def nodeVal (env : Env) (r : Recorder) (n : Node) : Value :=
  Id.run (n.evalWith env.π (graphOf r) env.seedPrefix env.publicInput env.stream (vals env r))

/-- A node's value reads only its arguments' values. -/
theorem evalWith_values (env : Env) (g : Graph) {values values' : Array Value} (n : Node)
    (h : ∀ a ∈ nodeArgs g.kernels n, values[a]! = values'[a]!) :
    n.evalWith env.π g env.seedPrefix env.publicInput env.stream values =
      n.evalWith env.π g env.seedPrefix env.publicInput env.stream values' := by
  cases n with
  | add a b =>
    simp only [Node.evalWith, h a (by simp [nodeArgs]), h b (by simp [nodeArgs])]
  | mul a b =>
    simp only [Node.evalWith, h a (by simp [nodeArgs]), h b (by simp [nodeArgs])]
  | hash s f t => simp only [Node.evalWith, h s (by simp [nodeArgs])]
  | low s => simp only [Node.evalWith, h s (by simp [nodeArgs])]
  | wide s k => simp only [Node.evalWith, h s (by simp [nodeArgs])]
  | bits s sh wd => simp only [Node.evalWith, h s (by simp [nodeArgs])]
  | ringWeight k m =>
    have hm : (g.kernels[k]!).map (fun i ↦ values[i]!.toE) = (g.kernels[k]!).map (fun i ↦ values'[i]!.toE) :=
      List.map_congr_left fun a ha ↦ by rw [h a (by simpa [nodeArgs] using ha)]
    simp only [Node.evalWith, hm]
  | const => simp only [Node.evalWith]
  | statement => simp only [Node.evalWith]
  | input => simp only [Node.evalWith]
  | seed => simp only [Node.evalWith]

/-- **Node `i`'s value is its node's**, on the values before it. -/
theorem vals_getElem?_of_node {r : Recorder} (hg : Good r) {i : Nat} {n : Node} (hn : r.nodes[i]? = some n) :
    (vals env r)[i]? = some (nodeVal env r n) := by
  have hi : i < r.nodes.size := (Array.getElem?_eq_some_iff.mp hn).1
  have hil : i < r.nodes.toList.length := by simpa using hi
  have hni : r.nodes.toList[i] = n := by
    have := hn; rw [← Array.getElem?_toList, List.getElem?_eq_getElem hil] at this; exact Option.some.inj this
  have hl : r.nodes.toList = (r.nodes.toList.take i ++ [n]) ++ r.nodes.toList.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i r.nodes.toList, List.drop_eq_getElem_cons hil, hni]
    simp
  have hargs : ∀ a ∈ nodeArgs (graphOf r).kernels n,
      (evalList env (graphOf r) (r.nodes.toList.take i))[a]! = (vals env r)[a]! := by
    intro a ha
    have hai : a < i := hg.args i n hn a ha
    unfold vals
    conv_rhs => rw [← List.take_append_drop i r.nodes.toList]
    simp only [getElem!_def]
    rw [getElem?_evalList_append env _ _ _ a (by simp; omega)]
  unfold vals
  rw [hl, getElem?_evalList_append env _ _ _ i (by simp; omega), evalList_concat]
  unfold evalStep
  rw [Array.getElem?_push]
  split_ifs with hne
  · unfold nodeVal
    rw [evalWith_values env (graphOf r) n hargs]
  · exact absurd (by rw [size_evalList]; simp; omega) hne

/-- The value at node `i` is that node's `nodeVal`. -/
theorem valueAt_of_node {r : Recorder} (hg : Good r) {i : Nat} {n : Node} (hn : r.nodes[i]? = some n) :
    valueAt env r i = nodeVal env r n := by
  unfold valueAt
  rw [getElem!_def, vals_getElem?_of_node hg hn]

/-- A node's value on a recorder extending one that holds its arguments. -/
theorem nodeVal_of_le {r r' : Recorder} (hg : Good r) (hle : Le r r') {n : Node}
    (hn : ∀ a ∈ nodeArgs r.kernels n, a < r.nodes.size) (hk : ∀ k m, n = .ringWeight k m → k < r.kernels.size) :
    nodeVal env r' n = nodeVal env r n := by
  unfold nodeVal
  have hker : ∀ k m, n = .ringWeight k m → (graphOf r').kernels[k]! = (graphOf r).kernels[k]! := by
    intro k m h
    exact (getElem!_eq_of_prefix hle.kernels (by simpa using hk k m h)).symm
  rw [evalWith_graph env _ n hker]
  apply congrArg Id.run
  apply evalWith_values env (graphOf r) n
  intro a ha
  simp only [getElem!_def]
  rw [vals_getElem? hg hle (hn a ha)]

/-! ## `Sym.node` -/

/-- **`r'` keeps `r`'s zeros, state, cursor and bytes absorbed.** -/
structure Fixed (r r' : Recorder) : Prop where
  zero : r'.zero = r.zero
  state : r'.state = r.state
  cursor : r'.cursor = r.cursor
  absorbed : r'.absorbed = r.absorbed

theorem Fixed.refl (r : Recorder) : Fixed r r := ⟨rfl, rfl, rfl, rfl⟩

theorem Fixed.trans {r r' r'' : Recorder} (h : Fixed r r') (h' : Fixed r' r'') : Fixed r r'' :=
  ⟨h'.zero.trans h.zero, h'.state.trans h.state, h'.cursor.trans h.cursor, h'.absorbed.trans h.absorbed⟩

/-- A node the recorder may append: its arguments and kernel exist. -/
def NodeOk (r : Recorder) (n : Node) : Prop :=
  (∀ a ∈ nodeArgs r.kernels n, a < r.nodes.size) ∧ (∀ k m, n = .ringWeight k m → k < r.kernels.size)

/-- `Sym.node` returns the node's index if present, else appends it. -/
theorem runR_node (n : Node) (r : Recorder) : runR (Sym.node n) r = match r.index.get? n with
    | some i => (.ok i, r)
    | none => (.ok r.nodes.size, {r with nodes := r.nodes.push n, index := r.index.insert n r.nodes.size}) := by
  show Id.run ((match r.index.get? n with
    | some i => (pure i : RecordM Nat)
    | none => do
      set ({r with nodes := r.nodes.push n, index := r.index.insert n r.nodes.size} : Recorder)
      pure r.nodes.size).run.run r) = _
  cases r.index.get? n <;> rfl

/-- **`Sym.node n`**: a node holding `n`, its value `n`'s on the values so far; nothing else changes but the
nodes. -/
theorem node_spec {r : Recorder} {n : Node} (hg : Good r) (hn : NodeOk r n) :
    ∃ i r', runR (Sym.node n) r = (.ok i, r') ∧ r'.nodes[i]? = some n ∧ Good r' ∧ Le r r' ∧ Fixed r r' ∧
      r'.kernels = r.kernels ∧ valueAt env r' i = nodeVal env r n := by
  rw [runR_node]
  rcases hi : r.index.get? n with _ | i
  · have hsz := size_pos hg
    let r' : Recorder := {r with nodes := r.nodes.push n, index := r.index.insert n r.nodes.size}
    have hle : Le r r' := ⟨by simp [r'], List.prefix_refl _⟩
    have hpush : ∀ j, j < r.nodes.size → r'.nodes[j]? = r.nodes[j]? := fun j hj ↦ by
      simp only [r', Array.getElem?_push]
      split
      · omega
      · rfl
    have hlast : r'.nodes[r.nodes.size]? = some n := by simp [r']
    have hg' : Good r' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro n' j hj
        simp only [r', Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
        split_ifs at hj with heq
        · cases hj
          rw [beq_iff_eq] at heq
          subst heq
          exact hlast
        · have := hg.index n' j (by rw [Std.HashMap.get?_eq_getElem?]; exact hj)
          rw [hpush j (Array.getElem?_eq_some_iff.mp this).1, this]
      · intro j n' hj a ha
        by_cases hjs : j < r.nodes.size
        · rw [hpush j hjs] at hj
          exact hg.args j n' hj a ha
        · have hj' : j = r.nodes.size := by
            have := (Array.getElem?_eq_some_iff.mp hj).1
            simp [r'] at this; omega
          subst hj'
          rw [hlast] at hj
          cases hj
          exact hn.1 a ha
      · intro j k m hj
        by_cases hjs : j < r.nodes.size
        · rw [hpush j hjs] at hj
          exact hg.kernels j k m hj
        · have hj' : j = r.nodes.size := by
            have := (Array.getElem?_eq_some_iff.mp hj).1
            simp [r'] at this; omega
          subst hj'
          rw [hlast] at hj
          cases hj
          exact hn.2 k m rfl
      · have := hg.state; simp [r']; omega
      · intro j hj; have := hg.zero j hj; simp [r']; omega
      · rw [hpush 0 hsz]; exact hg.seed
    refine ⟨r.nodes.size, r', rfl, hlast, hg', hle, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    rw [valueAt_of_node hg' hlast]
    exact nodeVal_of_le hg hle hn.1 hn.2
  · have hn' := hg.index n i hi
    exact ⟨i, r, rfl, hn', hg, Le.refl r, Fixed.refl r, rfl, valueAt_of_node hg hn'⟩

/-! ## The channel after nodes only -/

/-- A good extension that keeps the fixed fields has the same channel. -/
theorem chanOf_fixed {r r' : Recorder} (hg : Good r) (hle : Le r r') (hfix : Fixed r r') :
    chanOf env r' = chanOf env r := by
  have hz : r.zero.map (valE env r') = r.zero.map (valE env r) := by
    apply Array.toList_inj.mp
    simp only [Array.toList_map]
    exact List.map_congr_left fun i hi ↦ valE_of_le hg hle (hg.zero i hi)
  unfold chanOf
  rw [hfix.cursor, hfix.absorbed, hfix.state, hfix.zero, valueAt_of_le hg hle hg.state, hz]

/-! ## Scalar operations -/

/-- **A run making the scalar `y`** from `r`: a node whose value is `y`, only nodes and kernels added. -/
def Makes (env : Env) (r : Recorder) (y : E) (p : Except Error Nat × Recorder) : Prop :=
  ∃ i r', p = (.ok i, r') ∧ Good r' ∧ Le r r' ∧ Fixed r r' ∧ i < r'.nodes.size ∧ valE env r' i = y

/-- **A recorder operation making the scalar `y`** from `r`. -/
def ScalarSpec (env : Env) (x : RecordM Nat) (r : Recorder) (y : E) : Prop := Makes env r y (runR x r)

/-- **The recorder's scalar operation simulates the verifier's**, when it makes the verifier's value. -/
theorem sim_scalar {w : Val} {x : RecordM Nat} {y : E}
    (h : ∀ r, Good r → w.Le (valOf env r) → ScalarSpec env x r y) :
    SimAt env w x (pure y : ChannelM Id E) := by
  intro r hg hr
  obtain ⟨i, r', hx, hg', hle, hfix, hi, hv⟩ := h r hg hr
  rw [hx]
  dsimp only
  refine ⟨i, y, rfl, hg', hle, Nat.le_of_eq hfix.cursor.symm,
    ⟨by rw [valOf_size hg']; exact hi, by rw [valOf_v hg']; exact hv⟩, trivial, Or.inr ?_⟩
  rw [runE_pure, chanOf_fixed hg hle hfix]

/-- A scalar related at a recorder's valuation: its node exists and has its value. -/
theorem rel_scalar {w : Val} {r : Recorder} (hg : Good r) (hr : w.Le (valOf env r)) {a : Nat} {y : E}
    (h : Rel.R w a y) : a < r.nodes.size ∧ valE env r a = y := by
  obtain ⟨h1, h2⟩ := h
  have hs : a < (valOf env r).size := Nat.lt_of_lt_of_le h1 hr.1
  refine ⟨by rw [valOf_size hg] at hs; exact hs, ?_⟩
  rw [← valOf_v hg, ← (hr.2 _ h1).1, h2]

/-- Adding a well-formed node whose value is `y` makes a node of value `y`. -/
theorem makes_node {r : Recorder} (hg : Good r) {n : Node} (hn : NodeOk r n) {y : E}
    (hv : (nodeVal env r n).toE = y) : Makes env r y (runR (Sym.node n) r) := by
  obtain ⟨i, r', hrun, hni, hg', hle, hfix, -, hval⟩ := node_spec (env := env) hg hn
  refine ⟨i, r', hrun, hg', hle, hfix, (Array.getElem?_eq_some_iff.mp hni).1, ?_⟩
  unfold valE; rw [hval, hv]

theorem makes_pure {r : Recorder} (hg : Good r) {i : Nat} (hi : i < r.nodes.size) {y : E} (hv : valE env r i = y) :
    Makes env r y (runR (pure i) r) :=
  ⟨i, r, rfl, hg, Le.refl r, Fixed.refl r, hi, hv⟩

theorem eNew_lanes (x : E) : eNew x.c0.lane x.c1.lane x.c2.lane = x := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  rfl

/-- `Sym.const x` makes a node of value `y` when `x = y`. -/
theorem makes_const {r : Recorder} (hg : Good r) {x y : E} (hv : x = y) : Makes env r y (runR (Sym.const x) r) :=
  makes_node hg ⟨by simp [nodeArgs], by simp⟩ (by simp only [nodeVal, Node.evalWith, eNew_lanes, hv]; rfl)

/-- `Sym.const x` meets `ScalarSpec` with value `x`. -/
theorem const_spec {r : Recorder} (hg : Good r) (x : E) : ScalarSpec env (Sym.const x) r x :=
  makes_const hg rfl

/-- What `Sym.value` reads: a constant node's element. -/
def constOf (r : Recorder) (i : Nat) : Option E :=
  match r.nodes[i]? with
  | some (.const c0 c1 c2) => some (eNew c0 c1 c2)
  | _ => none

/-- `Sym.value i` returns node `i`'s known constant and changes nothing. -/
theorem runR_value (i : Nat) (r : Recorder) : runR (Sym.value i) r = (.ok (constOf r i), r) := by
  show Id.run ((match r.nodes[i]? with
    | some (.const c0 c1 c2) => (pure (some (eNew c0 c1 c2)) : RecordM (Option E))
    | _ => pure none).run.run r) = _
  unfold constOf
  rcases r.nodes[i]? with _ | n
  · rfl
  · cases n <;> rfl

/-- A node known to be the constant `x` has value `x`. -/
theorem valE_of_constOf {r : Recorder} (hg : Good r) {i : Nat} {x : E} (h : constOf r i = some x) :
    valE env r i = x := by
  unfold constOf at h
  split at h
  next c0 c1 c2 hn =>
    cases h
    unfold valE
    rw [valueAt_of_node hg hn]
    simp only [nodeVal, Node.evalWith]
    rfl
  next => cases h

theorem nodeVal_add (r : Recorder) (a b : Nat) :
    (nodeVal env r (.add a b)).toE = valE env r a + valE env r b := by
  simp only [nodeVal, Node.evalWith]; rfl

theorem nodeVal_mul (r : Recorder) (a b : Nat) :
    (nodeVal env r (.mul a b)).toE = valE env r a * valE env r b := by
  simp only [nodeVal, Node.evalWith]; rfl

theorem nodeOk_binary {r : Recorder} {a b : Nat} (ha : a < r.nodes.size) (hb : b < r.nodes.size)
    (n : Node) (hn : n = .add (min a b) (max a b) ∨ n = .mul (min a b) (max a b)) : NodeOk r n := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hn with rfl | rfl <;> simp only [nodeArgs, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl <;> omega
  · intro k m h; rcases hn with rfl | rfl <;> cases h

theorem add_min_max (x : Nat → E) (a b : Nat) : x (min a b) + x (max a b) = x a + x b := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · rw [Nat.min_eq_right h, Nat.max_eq_left h, add_comm]

theorem mul_min_max (x : Nat → E) (a b : Nat) : x (min a b) * x (max a b) = x a * x b := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · rw [Nat.min_eq_right h, Nat.max_eq_left h, mul_comm]

/-- **`Sym + Sym`** makes the sum. -/
theorem add_spec {r : Recorder} (hg : Good r) {a b : Nat} (ha : a < r.nodes.size) (hb : b < r.nodes.size) :
    ScalarSpec env (Sym.add a b) r (valE env r a + valE env r b) := by
  have hnode : Makes env r (valE env r a + valE env r b) (runR (Sym.node (.add (min a b) (max a b))) r) :=
    makes_node hg (nodeOk_binary ha hb _ (Or.inl rfl)) (by rw [nodeVal_add, add_min_max (valE env r)])
  have hsame : a = b → Makes env r (valE env r a + valE env r b) (runR (Sym.const 0) r) := by
    rintro rfl; exact makes_const hg (CharTwo.add_self_eq_zero _).symm
  unfold ScalarSpec Sym.add
  rw [runR_bind, runR_value]
  dsimp only
  rw [runR_bind, runR_value]
  dsimp only
  rcases hca : constOf r a with _ | x <;> rcases hcb : constOf r b with _ | y <;> dsimp only
  · split_ifs with hab
    · exact hsame (beq_iff_eq.mp hab)
    · exact hnode
  · have hy := valE_of_constOf (env := env) hg hcb
    split_ifs with h0 hab
    · rw [beq_iff_eq] at h0
      exact makes_pure hg ha (by rw [hy, h0, add_zero])
    · exact hsame (beq_iff_eq.mp hab)
    · exact hnode
  · have hx := valE_of_constOf (env := env) hg hca
    split_ifs with h0 hab
    · rw [beq_iff_eq] at h0
      exact makes_pure hg hb (by rw [hx, h0, zero_add])
    · exact hsame (beq_iff_eq.mp hab)
    · exact hnode
  · exact makes_const hg (by rw [valE_of_constOf hg hca, valE_of_constOf hg hcb])

/-- **`Sym * Sym`** makes the product. -/
theorem mul_spec {r : Recorder} (hg : Good r) {a b : Nat} (ha : a < r.nodes.size) (hb : b < r.nodes.size) :
    ScalarSpec env (Sym.mul a b) r (valE env r a * valE env r b) := by
  have hnode : Makes env r (valE env r a * valE env r b) (runR (Sym.node (.mul (min a b) (max a b))) r) :=
    makes_node hg (nodeOk_binary ha hb _ (Or.inr rfl)) (by rw [nodeVal_mul, mul_min_max (valE env r)])
  unfold ScalarSpec Sym.mul
  rw [runR_bind, runR_value]
  dsimp only
  rw [runR_bind, runR_value]
  dsimp only
  rcases hca : constOf r a with _ | x <;> rcases hcb : constOf r b with _ | y <;> dsimp only
  · exact hnode
  · have hy := valE_of_constOf (env := env) hg hcb
    split_ifs with h0 h1
    · rw [beq_iff_eq] at h0
      exact makes_const hg (by rw [hy, h0, mul_zero])
    · rw [beq_iff_eq] at h1
      exact makes_pure hg ha (by rw [hy, h1, mul_one])
    · exact hnode
  · have hx := valE_of_constOf (env := env) hg hca
    split_ifs with h0 h1
    · rw [beq_iff_eq] at h0
      exact makes_const hg (by rw [hx, h0, zero_mul])
    · rw [beq_iff_eq] at h1
      exact makes_pure hg hb (by rw [hx, h1, one_mul])
    · exact hnode
  · exact makes_const hg (by rw [valE_of_constOf hg hca, valE_of_constOf hg hcb])

/-! ## The recorder's arithmetic simulates the verifier's -/

variable {w : Val}

/-- `const` on the recorder simulates `const` on `E`. -/
theorem sim_const (x : E) :
    SimAt env w (Channel.const (S := Nat) (M := RecordM) x) (Channel.const (S := E) (M := ChannelM Id) x) :=
  sim_scalar fun _ hg _ ↦ const_spec hg x

/-- `add` on the recorder simulates `add` on `E`. -/
theorem sim_add {a b : Nat} {a' b' : E} (ha : Rel.R w a a') (hb : Rel.R w b b') :
    SimAt env w (Channel.add (S := Nat) (M := RecordM) a b) (Channel.add (S := E) (M := ChannelM Id) a' b') :=
  sim_scalar fun _ hg hr ↦ by
    obtain ⟨ha1, ha2⟩ := rel_scalar hg hr ha
    obtain ⟨hb1, hb2⟩ := rel_scalar hg hr hb
    have := add_spec (env := env) hg ha1 hb1
    rwa [ha2, hb2] at this

/-- `mul` on the recorder simulates `mul` on `E`. -/
theorem sim_mul {a b : Nat} {a' b' : E} (ha : Rel.R w a a') (hb : Rel.R w b b') :
    SimAt env w (Channel.mul (S := Nat) (M := RecordM) a b) (Channel.mul (S := E) (M := ChannelM Id) a' b') :=
  sim_scalar fun _ hg hr ↦ by
    obtain ⟨ha1, ha2⟩ := rel_scalar hg hr ha
    obtain ⟨hb1, hb2⟩ := rel_scalar hg hr hb
    have := mul_spec (env := env) hg ha1 hb1
    rwa [ha2, hb2] at this

/-! ## Identities -/

/-- Recorders with the same nodes and kernels have the same values. -/
theorem vals_of_nodes {r r' : Recorder} (hn : r'.nodes = r.nodes) (hk : r'.kernels = r.kernels) :
    vals env r' = vals env r := by
  unfold vals
  rw [hn, evalList_graph env (g' := graphOf r) r.nodes.toList (fun _ _ k _ _ ↦ by simp [graphOf, hk])]

/-- Recorders with the same nodes and kernels have the same element at each node. -/
theorem valE_of_nodes {r r' : Recorder} (hn : r'.nodes = r.nodes) (hk : r'.kernels = r.kernels) (i : Nat) :
    valE env r' i = valE env r i := by
  unfold valE valueAt; rw [vals_of_nodes hn hk]

/-- `requireZero` on the recorder simulates `requireZero` on `E`. -/
theorem sim_requireZero {a : Nat} {a' : E} (ha : Rel.R w a a') :
    SimAt env w (Channel.requireZero (S := Nat) (M := RecordM) a)
      (Channel.requireZero (S := E) (M := ChannelM Id) a') := by
  intro r hg hr
  obtain ⟨ha1, ha2⟩ := rel_scalar hg hr ha
  let r' : Recorder := { r with zero := r.zero.push a }
  have hrun : runR (Channel.requireZero (S := Nat) (M := RecordM) a) r = (.ok (), r') := rfl
  have hg' : Good r' := by
    refine ⟨hg.index, hg.args, hg.kernels, hg.state, ?_, hg.seed⟩
    intro i hi
    simp only [r', Array.toList_push, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact hg.zero i hi
    · exact ha1
  have hval : ∀ i, valE env r' i = valE env r i := valE_of_nodes rfl rfl
  rw [hrun]
  refine ⟨(), (), rfl, hg', ⟨List.prefix_refl _, List.prefix_refl _⟩, Nat.le_refl _, rfl, trivial, Or.inr ?_⟩
  show (Except.ok (), { chanOf env r with zeros := (chanOf env r).zeros.push a' }) = _
  have hv' : valE env r' = valE env r := funext hval
  dsimp only
  unfold chanOf
  rw [hv', show valueAt env r' = valueAt env r from by
    funext i; unfold valueAt; rw [vals_of_nodes (env := env) (r := r) (r' := r') rfl rfl]]
  simp only [r', Array.map_push, ha2]

end Pi1.Proof.Record

end
