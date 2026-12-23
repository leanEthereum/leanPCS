module

public import Pi1.Graph.Sim
public import Common.FieldLaws
public import Mathlib.Algebra.CharP.Two

/-!
# The recorder's nodes have their operations' values

`Record.node n` appends `n` (or finds it, hash-consed) and the node's value in the graph is `n` evaluated on the
values before it (`node_spec`, `nodeVal`). From it, each arithmetic operation of the recorder (`Record.const`,
`Record.add`, `Record.mul`, the bits) makes a node whose value is the operation's on `E`, constants folded, zeros
and ones dropped, `x + x = 0` (`ScalarSpec`), and the paired run's operation simulates the verifier's
(`sim_scalar`).
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

variable {env : Env}

/-! ## Recorder runs -/

/-- A recorder computation run from a recorder. -/
def runR {α : Type} (x : RecordM α) (r : Recorder) : Except Error α × Recorder := Id.run (x.run.run r)

theorem runR_bind {α β : Type} (x : RecordM α) (f : α → RecordM β) (r : Recorder) :
    runR (x >>= f) r = match (runR x r).1 with
      | .ok a => runR (f a) (runR x r).2
      | .error e => (.error e, (runR x r).2) := by
  unfold runR
  rw [ExceptT.run_bind, StateT.run_bind]
  generalize (ExceptT.run x).run r = p
  obtain ⟨e | a, r'⟩ := p <;> rfl

theorem runR_pure {α : Type} (a : α) (r : Recorder) : runR (pure a : RecordM α) r = (.ok a, r) := rfl

theorem runP_lift {α : Type} (x : RecordM α) (r : Recorder) :
    runP (PM.lift (env := env) x) r = ((runR x r).1.mapError PError.err, (runR x r).2) := rfl

theorem runP_get (r : Recorder) : runP (PM.get (env := env)) r = (.ok r, r) := rfl

theorem runP_attach (i : Nat) (r : Recorder) : runP (PM.attach (env := env) i) r = (.ok (i, valE env r i), r) := rfl

/-! ## A node's value -/

/-- **A node's value** on the values of a recorder's nodes. -/
def nodeVal (env : Env) (r : Recorder) (n : Node) : Value :=
  Id.run (n.evalWith env.π (graphOf r) env.iv env.publicInput env.stream (vals env r))

/-- A node's value reads only its arguments' values. -/
theorem evalWith_values (env : Env) (g : Spec.Pi1.Graph) {values values' : Array Value} (n : Node)
    (h : ∀ a ∈ nodeArgs g.kernels n, values[a]! = values'[a]!) :
    n.evalWith env.π g env.iv env.publicInput env.stream values =
      n.evalWith env.π g env.iv env.publicInput env.stream values' := by
  cases n with
  | add a b =>
    simp only [Node.evalWith, h a (by simp [nodeArgs]), h b (by simp [nodeArgs])]
  | mul a b =>
    simp only [Node.evalWith, h a (by simp [nodeArgs]), h b (by simp [nodeArgs])]
  | hash s f t => simp only [Node.evalWith, h s (by simp [nodeArgs])]
  | low s => simp only [Node.evalWith, h s (by simp [nodeArgs])]
  | narrow s => simp only [Node.evalWith, h s (by simp [nodeArgs])]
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
  split
  · unfold nodeVal
    rw [evalWith_values env (graphOf r) n hargs]
  · rename_i hne
    exact absurd (by rw [size_evalList]; simp; omega) hne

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

/-! ## `Record.node` -/

/-- **`r'` keeps `r`'s zeros, state, cursor, bytes absorbed and roots.** -/
structure Fixed (r r' : Recorder) : Prop where
  zero : r'.zero = r.zero
  state : r'.state = r.state
  cursor : r'.cursor = r.cursor
  absorbed : r'.absorbed = r.absorbed
  roots : r'.roots = r.roots

theorem Fixed.refl (r : Recorder) : Fixed r r := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Fixed.trans {r r' r'' : Recorder} (h : Fixed r r') (h' : Fixed r' r'') : Fixed r r'' :=
  ⟨h'.zero.trans h.zero, h'.state.trans h.state, h'.cursor.trans h.cursor, h'.absorbed.trans h.absorbed,
    h'.roots.trans h.roots⟩

/-- A node the recorder may append: its arguments and kernel exist. -/
def NodeOk (r : Recorder) (n : Node) : Prop :=
  (∀ a ∈ nodeArgs r.kernels n, a < r.nodes.size) ∧ (∀ k m, n = .ringWeight k m → k < r.kernels.size)

theorem runR_node (n : Node) (r : Recorder) : runR (Record.node n) r = match r.index.get? n with
    | some i => (.ok i, r)
    | none => (.ok r.nodes.size, {r with nodes := r.nodes.push n, index := r.index.insert n r.nodes.size}) := by
  show Id.run ((match r.index.get? n with
    | some i => (pure i : RecordM Nat)
    | none => do
      set ({r with nodes := r.nodes.push n, index := r.index.insert n r.nodes.size} : Recorder)
      pure r.nodes.size).run.run r) = _
  cases r.index.get? n <;> rfl

/-- **`Record.node n`**: a node holding `n`, its value `n`'s on the values so far; nothing else changes but the
nodes. -/
theorem node_spec {r : Recorder} {n : Node} (hg : Good r) (hn : NodeOk r n) :
    ∃ i r', runR (Record.node n) r = (.ok i, r') ∧ r'.nodes[i]? = some n ∧ Good r' ∧ Le r r' ∧ Fixed r r' ∧
      r'.kernels = r.kernels ∧ valueAt env r' i = nodeVal env r n := by
  rw [runR_node]
  rcases hi : r.index.get? n with _ | i
  · have hsz := size_pos hg
    let r' : Recorder := {r with nodes := r.nodes.push n, index := r.index.insert n r.nodes.size}
    have hle : Le r r' := ⟨by simp [r'], List.prefix_refl _, List.prefix_refl _⟩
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
        split at hj
        · rename_i heq
          cases hj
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
    refine ⟨r.nodes.size, r', rfl, hlast, hg', hle, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    rw [valueAt_of_node hg' hlast]
    exact nodeVal_of_le hg hle hn.1 hn.2
  · have hn' := hg.index n i hi
    exact ⟨i, r, rfl, hn', hg, Le.refl r, Fixed.refl r, rfl, valueAt_of_node hg hn'⟩

/-! ## The channel after nodes only -/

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

/-- **The paired scalar operation simulates the verifier's**, when the recorder's makes the verifier's value. -/
theorem sim_scalar {w : Val} {x : RecordM Nat} {y : E}
    (h : ∀ r, Good r → w.Le (valOf env r) → ScalarSpec env x r y) :
    SimAt env w (PM.scalar x) (pure y : ChannelM Id E) := by
  intro r hg hr hc
  obtain ⟨i, r', hx, hg', hle, hfix, hi, hv⟩ := h r hg hr
  have hrun : runP (PM.scalar (env := env) x) r = (.ok (i, valE env r' i), r') := by
    unfold PM.scalar
    rw [runP_bind, runP_lift, hx]
    rfl
  rw [hrun]
  refine ⟨hg', hle, by simp [hfix.roots], Or.inr ⟨by rw [hfix.cursor]; exact hc, .ok y, ?_, ?_, ?_⟩⟩
  · rw [runE_pure, chanOf_fixed hg hle hfix]
  · exact ⟨hv, valOf_v hg' i, by rw [valOf_size hg']; exact hi⟩
  · intro _ _; trivial

/-- A scalar related at a recorder's valuation: its node exists and has its value. -/
theorem rel_scalar {w : Val} {r : Recorder} (hg : Good r) (hr : w.Le (valOf env r)) {a : Nat × E} {y : E}
    (h : Rel.R w a y) : a.1 < r.nodes.size ∧ valE env r a.1 = y := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : a.1 < (valOf env r).size := Nat.lt_of_lt_of_le h3 hr.1
  refine ⟨by rw [valOf_size hg] at hs; exact hs, ?_⟩
  rw [← valOf_v hg, ← (hr.2.1 _ h3).1, h2, h1]

theorem makes_node {r : Recorder} (hg : Good r) {n : Node} (hn : NodeOk r n) {y : E}
    (hv : (nodeVal env r n).toE = y) : Makes env r y (runR (Record.node n) r) := by
  obtain ⟨i, r', hrun, hni, hg', hle, hfix, -, hval⟩ := node_spec (env := env) hg hn
  refine ⟨i, r', hrun, hg', hle, hfix, (Array.getElem?_eq_some_iff.mp hni).1, ?_⟩
  unfold valE; rw [hval, hv]

theorem makes_pure {r : Recorder} (hg : Good r) {i : Nat} (hi : i < r.nodes.size) {y : E} (hv : valE env r i = y) :
    Makes env r y (runR (pure i) r) :=
  ⟨i, r, rfl, hg, Le.refl r, Fixed.refl r, hi, hv⟩

theorem eNew_lanes (x : E) : eNew x.c0.lane x.c1.lane x.c2.lane = x := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  rfl

theorem makes_const {r : Recorder} (hg : Good r) {x y : E} (hv : x = y) : Makes env r y (runR (Record.const x) r) :=
  makes_node hg ⟨by simp [nodeArgs], by simp⟩ (by simp only [nodeVal, Node.evalWith, eNew_lanes, hv]; rfl)

theorem const_spec {r : Recorder} (hg : Good r) (x : E) : ScalarSpec env (Record.const x) r x :=
  makes_const hg rfl

/-- What `Record.value` reads: a constant node's element. -/
def constOf (r : Recorder) (i : Nat) : Option E :=
  match r.nodes[i]? with
  | some (.const c0 c1 c2) => some (eNew c0 c1 c2)
  | _ => none

theorem runR_value (i : Nat) (r : Recorder) : runR (Record.value i) r = (.ok (constOf r i), r) := by
  show Id.run ((match r.nodes[i]? with
    | some (.const c0 c1 c2) => (pure (some (eNew c0 c1 c2)) : RecordM (Option E))
    | _ => pure none).run.run r) = _
  unfold constOf
  rcases r.nodes[i]? with _ | n
  · rfl
  · cases n <;> rfl

theorem valE_of_constOf {r : Recorder} (hg : Good r) {i : Nat} {x : E} (h : constOf r i = some x) :
    valE env r i = x := by
  unfold constOf at h
  split at h
  · rename_i c0 c1 c2 hn
    cases h
    unfold valE
    rw [valueAt_of_node hg hn]
    simp only [nodeVal, Node.evalWith]
    rfl
  · cases h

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
    ScalarSpec env (Record.add a b) r (valE env r a + valE env r b) := by
  have hnode : Makes env r (valE env r a + valE env r b) (runR (Record.node (.add (min a b) (max a b))) r) :=
    makes_node hg (nodeOk_binary ha hb _ (Or.inl rfl)) (by rw [nodeVal_add, add_min_max (valE env r)])
  have hsame : a = b → Makes env r (valE env r a + valE env r b) (runR (Record.const 0) r) := by
    rintro rfl; exact makes_const hg (CharTwo.add_self_eq_zero _).symm
  unfold ScalarSpec Record.add
  rw [runR_bind, runR_value]
  dsimp only
  rw [runR_bind, runR_value]
  dsimp only
  rcases hca : constOf r a with _ | x <;> rcases hcb : constOf r b with _ | y <;> dsimp only
  · split
    · exact hsame (beq_iff_eq.mp (by assumption))
    · exact hnode
  · have hy := valE_of_constOf (env := env) hg hcb
    split
    · rename_i h0; rw [beq_iff_eq] at h0
      exact makes_pure hg ha (by rw [hy, h0, add_zero])
    · split
      · exact hsame (beq_iff_eq.mp (by assumption))
      · exact hnode
  · have hx := valE_of_constOf (env := env) hg hca
    split
    · rename_i h0; rw [beq_iff_eq] at h0
      exact makes_pure hg hb (by rw [hx, h0, zero_add])
    · split
      · exact hsame (beq_iff_eq.mp (by assumption))
      · exact hnode
  · exact makes_const hg (by rw [valE_of_constOf hg hca, valE_of_constOf hg hcb])

/-- **`Sym * Sym`** makes the product. -/
theorem mul_spec {r : Recorder} (hg : Good r) {a b : Nat} (ha : a < r.nodes.size) (hb : b < r.nodes.size) :
    ScalarSpec env (Record.mul a b) r (valE env r a * valE env r b) := by
  have hnode : Makes env r (valE env r a * valE env r b) (runR (Record.node (.mul (min a b) (max a b))) r) :=
    makes_node hg (nodeOk_binary ha hb _ (Or.inr rfl)) (by rw [nodeVal_mul, mul_min_max (valE env r)])
  unfold ScalarSpec Record.mul
  rw [runR_bind, runR_value]
  dsimp only
  rw [runR_bind, runR_value]
  dsimp only
  rcases hca : constOf r a with _ | x <;> rcases hcb : constOf r b with _ | y <;> dsimp only
  · exact hnode
  · have hy := valE_of_constOf (env := env) hg hcb
    split
    · rename_i h0; rw [beq_iff_eq] at h0
      exact makes_const hg (by rw [hy, h0, mul_zero])
    · split
      · rename_i _ h1; rw [beq_iff_eq] at h1
        exact makes_pure hg ha (by rw [hy, h1, mul_one])
      · exact hnode
  · have hx := valE_of_constOf (env := env) hg hca
    split
    · rename_i h0; rw [beq_iff_eq] at h0
      exact makes_const hg (by rw [hx, h0, zero_mul])
    · split
      · rename_i _ h1; rw [beq_iff_eq] at h1
        exact makes_pure hg hb (by rw [hx, h1, one_mul])
      · exact hnode
  · exact makes_const hg (by rw [valE_of_constOf hg hca, valE_of_constOf hg hcb])

/-! ## The paired arithmetic simulates the verifier's -/

variable {w : Val}

theorem sim_const (x : E) :
    SimAt env w (Channel.const (S := Nat × E) (M := PM env) x) (Channel.const (S := E) (M := ChannelM Id) x) :=
  sim_scalar fun _ hg _ ↦ const_spec hg x

theorem sim_add {a : Nat × E} {b : Nat × E} {a' b' : E} (ha : Rel.R w a a') (hb : Rel.R w b b') :
    SimAt env w (Channel.add (S := Nat × E) (M := PM env) a b) (Channel.add (S := E) (M := ChannelM Id) a' b') :=
  sim_scalar fun _ hg hr ↦ by
    obtain ⟨ha1, ha2⟩ := rel_scalar hg hr ha
    obtain ⟨hb1, hb2⟩ := rel_scalar hg hr hb
    have := add_spec (env := env) hg ha1 hb1
    rwa [ha2, hb2] at this

theorem sim_mul {a : Nat × E} {b : Nat × E} {a' b' : E} (ha : Rel.R w a a') (hb : Rel.R w b b') :
    SimAt env w (Channel.mul (S := Nat × E) (M := PM env) a b) (Channel.mul (S := E) (M := ChannelM Id) a' b') :=
  sim_scalar fun _ hg hr ↦ by
    obtain ⟨ha1, ha2⟩ := rel_scalar hg hr ha
    obtain ⟨hb1, hb2⟩ := rel_scalar hg hr hb
    have := mul_spec (env := env) hg ha1 hb1
    rwa [ha2, hb2] at this

end Pi1.Graph

end
