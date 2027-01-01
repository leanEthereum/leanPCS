-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Graph/Basic.lean` and
-- `Pi1/Graph/Sim.lean` of `formal/Proofs/pi1` at `9c933c59a`.
module

public import Spec.Inner
public import Std.Data.HashMap.Lemmas
public import Mathlib.Data.List.Forall2

/-!
# Graph = verifier: the recorder's runs and its nodes' values

`Spec.Pi1.verify` is written once against `Channel S M`: on `E` it is π1's verifier, on the recorder (`Nat`, node
indices) it records the graph π2's circuit is compiled from. To relate them, the recorder's run is read at the values
its nodes take on a stream.

* `Env`: the permutation, the seed's prefix (the graph's name and the IV), the public input and the stream a run reads.
* `runR`: a recorder computation run from a recorder.
* `vals env r`: the values of a recorder's nodes, as `Graph.runWith` computes them; `valE`, an element's.
* `Good r`: the recorder's index names its nodes, its ring-weight nodes name existing kernels, its state and its
  zeros are nodes, node `0` is the seed.
* `Le r r'`: `r'` extends `r`'s nodes and kernels.
* `chanOf env r`: the verifier's channel the recorder's state stands for.

The recorder runs the verifier's code on nodes (`RecordM`, scalars `Nat`); the verifier runs it on `E`
(`ChannelM Id`). A recorder's value stands for a verifier's value at a valuation of its nodes:

* `Rel α β`: how a value of the recorder stands for a value of the verifier at a valuation (a scalar: a node whose
  value it is; data: equal; lists, arrays, options, pairs: componentwise), stable as the valuation grows.
* **`SimG env w x y Q`**: from every well-formed recorder whose valuation extends `w`, the recorder's `x` returns a
  value related to some `b`, the recorder extended and well-formed, its cursor moved forward, its result satisfying
  `Q`. Unless the recorder's cursor is past the stream's end and the verifier stops (`streamExhausted`, which the
  recorder never checks), the verifier's `y` from the channel the recorder stood for returns that `b` in the channel
  the new recorder stands for. `SimAt` is `SimG` with no `Q`. It composes (`SimG.bind`, `SimG.pure`). The cursor only
  grows, so a run past the stream's end stays past it.
-/

@[expose] public section

namespace Pi1.Proof.Record

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Record
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization

/-- An `if` on a true condition is its first branch. -/
theorem ite_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp only [h, ↓reduceIte]

/-- An `if` on a false condition is its second branch. -/
theorem ite_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) {a b : α} : (if c then a else b) = b := by
  simp only [h, ↓reduceIte]

/-- **What a run reads**: the permutation, the seed's prefix, the public input and the stream. -/
structure Env where
  π : KeccakState → Id KeccakState
  seedPrefix : Bytes
  publicInput : Bytes
  stream : Bytes

/-- A recorder computation run from a recorder. -/
def runR {α : Type} (x : RecordM α) (r : Recorder) : Except Error α × Recorder := Id.run (x.run.run r)

/-- A recorder run of a `bind` runs `x`, then `f` on its result, stopping on an error. -/
theorem runR_bind {α β : Type} (x : RecordM α) (f : α → RecordM β) (r : Recorder) :
    runR (x >>= f) r = match (runR x r).1 with
      | .ok a => runR (f a) (runR x r).2
      | .error e => (.error e, (runR x r).2) := by
  unfold runR
  rw [ExceptT.run_bind, StateT.run_bind]
  generalize (ExceptT.run x).run r = p
  obtain ⟨e | a, r'⟩ := p <;> rfl

/-- When `x` succeeds with `a`, running `x >>= f` is running `f a` from the recorder `x` left. -/
theorem runR_bind_ok {α β : Type} {x : RecordM α} (f : α → RecordM β) {r : Recorder} {a : α}
    (h : (runR x r).1 = .ok a) : runR (x >>= f) r = runR (f a) (runR x r).2 := by
  rw [runR_bind, h]

/-- A recorder run of `pure a` returns `a` and changes nothing. -/
theorem runR_pure {α : Type} (a : α) (r : Recorder) : runR (pure a : RecordM α) r = (.ok a, r) := rfl

/-- The graph of a recorder's nodes and kernels (`Node.evalWith` reads only its kernels). -/
def graphOf (r : Recorder) : Graph := ⟨r.nodes, r.zero.toList, [], r.kernels, [], r.cursor, []⟩

/-- One node's value appended to the values before it. -/
def evalStep (env : Env) (g : Graph) (values : Array Value) (n : Node) : Array Value :=
  values.push (Id.run (n.evalWith env.π g env.seedPrefix env.publicInput env.stream values))

/-- The values of a list of nodes, in order. -/
def evalList (env : Env) (g : Graph) (nodes : List Node) : Array Value :=
  nodes.foldl (evalStep env g) #[]

/-- **The values of a recorder's nodes.** -/
def vals (env : Env) (r : Recorder) : Array Value := evalList env (graphOf r) r.nodes.toList

/-- Node `i`'s value (`default` past the last node). -/
def valueAt (env : Env) (r : Recorder) (i : Nat) : Value := (vals env r)[i]!

/-- Node `i`'s value as an element. -/
def valE (env : Env) (r : Recorder) (i : Nat) : E := (valueAt env r i).toE

/-- The nodes a node reads: its operands, a ring-weight node's kernel's. -/
def nodeArgs (kernels : Array (List Nat)) : Node → List Nat
  | .add a b | .mul a b => [a, b]
  | .hash s _ _ | .low s | .wide s _ | .bits s _ _ => [s]
  | .ringWeight k _ => kernels[k]!
  | _ => []

/-- **A well-formed recorder.** -/
structure Good (r : Recorder) : Prop where
  index : ∀ n i, r.index.get? n = some i → r.nodes[i]? = some n
  args : ∀ (i : Nat) n, r.nodes[i]? = some n → ∀ a ∈ nodeArgs r.kernels n, a < i
  kernels : ∀ (i : Nat) k n, r.nodes[i]? = some (Node.ringWeight k n) → k < r.kernels.size
  state : r.state < r.nodes.size
  zero : ∀ i ∈ r.zero.toList, i < r.nodes.size
  seed : r.nodes[0]? = some .seed

/-- **`r'` extends `r`**: its nodes and kernels. -/
structure Le (r r' : Recorder) : Prop where
  nodes : r.nodes.toList <+: r'.nodes.toList
  kernels : r.kernels.toList <+: r'.kernels.toList

theorem Le.refl (r : Recorder) : Le r r := ⟨List.prefix_refl _, List.prefix_refl _⟩

theorem Le.trans {r r' r'' : Recorder} (h : Le r r') (h' : Le r' r'') : Le r r'' :=
  ⟨h.nodes.trans h'.nodes, h.kernels.trans h'.kernels⟩

/-! ## Values -/

theorem size_foldl_evalStep (env : Env) (g : Graph) :
    ∀ (nodes : List Node) (init : Array Value), (nodes.foldl (evalStep env g) init).size = init.size + nodes.length
  | [], init => by simp
  | n :: ns, init => by
    rw [List.foldl_cons, size_foldl_evalStep env g ns]
    simp [evalStep, Array.size_push]
    omega

/-- `evalList` returns one value a node. -/
theorem size_evalList (env : Env) (g : Graph) (nodes : List Node) :
    (evalList env g nodes).size = nodes.length := by
  simp [evalList, size_foldl_evalStep]

theorem getElem?_foldl_evalStep (env : Env) (g : Graph) :
    ∀ (nodes : List Node) (init : Array Value) (i : Nat), i < init.size →
      (nodes.foldl (evalStep env g) init)[i]? = init[i]?
  | [], _, _, _ => rfl
  | n :: ns, init, i, h => by
    rw [List.foldl_cons, getElem?_foldl_evalStep env g ns _ i (by simp [evalStep]; omega)]
    simp only [evalStep, Array.getElem?_push]
    split
    · omega
    · rfl

/-- The values of a prefix are a prefix of the values. -/
theorem getElem?_evalList_append (env : Env) (g : Graph) (l l' : List Node) (i : Nat) (h : i < l.length) :
    (evalList env g (l ++ l'))[i]? = (evalList env g l)[i]? := by
  unfold evalList
  rw [List.foldl_append, getElem?_foldl_evalStep env g l' _ i (by rw [size_foldl_evalStep]; simp; omega)]

/-- The values of `l ++ [n]`. -/
theorem evalList_concat (env : Env) (g : Graph) (l : List Node) (n : Node) :
    evalList env g (l ++ [n]) = evalStep env g (evalList env g l) n := by
  unfold evalList
  rw [List.foldl_append]
  rfl

/-- A node's value reads the graph only through its kernels. -/
theorem evalWith_graph (env : Env) {g g' : Graph} (values : Array Value) (n : Node)
    (h : ∀ k m, n = .ringWeight k m → g.kernels[k]! = g'.kernels[k]!) :
    n.evalWith env.π g env.seedPrefix env.publicInput env.stream values =
      n.evalWith env.π g' env.seedPrefix env.publicInput env.stream values := by
  cases n with
  | ringWeight k m => simp only [Node.evalWith, h k m rfl]
  | _ => rfl

/-- The values of a list of nodes read the graph only through the kernels its ring-weight nodes name. -/
theorem foldl_evalStep_graph (env : Env) {g g' : Graph} (l : List Node)
    (h : ∀ n ∈ l, ∀ k m, n = .ringWeight k m → g.kernels[k]! = g'.kernels[k]!) (init : Array Value) :
    l.foldl (evalStep env g) init = l.foldl (evalStep env g') init := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil]
  | cons n ns ih =>
    simp only [List.foldl_cons]
    have hn : evalStep env g init n = evalStep env g' init n := by
      unfold evalStep
      rw [evalWith_graph env _ n (h n (List.mem_cons_self ..))]
    rw [hn]
    exact ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) _

/-- `evalList` depends on the graph only through the kernels its ring-weight nodes name. -/
theorem evalList_graph (env : Env) {g g' : Graph} (l : List Node)
    (h : ∀ n ∈ l, ∀ k m, n = .ringWeight k m → g.kernels[k]! = g'.kernels[k]!) :
    evalList env g l = evalList env g' l :=
  foldl_evalStep_graph env l h #[]

/-- A list and an extension of it agree at every index of the list. -/
theorem getElem!_eq_of_prefix {α : Type} [Inhabited α] {l l' : List α} (h : l <+: l') {k : Nat}
    (hk : k < l.length) : l.toArray[k]! = l'.toArray[k]! := by
  have hk' : k < l'.length := Nat.lt_of_lt_of_le hk h.length_le
  simp only [getElem!_def, List.getElem?_toArray, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
    h.getElem hk]

/-- **Values are stable**: a recorder extending a well-formed one gives its nodes the same values. -/
theorem vals_getElem? {env : Env} {r r' : Recorder} (hg : Good r) (hle : Le r r') {i : Nat}
    (hi : i < r.nodes.size) : (vals env r')[i]? = (vals env r)[i]? := by
  unfold vals
  obtain ⟨l', hl'⟩ := hle.nodes
  rw [← hl', getElem?_evalList_append env _ _ _ i (by simpa using hi)]
  rw [evalList_graph env (g' := graphOf r) r.nodes.toList]
  intro n hn k m hnk
  subst hnk
  obtain ⟨j, hj, hjn⟩ := List.getElem_of_mem hn
  have hk : k < r.kernels.size := hg.kernels j k m (by rw [← Array.getElem?_toList, List.getElem?_eq_getElem hj, hjn])
  have := getElem!_eq_of_prefix hle.kernels (k := k) (by simpa using hk)
  simpa [graphOf] using this.symm

/-- Extending a good recorder keeps the value of each of its nodes. -/
theorem valueAt_of_le {env : Env} {r r' : Recorder} (hg : Good r) (hle : Le r r') {i : Nat}
    (hi : i < r.nodes.size) : valueAt env r' i = valueAt env r i := by
  simp only [valueAt, getElem!_def, vals_getElem? hg hle hi]

/-- Extending a good recorder keeps the element of each of its nodes. -/
theorem valE_of_le {env : Env} {r r' : Recorder} (hg : Good r) (hle : Le r r') {i : Nat}
    (hi : i < r.nodes.size) : valE env r' i = valE env r i := by
  simp only [valE, valueAt_of_le hg hle hi]

/-- The seed's value reads as zero. -/
theorem valE_zero {env : Env} {r : Recorder} (hg : Good r) : valE env r 0 = 0 := by
  have h0 : 0 < r.nodes.size := by
    have := hg.seed
    rw [Array.getElem?_eq_some_iff] at this
    exact this.1
  have hs : r.nodes.toList = [Node.seed] ++ r.nodes.toList.drop 1 := by
    have := hg.seed
    rw [Array.getElem?_eq_some_iff] at this
    obtain ⟨_, h⟩ := this
    cases hl : r.nodes.toList with
    | nil => simp [← Array.length_toList, hl] at h0
    | cons n ns =>
      have : n = .seed := by
        have := (Array.getElem_toList (xs := r.nodes) (i := 0) h0)
        rw [← h, ← this]; simp [hl]
      simp [this]
  unfold valE valueAt vals
  rw [getElem!_def, hs, getElem?_evalList_append env _ _ _ 0 (by simp)]
  rfl

/-! ## Valuations -/

/-- **A valuation**: the nodes so far (at least the seed), their values as elements (node `0`, the seed, reads as
zero), and the nodes themselves. -/
structure Val where
  size : Nat
  v : Nat → E
  node : Nat → Option Node
  zero : v 0 = 0
  pos : 0 < size

/-- `w'` extends `w`: more nodes, the same before. -/
def Val.Le (w w' : Val) : Prop :=
  w.size ≤ w'.size ∧ ∀ a < w.size, w.v a = w'.v a ∧ w.node a = w'.node a

theorem Val.Le.refl (w : Val) : w.Le w := ⟨Nat.le_refl _, fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem Val.Le.trans {w w' w'' : Val} (h : w.Le w') (h' : w'.Le w'') : w.Le w'' :=
  ⟨Nat.le_trans h.1 h'.1, fun a ha ↦
    ⟨(h.2 a ha).1.trans (h'.2 a (Nat.lt_of_lt_of_le ha h.1)).1,
      (h.2 a ha).2.trans (h'.2 a (Nat.lt_of_lt_of_le ha h.1)).2⟩⟩

/-- **A recorder's valuation.** -/
def valOf (env : Env) (r : Recorder) : Val :=
  ⟨max r.nodes.size 1, fun a ↦ if a = 0 then 0 else valE env r a, fun a ↦ r.nodes[a]?, by simp, by omega⟩

/-- The valuation of a good recorder reads node `a` as `valE`. -/
theorem valOf_v {env : Env} {r : Recorder} (hg : Good r) (a : Nat) : (valOf env r).v a = valE env r a := by
  by_cases h : a = 0
  · subst h; simp [valOf, valE_zero hg]
  · simp [valOf, h]

/-- A good recorder has at least one node. -/
theorem size_pos {r : Recorder} (hg : Good r) : 0 < r.nodes.size := by
  have := hg.seed
  rw [Array.getElem?_eq_some_iff] at this
  exact this.1

/-- The valuation of a good recorder has one value a node. -/
theorem valOf_size {env : Env} {r : Recorder} (hg : Good r) : (valOf env r).size = r.nodes.size := by
  have := size_pos hg
  simp only [valOf]; omega

/-- Extending a recorder keeps its existing nodes. -/
theorem getElem?_of_le {r r' : Recorder} (hle : Le r r') {a : Nat} (ha : a < r.nodes.size) :
    r'.nodes[a]? = r.nodes[a]? := by
  rw [← Array.getElem?_toList, ← Array.getElem?_toList]
  obtain ⟨t, ht⟩ := hle.nodes
  rw [← ht, List.getElem?_append_left (by simpa using ha)]

/-- The valuation grows with the recorder. -/
theorem valOf_le {env : Env} {r r' : Recorder} (hg : Good r) (hle : Le r r') : (valOf env r).Le (valOf env r') := by
  have hl := hle.nodes.length_le
  simp only [Array.length_toList] at hl
  refine ⟨?_, fun a ha ↦ ?_⟩
  · simp only [valOf]; omega
  · rw [valOf_size hg] at ha
    refine ⟨?_, ?_⟩
    · simp only [valOf]
      split
      · rfl
      · exact (valE_of_le hg hle ha).symm
    · simp only [valOf]
      exact (getElem?_of_le hle ha).symm

/-! ## The channel a recorder stands for -/

/-- **The verifier's channel** the recorder's state stands for: the stream, the cursor, the bytes absorbed, the
state node's digest, the zeros' values. -/
def chanOf (env : Env) (r : Recorder) : KeccakChannel :=
  ⟨env.stream.toArray, r.cursor, r.absorbed, (valueAt env r r.state).bytes.take stateBytes, r.zero.map (valE env r)⟩

variable {env : Env}

/-! ## The verifier's runs -/

/-- The verifier on `E` from a channel. -/
def runE {β : Type} (env : Env) (y : ChannelM Id β) (c : KeccakChannel) : Except Error β × KeccakChannel :=
  Id.run ((y.run env.π).run.run c)

/-- A verifier run of a `bind` runs `y`, then `f` on its result, stopping on an error. -/
theorem runE_bind {α β : Type} (y : ChannelM Id α) (f : α → ChannelM Id β) (c : KeccakChannel) :
    runE env (y >>= f) c = match (runE env y c).1 with
      | .ok a => runE env (f a) (runE env y c).2
      | .error e => (.error e, (runE env y c).2) := by
  simp only [runE, ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind, Id.run_bind]
  generalize (ExceptT.run (y.run env.π)).run c = p
  obtain ⟨e | a, c'⟩ := p <;> rfl

/-- A verifier run of `pure a` returns `a` and keeps the channel. -/
theorem runE_pure {α : Type} (a : α) (c : KeccakChannel) : runE env (pure a : ChannelM Id α) c = (.ok a, c) := rfl

/-! ## Related values -/

/-- **How a recorder's value stands for a value of `E`** at a valuation, stably. -/
class Rel (α : Type) (β : Type) where
  R : Val → α → β → Prop
  mono : ∀ {w w' : Val}, w.Le w' → ∀ {a : α} {b : β}, R w a b → R w' a b

/-- A scalar: a node whose value is the `E` value. -/
instance instRelScalar : Rel Nat E where
  R w a y := a < w.size ∧ w.v a = y
  mono := by
    intro w w' h a b hab
    obtain ⟨h1, h2⟩ := hab
    exact ⟨Nat.lt_of_lt_of_le h1 h.1, by rw [← (h.2 _ h1).1, h2]⟩

/-- Data: equal. -/
abbrev Rel.eq (α : Type) : Rel α α where
  R _ a b := a = b
  mono := by intro _ _ _ _ _ h; exact h

instance : Rel Nat Nat := Rel.eq Nat
instance : Rel Unit Unit := Rel.eq Unit
instance : Rel E E := Rel.eq E

instance instRelList {α β : Type} [Rel α β] : Rel (List α) (List β) where
  R w l l' := List.Forall₂ (Rel.R w) l l'
  mono := by intro _ _ h _ _ hl; exact hl.imp fun _ _ ↦ Rel.mono h

instance instRelArray {α β : Type} [Rel α β] : Rel (Array α) (Array β) where
  R w l l' := List.Forall₂ (Rel.R w) l.toList l'.toList
  mono := by intro _ _ h _ _ hl; exact hl.imp fun _ _ ↦ Rel.mono h

instance instRelOption {α β : Type} [Rel α β] : Rel (Option α) (Option β) where
  R w o o' := match o, o' with
    | none, none => True
    | some a, some b => Rel.R w a b
    | _, _ => False
  mono := by
    intro _ _ h o o' ho
    cases o <;> cases o' <;> simp_all only
    exact Rel.mono h ho

instance instRelProd {α β γ δ : Type} [Rel α β] [Rel γ δ] : Rel (α × γ) (β × δ) where
  R w p q := Rel.R w p.1 q.1 ∧ Rel.R w p.2 q.2
  mono := by intro _ _ h _ _ hp; exact ⟨Rel.mono h hp.1, Rel.mono h hp.2⟩

/-! ## The judgment -/

/-- **The recorder's `x` simulates the verifier's `y`** from every well-formed recorder whose valuation extends `w`.
The recorder returns a value related to some `b`, ends extended and well-formed, its cursor not before the start's,
its value satisfying `Q`. Either its cursor is past the stream's end and the verifier stops, or the verifier returns
`b` from the channel the start stood for, in the channel the end stands for. -/
def SimG {α β : Type} [Rel α β] (env : Env) (w : Val) (x : RecordM α) (y : ChannelM Id β)
    (Q : Val → α → Prop) : Prop :=
  ∀ r, Good r → w.Le (valOf env r) →
    ∃ a b, (runR x r).1 = .ok a ∧ Good (runR x r).2 ∧ Le r (runR x r).2 ∧ r.cursor ≤ (runR x r).2.cursor ∧
      Rel.R (valOf env (runR x r).2) a b ∧ Q (valOf env (runR x r).2) a ∧
      ((env.stream.length < (runR x r).2.cursor ∧ ∃ e, (runE env y (chanOf env r)).1 = .error e) ∨
        runE env y (chanOf env r) = (.ok b, chanOf env (runR x r).2))

/-- **The judgment**: `SimG` with no condition on the result. -/
def SimAt {α β : Type} [Rel α β] (env : Env) (w : Val) (x : RecordM α) (y : ChannelM Id β) : Prop :=
  SimG env w x y (fun _ _ ↦ True)

variable {α β γ δ : Type} [Rel α β] [Rel γ δ]

theorem SimG.pure {w : Val} {a : α} {b : β} {Q : Val → α → Prop} (h : Rel.R w a b) (hQ : ∀ w', w.Le w' → Q w' a) :
    SimG env w (Pure.pure a) (Pure.pure b) Q := by
  intro r hg hr
  rw [runR_pure]
  exact ⟨a, b, rfl, hg, Le.refl r, Nat.le_refl _, Rel.mono hr h, hQ _ hr, Or.inr rfl⟩

theorem SimAt.pure {w : Val} {a : α} {b : β} (h : Rel.R w a b) : SimAt env w (Pure.pure a) (Pure.pure b) :=
  SimG.pure h (fun _ _ ↦ trivial)

/-- **Sequencing**: a step, its result satisfying `P`, then a continuation. -/
theorem SimG.bindQ {w : Val} {x : RecordM α} {y : ChannelM Id β} {f : α → RecordM γ} {g : β → ChannelM Id δ}
    {P : Val → α → Prop} {Q : Val → γ → Prop} (hx : SimG env w x y P)
    (hf : ∀ w' a b, w.Le w' → Rel.R w' a b → P w' a → SimG env w' (f a) (g b) Q) :
    SimG env w (x >>= f) (y >>= g) Q := by
  intro r hg hr
  obtain ⟨a, b, hxa, hg1, hle1, hc1, hab, hP, hx1⟩ := hx r hg hr
  have hw1 : w.Le (valOf env (runR x r).2) := hr.trans (valOf_le hg hle1)
  obtain ⟨a', b', hfa, hg2, hle2, hc2, hab', hQ, hx2⟩ := hf _ a b hw1 hab hP _ hg1 (Val.Le.refl _)
  rw [runR_bind_ok f hxa]
  refine ⟨a', b', hfa, hg2, hle1.trans hle2, Nat.le_trans hc1 hc2, hab', hQ, ?_⟩
  rcases hx1 with ⟨h1, e, he⟩ | h1
  · exact Or.inl ⟨Nat.lt_of_lt_of_le h1 hc2, e, by rw [runE_bind, he]⟩
  rcases hx2 with ⟨h2, e, he⟩ | h2
  · exact Or.inl ⟨h2, e, by rw [runE_bind, h1]; exact he⟩
  · right
    rw [runE_bind, h1]
    exact h2

/-- **Sequencing**: a step, then a continuation. -/
theorem SimG.bind {w : Val} {x : RecordM α} {y : ChannelM Id β} {f : α → RecordM γ} {g : β → ChannelM Id δ}
    {Q : Val → γ → Prop} (hx : SimAt env w x y) (hf : ∀ w' a b, w.Le w' → Rel.R w' a b → SimG env w' (f a) (g b) Q) :
    SimG env w (x >>= f) (y >>= g) Q :=
  SimG.bindQ hx fun w' a b hw hab _ ↦ hf w' a b hw hab

theorem SimAt.bind {w : Val} {x : RecordM α} {y : ChannelM Id β} {f : α → RecordM γ} {g : β → ChannelM Id δ}
    (hx : SimAt env w x y) (hf : ∀ w' a b, w.Le w' → Rel.R w' a b → SimAt env w' (f a) (g b)) :
    SimAt env w (x >>= f) (y >>= g) :=
  SimG.bind hx hf

end Pi1.Proof.Record

end
