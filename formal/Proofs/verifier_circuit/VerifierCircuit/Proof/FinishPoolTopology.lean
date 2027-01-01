module

public import VerifierCircuit.Proof.FinishUTopologySizes

public import VerifierCircuit.Proof.FinishPathRead
public import VerifierCircuit.Proof.RingSwitchUFinish
public import VerifierCircuit.Proof.SwitchTopology
public import Spec.VerifierCircuit.Universal.Merkle
import Batteries.Control.Lemmas
import LeanPcs.Protocol.OpenWithHash

/-! # Topology of the Merkle pool

The nodes of the pool, the values of the one-hots, the query slots, the repeat flags and the paths are hints. A run of
a step of the pool with other hints records the same circuit, and the two pools differ only in their nodes
(`SamePool`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Compile (Bytes)
open Spec.VerifierCircuit.Universal.Merkle

/-- Two one-hots of one range and one set of cells. Their hints may differ. -/
def SameOneHot (a b : OneHot) : Prop := a.low = b.low ∧ a.entries = b.entries

def SameTree (a b : Tree) : Prop :=
  a.number = b.number ∧ a.root = b.root ∧ SameOneHot a.height b.height ∧ a.active = b.active

def SameOpening (a b : OpeningCells) : Prop :=
  SameTree a.tree b.tree ∧ SameOneHot a.rowWords b.rowWords ∧ a.queries = b.queries ∧ a.entries = b.entries

/-- Two pools with the same cells. The nodes are hints and may differ. -/
structure SamePool (a b : Pool) : Prop where
  gives : a.gives = b.gives
  takes : a.takes = b.takes
  units : a.units = b.units
  openings : List.Forall₂ SameOpening a.openings.toList b.openings.toList

private theorem lift_run {α : Type} {o : Option α} {s u : Builder} {a : α}
    (run : (liftM o : Build α).run s = some (a, u)) : o = some a ∧ u = s := by
  cases o <;> cases run; exact ⟨rfl, rfl⟩

theorem option_runs {α β : Type} {o : Option α} {o' : Option β} {R : α → β → Prop}
    (h : ∀ a b, o = some a → o' = some b → R a b) : SameRuns (liftM o) (liftM o') R := by
  intro s t u v a b top left right
  obtain ⟨ha, rfl⟩ := lift_run left
  obtain ⟨hb, rfl⟩ := lift_run right
  exact ⟨top, h a b ha hb⟩

theorem WalkPair.liftRuns {α β : Type} {f : Build α} {g : Build β} {R : α → β → Prop}
    (h : SameRuns f g R) : WalkPair (liftM f) (liftM g) R := by
  constructor; intro x y st
  change SameRuns (f >>= fun a => Pure.pure (a, x)) (g >>= fun a => Pure.pure (a, y)) _
  apply SameRuns.bind h; intro _ _ ab
  apply Mirrors.sameRuns; exact .pure ⟨ab, st⟩

private theorem lengths {α β : Type} {xs : List α} {ys : List β} (h : xs.length = ys.length) :
    List.Forall₂ (fun _ _ => True) xs ys :=
  List.forall₂_iff_get.mpr ⟨h, fun _ _ _ => trivial⟩

theorem Mirrors.foldRelated {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {xs : List α} {ys : List β}
    (pairs : List.Forall₂ R xs ys) {f : γ → α → Build γ} {g : δ → β → Build δ} {a : γ} {b : δ} (start : S a b)
    (step : ∀ x y, R x y → ∀ a b, S a b → Mirrors (f a x) (g b y) S) :
    Mirrors (xs.foldlM f a) (ys.foldlM g b) S := by
  induction pairs generalizing a b with
  | nil => exact .pure start
  | cons r _ ih => rw [List.foldlM_cons, List.foldlM_cons]; exact (step _ _ r a b start).bind fun _ _ => ih

theorem Claim.record_topology (c : Claim) : FixedBuild c.record := by
  refine (?_ : FixedBuild _).bindEq fun _ => (?_ : FixedBuild _).bindEq fun _ => .pure rfl
  all_goals exact (limbs_topology _).bindEq fun _ => (constant_topology 0).bindEq fun _ =>
    (Mirrors.guard _).bindEq fun _ => .pure rfl

private theorem give_topology {p q : Pool} (same : SamePool p q) (c : Claim) :
    Mirrors (p.give c) (q.give c) SamePool :=
  (Claim.record_topology c).bind fun r _ e => e ▸ .pure ⟨congrArg (·.push r) same.gives, same.takes, same.units,
    same.openings⟩

private theorem take_topology {p q : Pool} (same : SamePool p q) (c : Claim) :
    Mirrors (p.take c) (q.take c) SamePool :=
  (Claim.record_topology c).bind fun r _ e => e ▸ .pure ⟨same.gives, congrArg (·.push r) same.takes, same.units,
    same.openings⟩

theorem Pool.unit_topology {p q : Pool} (same : SamePool p q) (n m : Node) :
    Mirrors (p.unit n) (q.unit m) SamePool := by
  unfold Pool.unit
  apply (Mirrors.vectorEq (R := fun _ _ => True) (xs := n.children) (ys := m.children) (lengths (by simp))
    fun a b _ => hintedDigest_topology a b).bind; rintro children _ rfl
  apply (free_topology _ _).bind; rintro index _ rfl
  apply (free_topology _ _).bind; rintro level _ rfl
  apply (mul_topology _ _).bind; rintro child _ rfl
  apply (mul_topology _ _).bind; rintro below _ rfl
  apply (merkleHash_topology _).bind; rintro digest _ rfl
  apply (give_topology same _).bind; intro p q same
  apply (take_topology same _).bind; intro p q same
  apply (add_topology _ _).bind; rintro right _ rfl
  apply (take_topology same _).bind; intro p q same
  exact .pure ⟨same.gives, same.takes, congrArg (·.push ⟨children, index, level⟩) same.units, same.openings⟩

theorem Pool.free_topology {p q : Pool} (same : SamePool p q) (a b : Hint) :
    Mirrors (p.free a) (q.free b) SamePool :=
  (hintedDigest_topology _ _).bind fun _ _ e => e ▸ (Proof.free_topology _ _).bind fun _ _ e => e ▸
    (Proof.free_topology _ _).bind fun _ _ e => e ▸ give_topology same _

theorem Pool.sink_topology {p q : Pool} (same : SamePool p q) (a b : Hint) :
    Mirrors (p.sink a) (q.sink b) SamePool :=
  (hintedDigest_topology _ _).bind fun _ _ e => e ▸ (Proof.free_topology _ _).bind fun _ _ e => e ▸
    take_topology same _

private theorem pushes {α β γ : Type} (F : Array α × β → γ → Array α × β)
    (grow : ∀ s x, (F s x).1.size = s.1.size + 1) (xs : List γ) (s : Array α × β) :
    (xs.foldl F s).1.size = s.1.size + xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, grow, List.length_cons]; omega

/-- A plan fills the units, the free claims and the sinks to their sizes. -/
theorem plan_lengths {sizes : Sizes} {nodes : List Node} {gives takes : List Hint} {units : List Node}
    {frees sinks : List Hint} (h : plan sizes nodes gives takes = some (units, frees, sinks)) :
    units.length = sizes.units ∧ frees.length = sizes.frees ∧ sinks.length = sizes.sinks := by
  unfold plan at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at h
  obtain ⟨_, fit, _, ⟨frees, sinks, _⟩, h⟩ := h
  cases h
  simp only [List.length_append, List.length_replicate, Array.length_toList]
  rw [pushes _ (fun _ _ => Array.size_push ..)]
  simp only [Array.size_empty, List.length_range]
  omega

private theorem hints_topology_pairs (xs : List (Val × Val)) :
    Mirrors (xs.mapM Hint.of) (xs.mapM Hint.of) (List.Forall₂ fun _ _ => True) :=
  Mirrors.list (R := Eq) (fun _ _ _ => ⟨fun h run => by cases run; exact ⟨_, _, rfl, h, trivial⟩⟩)
    (by rw [List.forall₂_eq_eq_eq])

/-- `close` records one topology for two pools with other nodes, since a plan has the lengths of `sizes`. -/
theorem Pool.close_topology {p q : Pool} (same : SamePool p q) (sizes : Sizes) :
    SameRuns (p.close sizes) (q.close sizes) SamePool := by
  unfold Pool.close
  rw [same.gives, same.takes]
  apply SameRuns.bind (hints_topology_pairs _).sameRuns; intro _ _ _
  apply SameRuns.bind (hints_topology_pairs _).sameRuns; intro _ _ _
  apply SameRuns.bind (option_runs (R := fun (a b : List Node × List Hint × List Hint) =>
    a.1.length = b.1.length ∧ a.2.1.length = b.2.1.length ∧ a.2.2.length = b.2.2.length) fun _ _ left right => by
      obtain ⟨u, f, k⟩ := plan_lengths left
      obtain ⟨u', f', k'⟩ := plan_lengths right
      exact ⟨u.trans u'.symm, f.trans f'.symm, k.trans k'.symm⟩)
  rintro ⟨units, frees, sinks⟩ ⟨units', frees', sinks'⟩ ⟨hu, hf, hk⟩
  apply SameRuns.bind (Mirrors.foldRelated (lengths hu) same fun _ _ _ _ _ s => Pool.unit_topology s _ _).sameRuns
  intro p q same
  apply SameRuns.bind (Mirrors.foldRelated (lengths hf) same fun _ _ _ _ _ s => Pool.free_topology s _ _).sameRuns
  intro p q same
  apply SameRuns.bind (Mirrors.foldRelated (lengths hk) same fun _ _ _ _ _ s => Pool.sink_topology s _ _).sameRuns
  intro p q same
  rw [same.gives, same.takes]
  apply SameRuns.bind (hints_topology_pairs _).sameRuns; intro _ _ _
  apply SameRuns.bind (hints_topology_pairs _).sameRuns; intro _ _ _
  apply SameRuns.bind (option_runs (R := fun _ _ => True) fun _ _ _ _ => trivial); intro _ _ _
  apply SameRuns.bind (shuffle_topology _ _ _).sameRuns; rintro moved _ rfl
  apply SameRuns.bind (Mirrors.forInEq _ _ fun _ _ =>
    (assertEq_topology _ _).bindEq fun _ => (assertEq_topology _ _).bindEq fun _ => .pure rfl).sameRuns
  intro _ _ _
  exact (Mirrors.pure same).sameRuns

/-- Each successful run of `f` returns a result that satisfies `P`. -/
def Post {α : Type} (f : Walk α) (P : α → Prop) : Prop :=
  ∀ x y s t a, (f.run x).run s = some ((a, y), t) → P a

theorem Post.pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Post (pure a) P :=
  fun _ _ _ _ _ run => by cases run; exact h

private theorem Post.fail {α : Type} {P : α → Prop} : Post failure P :=
  fun _ _ _ _ _ run => by simp [Option.failure_eq_none] at run

theorem Post.bind {α β : Type} {f : Walk α} {g : α → Walk β} {P : α → Prop} {Q : β → Prop}
    (first : Post f P) (next : ∀ a, P a → Post (g a) Q) : Post (f >>= g) Q := by
  intro x _ s _ _ run
  change ((f.run x).run s).bind _ = _ at run
  obtain ⟨⟨⟨a, _⟩, _⟩, left, right⟩ := Option.bind_eq_some_iff.mp run
  exact next a (first _ _ _ _ _ left) _ _ _ _ _ right

theorem Post.loop {α β : Type} {f : α → β → Walk (ForInStep β)} {I : β → Prop} (xs : List α) {b : β}
    (init : I b) (step : ∀ x b, I b → Post (f x b) fun r => I r.value) : Post (forIn xs b f) I := by
  induction xs generalizing b with
  | nil => exact Post.pure init
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact (step x b init).bind fun r h => by cases r with | done => exact Post.pure h | yield => exact ih h

private theorem Post.each {α β : Type} {f : α → Walk β} {P : β → Prop} (step : ∀ a, Post (f a) P) (xs : List α) :
    Post (xs.mapM f) fun ys => ys.length = xs.length ∧ ∀ y ∈ ys, P y := by
  induction xs with
  | nil => exact Post.pure (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (step x).bind fun a ha => ih.bind fun _ has => Post.pure ⟨by simp [has.1], by simpa [ha] using has.2⟩

theorem read_shape (qs : List Nat) (height row : Nat) :
    Post (Spec.VerifierCircuit.Merkle.readPaths qs height row)
      fun ps => ps.length = qs.length ∧ ∀ p ∈ ps, p.leaf.length = row := by
  simp only [Spec.VerifierCircuit.Merkle.readPaths, Std.Legacy.Range.forIn_eq_forIn_range']
  refine (Post.loop _ (I := fun _ => True) trivial fun _ _ _ => Post.pure trivial).bind fun _ _ => ?_
  refine (show Post (Transcript.read _ _) fun _ => True from fun _ _ _ _ _ _ => trivial).bind fun _ _ => ?_
  refine (Post.loop _ (I := fun a : Bytes × Array (Nat × List K) => ∀ c ∈ a.2, c.2.length = row)
    (by simp) fun q a prev => ?_).bind fun a rows => ?_
  · split
    · next ws _ read =>
      refine Post.pure fun c hc => ?_
      rcases Array.mem_push.mp hc with old | rfl
      · exact prev c old
      · simp [(LeanVM.Protocol.Compile.takeRowBack_eq_some read).1]
    · exact (Post.fail (P := fun _ => True)).bind fun _ _ => Post.pure prev
  · split
    · next _ _ tail _ =>
      by_cases empty : tail.isEmpty = true
      · simp only [empty, guard_true, pure_bind]
        refine Post.each (fun q => ?_) qs
        split
        · next _ _ found => exact Post.pure (rows _ (by simpa using List.mem_of_find?_eq_some found))
        · exact Post.fail
      · simp only [empty]; exact (Post.fail (P := fun _ => False)).bind fun _ h => h.elim
    · exact Post.fail

theorem values_pair (qs : List Val) :
    WalkPair (qs.mapM fun q => do return (← q.value).c0.lane.toNat)
      (qs.mapM fun q => do return (← q.value).c0.lane.toNat) fun a b => a.length = b.length := by
  induction qs with
  | nil => exact .pure rfl
  | cons q qs ih =>
    rw [List.mapM_cons]
    apply WalkPair.bind (R := fun _ _ => True)
    · exact (WalkPair.lift (R := fun _ _ => True) ⟨fun h run => by cases run; exact ⟨_, _, rfl, h, trivial⟩⟩).bind
        fun _ _ _ => .pure trivial
    intro _ _ _
    exact ih.bind fun _ _ len => .pure (by simp [len])

theorem read_keeps {p a : Pool} {tree : Nat} {ps : List LeanVM.Protocol.Compile.Opening}
    (h : p.read tree ps = some a) : a = { p with nodes := a.nodes } := by
  unfold Pool.read at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := h
  cases h; rfl

private theorem block_topology (o : OneHot) (m : List Val) (i : Nat) : FixedBuild (planBlock o m i) :=
  (add_topology _ _).bindEq fun _ => (mul_topology _ _).bindEq fun _ =>
    (add_topology _ _).bindEq fun _ => .pure rfl

def SameSchedule (q q' : Option Plan) : Prop := ∀ row, hashPrefix q row = hashPrefix q' row

theorem prepare_topology {o o' : OneHot} (same : SameOneHot o o') :
    Mirrors (Spec.VerifierCircuit.Universal.Merkle.prepare o)
      (Spec.VerifierCircuit.Universal.Merkle.prepare o') SameSchedule := by
  have high : o.high = o'.high := by simp only [OneHot.high, same.1, same.2]
  unfold Spec.VerifierCircuit.Universal.Merkle.prepare
  rw [same.1, high]
  split
  · exact Mirrors.pure fun _ => rfl
  obtain ⟨low, value, cells⟩ := o
  obtain ⟨_, _, _⟩ := o'
  obtain ⟨rfl, rfl⟩ := same
  unfold buildPlan
  apply Mirrors.bind (R := fun p p' : Plan => ∀ row, hashSelected p row = hashSelected p' row)
  · apply Mirrors.bind (R := Eq)
    · exact mask_topology _
    · rintro m _ rfl
      apply Mirrors.bind (R := Eq)
      · exact Mirrors.mapListEq _ (block_topology _ m)
      · rintro bs _ rfl
        exact Mirrors.pure fun _ => rfl
  · intro _ _ h
    exact Mirrors.pure h

/-- The free-word count depends only on the one-hot range. -/
theorem leaf_topology (a b : LeanVM.Protocol.Compile.Opening) {r r' : OneHot} (same : SameOneHot r r') :
    Mirrors (leaf a r) (leaf b r') Eq := by
  have high : r.high = r'.high := by simp only [OneHot.high, same.1, same.2]
  unfold leaf
  rw [high, ← List.forall₂_eq_eq_eq]
  exact Mirrors.list (R := Eq) (fun _ _ _ => VerifierCircuit.Proof.free_topology _ _)
    (by rw [List.forall₂_eq_eq_eq])

private theorem laneGate_topology (m : Val) (x : Word) (c : Val) : FixedBuild (laneGate m x c) :=
  (limbs_topology _).bindEq fun _ => (limbs_topology _).bindEq fun _ =>
    (gate_topology _ _ _).bindEq fun _ => .pure rfl

private theorem inputAt_topology (p : Plan) (row : List Word) (b : Block) (i : Nat) (j : Fin 17) :
    FixedBuild (inputAt p row b i j) := by
  simp only [inputAt]
  split
  · exact .pure rfl
  split
  · exact (limbs_topology _).bindEq fun _ => .pure rfl
  · exact laneGate_topology _ _ _

private theorem fixEnd_topology (p : Plan) (b : Block) (i : Nat) (v : Vector Word 17) :
    FixedBuild (fixEnd p b i v) := by
  unfold fixEnd
  split
  · exact (laneGate_topology _ _ _).bindEq fun _ => .pure rfl
  · exact .pure rfl

private theorem round_topology (p : Plan) (row : List Word) (a : Acc) (x : Block × Nat) :
    FixedBuild (round p row a x) := by
  have inputs : FixedBuild ((Vector.finRange 17).mapM (inputAt p row x.1 x.2)) := by
    apply Mirrors.vectorEq (R := Eq) (by rw [List.forall₂_eq_eq_eq])
    rintro j _ rfl
    exact inputAt_topology _ _ _ _ _
  exact inputs.bindEq fun v => (fixEnd_topology _ _ _ v).bindEq fun input =>
    (absorb_topology _ input).bindEq fun _ => (mul_topology _ _).bindEq fun _ =>
    (add_topology _ _).bindEq fun _ => (mul_topology _ _).bindEq fun _ =>
    (add_topology _ _).bindEq fun _ => .pure rfl

theorem selected_topology (p : Plan) (row : List Word) : FixedBuild (hashSelected p row) :=
  (Mirrors.foldEq _ _ fun x a => round_topology p row a x).bindEq fun _ =>
    (limbs_topology _).bindEq fun _ => (limbs_topology _).bindEq fun _ => .pure rfl

theorem hashPrefix_topology {q q' : Option Plan} (same : SameSchedule q q') (row : List Word) :
    Mirrors (hashPrefix q row) (hashPrefix q' row) Eq := by
  rw [same row]
  cases q' with
  | none => exact merkleHash_topology _
  | some p => exact selected_topology p row

private theorem zip_related {α β γ : Type} {R : β → γ → Prop} (zs : List α) {xs : List β} {ys : List γ}
    (rel : List.Forall₂ R xs ys) : List.Forall₂ (fun a b => a.1 = b.1 ∧ R a.2 b.2) (zs.zip xs) (zs.zip ys) := by
  induction rel generalizing zs with
  | nil => simp
  | cons h _ ih => cases zs with | nil => exact .nil | cons z zs => exact .cons ⟨rfl, h⟩ (ih zs)

theorem opening_topology {p q : Pool} (same : SamePool p q) {t t' : Tree} (sameTree : SameTree t t') (qs : List Val)
    {es fs : List Entry} (lengths : es.length = fs.length)
    {r r' : OneHot} (sameRow : SameOneHot r r') {fold : List Word → Build Val}
    (fixed : ∀ ws, FixedBuild (fold ws)) :
    Mirrors (opening p t qs es r fold) (opening q t' qs fs r' fold) fun a b => a.1 = b.1 ∧ SamePool a.2 b.2 := by
  obtain ⟨number, root, ⟨low, _, entries⟩, active⟩ := t
  obtain ⟨_, _, ⟨_, _, _⟩, _⟩ := t'
  obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := sameTree
  have pairs : List.Forall₂ (fun _ _ => True) es fs :=
    List.forall₂_iff_get.mpr ⟨lengths, fun _ _ _ => trivial⟩
  unfold opening
  dsimp only
  rw [pairs.length_eq]
  apply (Mirrors.guard _).bind; rintro _ _ rfl
  apply (fixed_option _).bind; rintro levels _ rfl
  apply (select_topology _ levels).bind; rintro height _ rfl
  apply (mul_topology _ _).bind; rintro leafLevel _ rfl
  apply (booleans_topology _ _ (by simp [pairs.length_eq])).bind; rintro repeats _ rfl
  apply (prepare_topology sameRow).bind; intro schedule schedule' sameSchedule
  refine (Mirrors.foldRelated (S := fun a b => SamePool a.1 b.1 ∧ a.2 = b.2) (zip_related _ pairs) ⟨same, rfl⟩
    ?_).bind ?_
  · rintro ⟨_, e⟩ ⟨_, f⟩ ⟨rfl, _⟩ ⟨pool, before, rows, cells⟩ ⟨pool', _⟩ ⟨same, rfl⟩
    apply (VerifierCircuit.Proof.free_topology _ _).bind; rintro index _ rfl
    apply (leaf_topology e.path f.path sameRow).bind; rintro row _ rfl
    apply (assertEqIf_topology _ _ _).bind; rintro _ _ rfl
    apply (fixed row).bind; rintro folded _ rfl
    apply (mux_topology _ _ _).bind; rintro value _ rfl
    apply (hashPrefix_topology sameSchedule row).bind; rintro digest _ rfl
    apply (add_topology _ _).bind; rintro sum _ rfl
    apply (mul_topology _ _).bind; rintro place _ rfl
    apply (give_topology same _).bind; intro _ _ same
    exact .pure ⟨same, rfl⟩
  rintro ⟨pool, before, rows, cells⟩ ⟨pool', _⟩ ⟨same, rfl⟩
  apply (fixed_option _).bind; rintro top _ rfl
  apply (mul_topology _ _).bind; rintro rootLevel _ rfl
  apply (take_topology same _).bind; intro pool pool' same
  apply (shuffle_topology _ _ _).bind; rintro moved _ rfl
  apply (Mirrors.mapListEq _ fun _ => (assertEq_topology _ _).bindEq fun _ => .pure rfl).bind; rintro values _ rfl
  refine .pure ⟨rfl, same.gives, same.takes, same.units, ?_⟩
  simp only [Array.toList_push]
  exact List.rel_append same.openings (.cons ⟨⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, sameRow, rfl, rfl⟩ .nil)

end VerifierCircuit.Proof
