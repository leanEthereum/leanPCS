module

public import LeanPcs.Zk.Step.LeafOpen
public import LeanPcs.Zk.Step.M1Env
public import LeanPcs.Zk.Step.M1Plain

/-!
# A point that hides the data, and the planted tree first

What the histories of a distinguisher whose point hides the data (`LeanPcs.Zk.Masked.Step.LeafEnv`) read that
is not of the layout.

* `Security.Rpm.Free.forall_mem_transcript_of_mem_support`: every answer of a run has a property if, from states with
  an invariant, every step of the environment keeps it and gives answers with the property.
* `outsideK`, `hidingPoint`, `hides_hidingPoint`: a fixed point that hides the data.
* `Keeps`: what a computation of the game returns keeps a fact (`Keeps.bind`).
* `TreeInv`: the run of an opening that has not stopped keeps the planted tree first among its trees.
* `AnswerOk`: what an answer of the environment of a hiding choice satisfies: an `announce` is answered by a
  point, and a `query` answered by the matrix `0` opens leaves of a tree of a height.
-/

@[expose] public section

namespace Security.Rpm.Free

open OracleComp

variable {Q : Type} {A : Q → Type} {α σ : Type}

/-- **Every answer of a run satisfies `P`**, if from a state with `I` every step the environment
can take keeps `I` and gives an answer with `P`. -/
theorem forall_mem_transcript_of_mem_support (env : (q : Q) → StateT σ ProbComp (A q))
    (I : σ → Prop) (P : (q : Q) → A q → Prop)
    (hstep : ∀ q s, I s → ∀ z ∈ support ((env q).run s), I z.2 ∧ P q z.1) :
    ∀ (c : Free Q A α) (s : σ), I s → ∀ y ∈ support (c.runTrace env s),
      ∀ e ∈ Trace.transcript y.1, P e.1 e.2 := by
  intro c
  induction c with
  | pure a =>
    intro s _ y hy e he
    rw [runTrace_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact absurd he List.not_mem_nil
  | query q k ih =>
    intro s hs y hy e he
    rw [runTrace_query] at hy
    simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image, exists_prop] at hy
    obtain ⟨z, hz, y', hy', rfl⟩ := hy
    obtain ⟨hI, hP⟩ := hstep q s hs z hz
    have he : e ∈ (⟨q, z.1⟩ : (q : Q) × A q) :: Trace.transcript y'.1 := he
    rcases List.mem_cons.mp he with rfl | he'
    · exact hP
    · exact ih z.1 z.2 hI y' hy' e he'

end Security.Rpm.Free

namespace LeanPcs.Zk

open Spec.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Prover Spec.Verifier
open Spec.Prover (Script stackWordFast grindTries)
open LeanPcs.Protocol (findNonceBelow)
open Spec.LeanPcs.Prover LeanPcs.Prover
open OracleComp OracleSpec
open Security.Rpm.Free (Trace)
open scoped ENNReal

/-! ## A point that hides the data -/

/-- An element of `E` outside `K`. -/
def outsideK : E := ⟨0, 1, 0⟩

/-- A point all of whose coordinates are outside `K`. -/
def hidingPoint (n : Nat) : Vector E n := Vector.replicate n outsideK

/-- The point of coordinates outside `K` hides the data, of at least `2^7` words. -/
theorem hides_hidingPoint {n : Nat} (hn : 7 ≤ n) : Zk.hides (hidingPoint n) = true := by
  have h : (!inK outsideK) = true := by decide
  simp only [Zk.hides, hidingPoint, Vector.toList_replicate, List.take_replicate,
    List.filter_replicate, h, ↓reduceIte, List.length_replicate, decide_eq_true_eq]
  omega

/-! ## What a computation of the game returns -/

/-- **A computation of the game returns values with `P`**, from every state of its run over
`quietBase`. -/
def Keeps {α : Type} (x : OracleComp LSpec α) (P : α → Prop) : Prop := Logs x fun a _ ↦ P a

variable {α β : Type}

/-- A returned value with `P`. -/
theorem keeps_pure {P : α → Prop} {a : α} (h : P a) : Keeps (pure a : OracleComp LSpec α) P :=
  (logs_pure a).mono fun _ _ hb ↦ hb.1 ▸ h

/-- A sequence returns values with `P` if its second computation does, after any value of the
first. -/
theorem Keeps.bind {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {R : α → List LazyEvent → Prop} {P : β → Prop} (hx : Logs x R)
    (hf : ∀ a, Keeps (f a) P) : Keeps (x >>= f) P :=
  Logs.bind hx hf fun _ _ _ _ _ h ↦ h

/-- The value of a computation that returns it without a call has `P`. -/
theorem Keeps.of_pure {P : α → Prop} {a : α} (h : Keeps (pure a : OracleComp LSpec α) P) :
    P a := by
  obtain ⟨w, -, hP⟩ := h quietStart (a, quietStart) (by
    rw [inRom_pure, StateT.run_pure, support_pure]
    exact Set.mem_singleton _)
  exact hP

/-! ## The planted tree stays first -/

/-- **The trees of a run that has not stopped start with a tree of a given height.** -/
def TreeInv {A : Type} (height : Nat) (d : LazyDriver A) : Prop :=
  d.stopped = false → ∃ tree row, d.trees[0]? = some (tree, row) ∧ tree.height = height

/-- A run that has stopped keeps `TreeInv`. -/
theorem TreeInv.of_stopped {A : Type} {height : Nat} {d : LazyDriver A} (h : d.stopped = true) :
    TreeInv height d := fun h' ↦ absurd (h.symm.trans h') (by decide)

/-- A state with the trees and the flag of a state with `TreeInv` has it. -/
theorem TreeInv.congr {A : Type} {height : Nat} {d d' : LazyDriver A} (h : TreeInv height d)
    (hs : d'.stopped = d.stopped) (ht : d'.trees = d.trees) : TreeInv height d' := by
  intro h'
  rw [ht]
  exact h (hs ▸ h')

/-- A state with one more tree after those of a state with `TreeInv`, and its flag, has it. -/
theorem TreeInv.append {A : Type} {height : Nat} {d d' : LazyDriver A} {x : Tree × Nat}
    (h : TreeInv height d) (hs : d'.stopped = d.stopped) (ht : d'.trees = d.trees ++ [x]) :
    TreeInv height d' := by
  intro h'
  obtain ⟨tree, row, htree, hh⟩ := h (hs ▸ h')
  refine ⟨tree, row, ?_, hh⟩
  rw [ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp htree).1]
  exact htree

/-- Steps of a proof that a move of the script keeps `TreeInv`: the returned states, the
sequences and the cases. -/
local macro "tree_steps" hd:term : tactic => `(tactic| repeat' first
  | (with_reducible refine keeps_pure ?_) <;> first
      | exact TreeInv.congr $hd rfl rfl
      | exact TreeInv.of_stopped rfl
      | exact TreeInv.append $hd rfl rfl
  | with_reducible refine Keeps.bind (hashOnly_absorb _ _ _) fun _ ↦ ?_
  | with_reducible refine Keeps.bind (hashOnly_squeeze _) fun _ ↦ ?_
  | with_reducible refine Keeps.bind (hashOnly_absorbNonce _ _) fun _ ↦ ?_
  | with_reducible refine Keeps.bind (hashOnly_findNonceBelow _ _ _) fun _ ↦ ?_
  | with_reducible refine Keeps.bind (hashOnly_buildTreeH _ _) fun _ ↦ ?_
  | split)

/-! ## The answers of the environment -/

/-- **What an answer of the environment of a hiding choice satisfies**: an `announce` is answered
by a point, and a `query` answered by the matrix `0` opens leaves of a tree of a height. -/
def AnswerOk {n : Nat} (height : Nat) : (q : GMove n) → q.Answer → Prop
  | .announce _, r => r ≠ none
  | .iop .query, r => ∀ ps : List Nat,
      r = ((0, ps) : Move.Answer (Move.query : Move Word)) → ∀ x ∈ ps, x < 2 ^ height
  | _, _ => True

end LeanPcs.Zk

end
