module

public import Pi2.Contract.Replay
public import Base.Evm.Ops

/-!
# The replay simulates the verifier

A replay step `r : RecM α` and a verifier step `s : ChanM Id β` correspond (`Sim r s P`) when, from a replay channel
and a verifier channel that agree (`Rel`: same cursor and bytes absorbed, the verifier's Keccak state the word of the
replay's state node, every node required nonzero so far nonzero on the calldata), whatever the replay gives, the
verifier gives a related result with agreeing channels, unless the replay read past the stream or required a node
nonzero that is zero, and then the verifier rejects. The replay depends on no calldata; the verifier runs on the
calldata `d`, the graph's node values on it are `V`.

`Sim` composes (`Sim.bind`, `Sim.foldlM`, `Sim.mapM`) and holds of the channel's operations (`Sim.input`,
`Sim.sample`, `Sim.requireNonzero`) and of the replay's arithmetic, lifted (`Sim.lift`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters LeanVM.Semantics

/-- **What the simulation is about**: a graph `g` with nodes `L`, their index `ix`, and calldata `d` that holds at
least the resolved claim. -/
structure Ctx where
  g : Graph
  L : List Node
  ix : Index
  d : Bytes
  hg : Replayable g L
  hix : ix.Sound L
  hd : base ≤ d.length

/-- The replay's channel only moves forward. -/
def Mono (rs rs' : RS) : Prop := rs.cursor ≤ rs'.cursor ∧ rs.nonzero <+: rs'.nonzero

/-- A verifier step's result on a channel. -/
def runS {β : Type} (s : ChanM Id β) (c : Chan) : Option (β × Chan) := s c

/-- A replay step only moves its channel forward. -/
def RMono {α : Type} (r : RecM α) : Prop := ∀ rs a rs', r rs = some (a, rs') → Mono rs rs'

theorem Mono.refl (rs : RS) : Mono rs rs := ⟨le_refl _, List.prefix_refl _⟩

theorem Mono.trans {a b c : RS} (h₁ : Mono a b) (h₂ : Mono b c) : Mono a c :=
  ⟨le_trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩

theorem runS_bind {β γ : Type} (s : ChanM Id β) (f : β → ChanM Id γ) (c : Chan) :
    runS (s >>= f) c = match runS s c with
      | none => none
      | some (b, c') => runS (f b) c' := by
  unfold runS
  have e : ∀ o : Option (β × Chan), s c = o → (s >>= f) c = match o with
      | none => none
      | some (b, c') => f b c' := by
    intro o h
    rcases o with _ | ⟨b, c'⟩
    · simp only [bind, StateT.bind, OptionT.bind, OptionT.mk, h]; rfl
    · simp only [bind, StateT.bind, OptionT.bind, OptionT.mk, h]
  exact e _ rfl

theorem runS_pure {β : Type} (b : β) (c : Chan) : runS (pure b) c = some (b, c) := rfl

theorem rec_bind {α α' : Type} (r : RecM α) (f : α → RecM α') (rs : RS) :
    (r >>= f) rs = match r rs with
      | none => none
      | some (a, rs') => f a rs' := by
  show (r rs >>= fun p ↦ f p.1 p.2) = _
  rcases r rs with _ | ⟨a, rs'⟩ <;> rfl

/-! ## Monotonicity -/

theorem RMono.pure {α : Type} (a : α) : RMono (Pure.pure a) := fun rs _ _ h ↦ by
  cases h; exact Mono.refl rs

theorem RMono.bind {α α' : Type} {r : RecM α} {f : α → RecM α'} (h₁ : RMono r) (h₂ : ∀ a, RMono (f a)) :
    RMono (r >>= f) := fun rs a' rs'' h ↦ by
  rw [rec_bind] at h
  rcases hr : r rs with _ | ⟨a, rs'⟩ <;> rw [hr] at h
  · cases h
  exact (h₁ _ _ _ hr).trans (h₂ a _ _ _ h)

theorem RMono.lift {α : Type} (p : Option α) : RMono (Pi2.Contract.lift p) := fun rs _ _ h ↦ by
  unfold Pi2.Contract.lift at h
  rcases p with _ | a <;> cases h
  exact Mono.refl rs

theorem RMono.foldlM {α γ : Type} {f : α → γ → RecM α} (l : List γ) (hf : ∀ a x, RMono (f a x)) :
    ∀ a, RMono (l.foldlM f a) := by
  induction l with
  | nil => exact fun a ↦ RMono.pure a
  | cons x l ih => exact fun a ↦ RMono.bind (hf a x) ih

theorem RMono.mapM {α γ : Type} {f : γ → RecM α} (l : List γ) (hf : ∀ x, RMono (f x)) : RMono (l.mapM f) := by
  induction l with
  | nil => exact RMono.pure _
  | cons x l ih =>
    simp only [List.mapM_cons]
    exact RMono.bind (hf x) fun _ ↦ RMono.bind ih fun _ ↦ RMono.pure _

namespace Ctx

variable (C : Ctx)

/-- The element node `i` stands for on the calldata. -/
abbrev V (i : Nat) : E := Base.Evm.V C.g C.d i

/-- The word of node `i` on the calldata. -/
abbrev W (i : Nat) : Nat := Base.Evm.W C.g C.d i

/-- **Node `i` is the value node of `e`.** -/
def Is (i : Nat) (e : E) : Prop := C.V i = e ∧ isWord C.L i = true

/-- The stream: the calldata after the resolved claim. -/
def stream : Bytes := C.d.drop base

/-- The replay's channel is good: within the stream, every node it required nonzero nonzero. -/
def Good (rs : RS) : Prop := rs.cursor ≤ C.stream.length ∧ ∀ i ∈ rs.nonzero, C.V i ≠ 0

/-- **The channels agree.** -/
def Rel (rs : RS) (c : Chan) : Prop :=
  c.data = C.stream ∧ c.cursor = rs.cursor ∧ c.absorbed = rs.absorbed ∧ c.state = wordBytes (C.W rs.state) ∧
    C.Good rs




/-- **The replay step `r` simulates the verifier step `s`**, their results related by `P`. -/
def Sim {α β : Type} (r : RecM α) (s : ChanM Id β) (P : α → β → Prop) : Prop :=
  RMono r ∧ ∀ rs c a rs', C.Rel rs c → r rs = some (a, rs') →
    (C.Good rs' → ∃ b c', runS s c = some (b, c') ∧ P a b ∧ C.Rel rs' c') ∧
    (¬ C.Good rs' → runS s c = none)

theorem Good.of_mono {rs rs' : RS} (h : Mono rs rs') (g : C.Good rs') : C.Good rs :=
  ⟨le_trans h.1 g.1, fun i hi ↦ g.2 i (h.2.subset hi)⟩

/-! ## Composition -/

theorem Sim.pure {α β : Type} {a : α} {b : β} {P : α → β → Prop} (h : P a b) :
    C.Sim (Pure.pure a) (Pure.pure b) P := by
  refine ⟨RMono.pure a, fun rs c a' rs' hR hr ↦ ?_⟩
  cases hr
  exact ⟨fun _ ↦ ⟨b, c, rfl, h, hR⟩, fun hg ↦ absurd hR.2.2.2.2 hg⟩

theorem Sim.bind {α α' β β' : Type} {r : RecM α} {s : ChanM Id β} {P : α → β → Prop}
    {f : α → RecM α'} {k : β → ChanM Id β'} {Q : α' → β' → Prop}
    (h₁ : C.Sim r s P) (hm : ∀ a, RMono (f a)) (h₂ : ∀ a b, P a b → C.Sim (f a) (k b) Q) :
    C.Sim (r >>= f) (s >>= k) Q := by
  refine ⟨RMono.bind h₁.1 hm, fun rs c a'' rs'' hR hr ↦ ?_⟩
  rw [rec_bind] at hr
  rcases hr1 : r rs with _ | ⟨a, rs'⟩ <;> rw [hr1] at hr
  · cases hr
  obtain ⟨ok1, bad1⟩ := h₁.2 rs c a rs' hR hr1
  have m2 := hm a rs' a'' rs'' hr
  rw [runS_bind]
  by_cases g1 : C.Good rs'
  · obtain ⟨b, c', hs, hP, hR'⟩ := ok1 g1
    rw [hs]
    exact (h₂ a b hP).2 rs' c' a'' rs'' hR' hr
  · rw [bad1 g1]
    exact ⟨fun g2 ↦ absurd (Good.of_mono C m2 g2) g1, fun _ ↦ rfl⟩

theorem Sim.weaken {α β : Type} {r : RecM α} {s : ChanM Id β} {P Q : α → β → Prop} (h : C.Sim r s P)
    (hPQ : ∀ a b, P a b → Q a b) : C.Sim r s Q := by
  refine ⟨h.1, fun rs c a rs' hR hr ↦ ?_⟩
  obtain ⟨ok, bad⟩ := h.2 rs c a rs' hR hr
  refine ⟨fun g ↦ ?_, bad⟩
  obtain ⟨b, c', hs, hP, hR'⟩ := ok g
  exact ⟨b, c', hs, hPQ a b hP, hR'⟩

/-- **A step of arithmetic**: what `Holds` of a replay computation, of the verifier's value. -/
theorem Sim.lift {α β : Type} {p : Option α} {b : β} {P : α → β → Prop} (h : Holds p fun a ↦ P a b) :
    C.Sim (Pi2.Contract.lift p) (Pure.pure b) P := by
  refine ⟨RMono.lift p, fun rs c a rs' hR hr ↦ ?_⟩
  unfold Pi2.Contract.lift at hr
  rcases hp : p with _ | a' <;> rw [hp] at hr <;> cases hr
  exact ⟨fun _ ↦ ⟨b, c, rfl, h a hp, hR⟩, fun hg ↦ absurd hR.2.2.2.2 hg⟩

theorem Sim.foldlM {α β γ : Type} {f : α → γ → RecM α} {F : β → γ → ChanM Id β} {R : α → β → Prop}
    (l : List γ) (hm : ∀ a x, RMono (f a x)) (hf : ∀ x ∈ l, ∀ a b, R a b → C.Sim (f a x) (F b x) R) :
    ∀ a b, R a b → C.Sim (l.foldlM f a) (l.foldlM F b) R := by
  induction l with
  | nil => exact fun a b h ↦ Sim.pure C h
  | cons x l ih =>
    intro a b h
    simp only [List.foldlM_cons]
    exact Sim.bind C (hf x List.mem_cons_self a b h) (fun a' ↦ RMono.foldlM l hm a')
      fun a' b' h' ↦ ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) a' b' h'

theorem Sim.mapM {α β γ : Type} {f : γ → RecM α} {F : γ → ChanM Id β} {R : α → β → Prop}
    (l : List γ) (hm : ∀ x, RMono (f x)) (hf : ∀ x ∈ l, C.Sim (f x) (F x) R) :
    C.Sim (l.mapM f) (l.mapM F) (List.Forall₂ R) := by
  induction l with
  | nil => exact Sim.pure C List.Forall₂.nil
  | cons x l ih =>
    simp only [List.mapM_cons]
    refine Sim.bind C (hf x List.mem_cons_self) (fun _ ↦ RMono.bind (RMono.mapM l hm)
      fun _ ↦ RMono.pure _) fun a b h ↦ ?_
    exact Sim.bind C (ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) (fun _ ↦ RMono.pure _)
      fun as bs hs ↦ Sim.pure C (List.Forall₂.cons h hs)

end Ctx

end Pi2.Contract

end
