module

public import Pi1.Proof.BusEqSteps
public import Pi1.Proof.Combine

/-!
# The bus in two monads

On `E` `bus` and `Bus.combine` are `pure` of one value in every lawful monad (`bus_same`, `combine_same`). Lean has
no free theorem, so the proof follows the code. Two programs are in lock step (`Sim f`) if they are `pure a` and
`pure (f a)`. Each step of the builder keeps lock step with the builder whose layout has another root (`withFixed`),
because the builder reads only the records of its layout.
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Pi1.Flock Pi1.Proof
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)

section Sim

variable {m₁ m₂ : Type → Type} [Monad m₁] [LawfulMonad m₁] [Monad m₂] [LawfulMonad m₂]

/-- `x` is `pure a` and `y` is `pure (f a)`. -/
def Sim {α β : Type} (f : α → β) (x : ChannelM m₁ α) (y : ChannelM m₂ β) : Prop :=
  ∃ a, x = pure a ∧ y = pure (f a)

omit [LawfulMonad m₁] [LawfulMonad m₂] in
theorem sim_pure {α β : Type} (f : α → β) (a : α) :
    Sim f (pure a : ChannelM m₁ α) (pure (f a) : ChannelM m₂ β) :=
  ⟨a, rfl, rfl⟩

theorem Sim.bind {α β γ δ : Type} {f : α → β} {g : γ → δ} {x : ChannelM m₁ α} {y : ChannelM m₂ β}
    {k : α → ChannelM m₁ γ} {k' : β → ChannelM m₂ δ} (h : Sim f x y) (hk : ∀ a, Sim g (k a) (k' (f a))) :
    Sim g (x >>= k) (y >>= k') := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨c, h₁, h₂⟩ := hk a
  exact ⟨c, by rw [pure_bind, h₁], by rw [pure_bind, h₂]⟩

/-- A `foldlM` whose steps keep lock step. -/
theorem sim_foldlM {α β γ : Type} {f : β → γ} {step : β → α → ChannelM m₁ β} {step' : γ → α → ChannelM m₂ γ}
    (h : ∀ s a, Sim f (step s a) (step' (f s) a)) :
    ∀ (l : List α) (s : β), Sim f (l.foldlM step s) (l.foldlM step' (f s))
  | [], s => sim_pure f s
  | a :: l, s => (h s a).bind fun s ↦ sim_foldlM h l s

/-- The builder with the layout's root `x`. -/
def withFixed (x : Spec.Bytes) (b : Builder E) : Builder E := { b with layout := { b.layout with fixed := x } }

variable (x : Spec.Bytes)

theorem pulls_sim (b : Builder E) (o v : ℕ) :
    Sim (Prod.map id (withFixed x)) (b.pulls o v : ChannelM m₁ _) ((withFixed x b).pulls o v : ChannelM m₂ _) := by
  simp only [Builder.pulls, withFixed]
  cases b.pulled.lookup o with
  | some _ => exact sim_pure _ _
  | none =>
    simp only [const_eq, add_eq, digits_eq, pure_bind]
    exact sim_pure _ _

theorem point_sim (b : Builder E) (at_ : At) (v : ℕ) :
    Sim (Prod.map id (withFixed x)) (b.point at_ v : ChannelM m₁ _) ((withFixed x b).point at_ v : ChannelM m₂ _) := by
  simp only [Builder.point, withFixed]
  cases b.points.lookup (at_, v) with
  | some _ => exact sim_pure _ _
  | none =>
    simp only [const_eq, add_eq, zero_eq, one_eq, pure_bind]
    cases at_ with
    | t => exact sim_pure _ _
    | y => simp only [coordinates_eq, pure_bind]; exact sim_pure _ _
    | pulls o => exact Sim.bind (pulls_sim x b o v) fun _ ↦ sim_pure _ _
    | upper => simp only [digits_eq, pure_bind]; exact sim_pure _ _
    | lower => exact Sim.bind (pulls_sim x b _ _) fun _ ↦ sim_pure _ _
    | sum => exact sim_pure _ _

theorem read_sim (b : Builder E) (c : Column) (at_ : At) :
    Sim (Prod.map id (withFixed x)) (b.read c at_ : ChannelM m₁ _) ((withFixed x b).read c at_ : ChannelM m₂ _) := by
  simp only [Builder.read, withFixed, zero_eq, one_eq, pure_bind]
  cases (b.index.lookup (c, at_)).getD b.reads.size == b.reads.size with
  | true =>
    simp only [↓reduceIte]
    exact Sim.bind (point_sim x _ at_ c.vars) fun _ ↦ sim_pure _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact sim_pure _ _

theorem limbs_sim (b : Builder E) (limbs : List Column) (at_ : At) :
    Sim (Prod.map id (withFixed x)) (b.limbs limbs at_ : ChannelM m₁ _)
      ((withFixed x b).limbs limbs at_ : ChannelM m₂ _) := by
  simp only [Builder.limbs, zero_eq, affAdd_eq, const_eq, pure_bind]
  refine sim_foldlM (fun s _ ↦ ?_) _ _
  exact Sim.bind (read_sim x s.2 _ _) fun _ ↦ sim_pure _ _

end Sim

/-- `bus` gives one value in every monad, also when the layout's root changes. -/
theorem bus_same {m₁ m₂ : Type → Type} [Monad m₁] [LawfulMonad m₁] [Monad m₂] [LawfulMonad m₂]
    (layout : Layout) (x : Spec.Bytes) (ports : List E) (draws : Draws E) :
    ∃ b : Bus E, (bus layout ports draws : Spec.Transcript.ChannelM m₁ (Bus E)) = pure b ∧
      (bus { layout with fixed := x } ports draws : Spec.Transcript.ChannelM m₂ (Bus E)) = pure b := by
  suffices h : Sim id (bus layout ports draws : ChannelM m₁ (Bus E))
      (bus { layout with fixed := x } ports draws : ChannelM m₂ (Bus E)) from h
  unfold bus
  simp only [const_eq, add_eq, mul_eq, zero_eq, one_eq, square_eq, pure_bind, digits_eq, powers_eq, ratio_eq,
    others_eq, affAdd_eq, Aff.scaled, List.mapM_pure, sumMap_pure, foldlM_pure']
  refine Sim.bind (sim_foldlM (f := Prod.map id (withFixed x)) (fun s _ ↦ ?_) _ _) fun r₁ ↦ ?_
  · exact Sim.bind (limbs_sim x s.2 _ _) fun _ ↦ sim_pure _ _
  refine Sim.bind (sim_foldlM (f := Prod.map id (withFixed x)) (fun s _ ↦ ?_) _ _) fun r₂ ↦ ?_
  · exact Sim.bind (read_sim x s.2 _ _) fun a ↦ Sim.bind (read_sim x a.2 _ _) fun a ↦
      Sim.bind (read_sim x a.2 _ _) fun _ ↦ sim_pure _ _
  refine Sim.bind (sim_foldlM (f := Prod.map id (withFixed x)) (fun s _ ↦ ?_) _ _) fun r₃ ↦ ?_
  · exact Sim.bind (read_sim x s.2 _ _) fun a ↦ Sim.bind (read_sim x a.2 _ _) fun _ ↦ sim_pure _ _
  refine Sim.bind (limbs_sim x r₃.2 _ _) fun r₄ ↦ ?_
  refine Sim.bind (sim_foldlM (f := Prod.map id (Prod.map id (withFixed x))) (fun s _ ↦ ?_) _ _) fun r₅ ↦ ?_
  · exact Sim.bind (limbs_sim x s.2.2 _ _) fun a ↦ Sim.bind (read_sim x a.2 _ _) fun a ↦
      Sim.bind (limbs_sim x a.2 _ _) fun a ↦ Sim.bind (limbs_sim x a.2 _ _) fun _ ↦ sim_pure _ _
  refine Sim.bind (limbs_sim x r₅.2.2 _ _) fun r₆ ↦ Sim.bind (read_sim x r₆.2 _ _) fun r₇ ↦ ?_
  refine Sim.bind (f := Prod.map id (withFixed x)) (Sim.bind (read_sim x r₇.2 _ _) fun a ↦
    Sim.bind (limbs_sim x a.2 _ _) fun a ↦ Sim.bind (limbs_sim x a.2 _ _) fun _ ↦ sim_pure _ _) fun r₈ ↦ ?_
  refine Sim.bind (limbs_sim x r₈.2 _ _) fun r₉ ↦ ?_
  refine Sim.bind (sim_foldlM (f := Prod.map id (withFixed x)) (fun s _ ↦ ?_) _ _) fun r₁₀ ↦ ?_
  · exact Sim.bind (pulls_sim x s.2 _ _) fun a ↦ Sim.bind (limbs_sim x a.2 _ _) fun _ ↦ sim_pure _ _
  refine Sim.bind (pulls_sim x r₁₀.2 _ _) fun r₁₁ ↦ ?_
  refine Sim.bind (f := Prod.map id (withFixed x)) (Sim.bind (read_sim x r₁₁.2 _ _) fun a ↦
    Sim.bind (limbs_sim x a.2 _ _) fun a ↦ Sim.bind (limbs_sim x a.2 _ _) fun _ ↦ sim_pure _ _) fun r₁₂ ↦ ?_
  refine Sim.bind (sim_foldlM (f := Prod.map id (withFixed x)) (fun s _ ↦ ?_) _ _) fun r₁₃ ↦ ?_
  · exact Sim.bind (limbs_sim x s.2 _ _) fun _ ↦ sim_pure _ _
  exact Sim.bind (limbs_sim x r₁₃.2 _ _) fun _ ↦ sim_pure _ _

/-- `Bus.combine` gives one value in every monad. -/
theorem combine_same {m₁ m₂ : Type → Type} [Monad m₁] [LawfulMonad m₁] [Monad m₂] [LawfulMonad m₂]
    (b : Bus E) (rb a : List E) (rho : E) (bytecode : Column) (point : List E) :
    ∃ r : Aff E × Bus E,
      (Bus.combine b rb a rho bytecode point : Spec.Transcript.ChannelM m₁ (Aff E × Bus E)) = pure r ∧
      (Bus.combine b rb a rho bytecode point : Spec.Transcript.ChannelM m₂ (Aff E × Bus E)) = pure r := by
  simp only [Bus.combine, eqKernel_eq, zero_eq, mul_eq, square_eq, affAdd_eq, ite_pure, pure_bind, foldlM_pure']
  exact ⟨_, rfl, rfl⟩

end Pi1.Proof.Knowledge

end
