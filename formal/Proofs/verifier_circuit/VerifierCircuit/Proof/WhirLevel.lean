module

public import Mathlib.Algebra.CharP.Two
public import VerifierCircuit.Proof.WhirRun
public import Spec.Verifier.Whir
public import Spec.VerifierCircuit.Whir
public import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WhirAlgebra
public import VerifierCircuit.Proof.WhirFold
public import VerifierCircuit.Proof.BusTablePhase
import Mathlib.Tactic.Ring

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem Checked.reads {α : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} (h : Checked s f B P) :
    Checked s f B (fun w a => P w a ∧ ∀ Q, Reads w f Q → Q a) := by
  constructor
  intro a t he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.check he
  exact ⟨h₁, h₂, h₃, fun w base hw => ⟨(h₄ w base hw).1, (h₄ w base hw).2, fun Q hq => (hq.read he hw.1).2⟩⟩

theorem Checked.liftWalk {α : Type} {s : Builder} (t : Transcript) {f : Build α}
    {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (h : Checked s f B P) :
    Checked s ((liftM f : Walk α).run t) (fun r b => r.2 = t ∧ B r.1 b) (fun w r => P w r.1) := by
  change Checked s (f >>= fun a => Pure.pure (a, t)) _ _
  exact h.bind (fun a u hu _ ba => Checked.pure hu
    (B := fun (r : α × Transcript) b => r.2 = t ∧ B r.1 b)
    (P := fun _ (r : α × Transcript) => r.1 = a) ⟨rfl, ba⟩ (fun _ _ => rfl))
    (fun _ _ _ _ p q => q ▸ p)

theorem Checked.withRun {α : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} {Q : α → Builder → Prop} (h : Checked s f B P)
    (hq : ∀ a b, f.run s = some (a, b) → Q a b) : Checked s f (fun a b => B a b ∧ Q a b) P := by
  constructor
  intro a t he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.check he
  exact ⟨h₁, h₂, ⟨h₃, hq a t he⟩, h₄⟩

theorem length_extRow : ∀ l : List K, (extRow l).length = l.length / 3
  | _ :: _ :: _ :: rest => by simp [extRow, length_extRow rest]; omega
  | [] | [_] | [_, _] => by simp [extRow]

theorem rowLanes_lanes (i : Nat) (l : List K) :
    rowLanes i (l.map (·.lane)) = if i = 0 then l.reverse.map ofK else extRow l := by
  unfold rowLanes
  split <;> simp [List.map_reverse, Function.comp_def]

theorem powers_length (b : E) (n : Nat) : (LeanVM.Protocol.Verifier.powers b n).length = n := by
  suffices ∀ a, (powersFrom a b n).length = n from this 1
  induction n with
  | zero => intro; rfl
  | succ n ih => intro a; simp [powersFrom, ih]

theorem dot_map (G : List K → E) (qws : List E) (rows : List (List K)) :
    LeanVM.Protocol.Verifier.dot qws (rows.map G) = sumE (List.zipWith (fun r q => q * G r) rows qws) := by
  simp only [LeanVM.Protocol.Verifier.dot, sumE, List.zipWith_map_right]
  rw [List.zipWith_comm]

/-- A walk recording that holds keeps the facts `P` of its result and end transcript. -/
def Walked {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (B : α × Transcript → Builder → Prop)
    (P : (Word → UInt64) → α × Transcript → Prop) : Prop :=
  Checked s (f.run t) B P

theorem Walked.seq {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {B : α × Transcript → Builder → Prop} {C : β × Transcript → Builder → Prop}
    {P : (Word → UInt64) → α × Transcript → Prop} {R : (Word → UInt64) → β × Transcript → Prop}
    (hf : Walked s t f B P)
    (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → B (a, u) b →
      Walked b u (g a) C (fun w c => P w (a, u) → R w c)) : Walked s t (f >>= g) C R := by
  unfold Walked at *
  rw [StateT.run_bind]
  exact Checked.seq hf fun x b hb sb h => hg x.1 x.2 b hb sb h

theorem Walked.lift {α : Type} {s : Builder} (t : Transcript) {f : Build α}
    {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (h : Checked s f B P) :
    Walked s t (liftM f) (fun r b => r.2 = t ∧ B r.1 b) (fun w r => P w r.1) :=
  Checked.liftWalk t h

theorem Walked.pure {α : Type} {s : Builder} (hs : Allocated s) (t : Transcript) {a : α}
    {B : α × Transcript → Builder → Prop} {P : (Word → UInt64) → α × Transcript → Prop}
    (hb : B (a, t) s) (hp : ∀ w, BaseWords w → P w (a, t)) : Walked s t (Pure.pure a) B P :=
  Checked.pure hs hb hp

theorem Walked.imp {α : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {B B' : α × Transcript → Builder → Prop} {P P' : (Word → UInt64) → α × Transcript → Prop}
    (h : Walked s t f B P) (hb : ∀ a b, Allocated b → s.values.size ≤ b.values.size → B a b → B' a b)
    (hp : ∀ w a, BaseWords w → P w a → P' w a) : Walked s t f B' P' :=
  Checked.imp h hb hp

end VerifierCircuit.Proof
