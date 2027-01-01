module

public import VerifierCircuit.Proof.FinishCap
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.ComposeTopology

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

structure WalkPair {α β : Type} (f : Walk α) (g : Walk β) (R : α → β → Prop) : Prop where
  run {x y : Transcript} : SameTranscript x y → SameRuns (f.run x) (g.run y)
    (fun a b => R a.1 b.1 ∧ SameTranscript a.2 b.2)

theorem WalkPair.pure {α β : Type} {a : α} {b : β} {R : α → β → Prop} (h : R a b) :
    WalkPair (pure a) (pure b) R := by
  constructor; intro _ _ st
  apply Mirrors.sameRuns; exact .pure ⟨h,st⟩

theorem WalkPair.lift {α β : Type} {f : Build α} {g : Build β} {R : α → β → Prop} (h : Mirrors f g R) :
    WalkPair (liftM f) (liftM g) R := by
  constructor; intro x y st
  change SameRuns (f >>= fun a => Pure.pure (a,x)) (g >>= fun a => Pure.pure (a,y)) _
  apply SameRuns.bind h.sameRuns; intro _ _ ab
  apply Mirrors.sameRuns; exact .pure ⟨ab,st⟩

theorem WalkPair.bind {α β γ δ : Type} {f : Walk α} {g : Walk β} {k : α → Walk γ} {j : β → Walk δ}
    {R : α → β → Prop} {Q : γ → δ → Prop} (h : WalkPair f g R)
    (cont : ∀ a b, R a b → WalkPair (k a) (j b) Q) : WalkPair (f >>= k) (g >>= j) Q := by
  constructor; intro x y st; simp only [StateT.run_bind]
  apply SameRuns.bind (h.run st)
  rintro ⟨a,t⟩ ⟨b,u⟩ ⟨r,tu⟩; exact (cont a b r).run tu

inductive StepPair {α β : Type} (R : α → β → Prop) : ForInStep α → ForInStep β → Prop
  | yield {a b} (h : R a b) : StepPair R (.yield a) (.yield b)
  | done {a b} (h : R a b) : StepPair R (.done a) (.done b)

end VerifierCircuit.Proof
