module

public import VerifierCircuit.Proof.WalkForwardQuiet

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Given an existing recording, an accepting stock run makes that recording honest. Fixed topology supplies such
recordings across changes to the hints. -/
structure ForwardOn {α β : Type} (s : Builder) (t : Transcript) (f : Walk α) (p : VerifierProgram β)
    (B : α → Builder → Prop) (R : (Word → UInt64) → α → β → Prop) : Prop where
  replay : ∀ {a u b}, (f.run t).run s=some ((a,u),b) → ∀ {q q' y}, Synchronized s t q → stockRun p q=some (y,q') →
    ForwardPrefix s t b u ∧ Synchronized b u q' ∧ B a b ∧ ∀ w, Agrees w b → R w a y

theorem Forward.onRecording {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop}
    (hf : Forward s t f p B R) : ForwardOn s t f p B R := by
  constructor
  intro a u b rec q q' y sync run
  obtain ⟨v,tr,d,re,rest⟩ := hf.replay sync run
  rw [rec] at re; cases re; exact rest

theorem ForwardOn.bind {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {p : VerifierProgram γ} {k : γ → VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {R : (Word → UInt64) → α → γ → Prop} {S : (Word → UInt64) → β → δ → Prop} (hf : ForwardOn s t f p B R)
    (hg : ∀ a u b z, ForwardPrefix s t b u → B a b → (∀ w, Agrees w b → R w a z) → ForwardOn b u (g a) (k z) C S) :
    ForwardOn s t (f >>= g) (p >>= k) C S := by
  constructor
  intro v tr d rec q q' y sync run
  change ((f.run t).run s).bind _ = _ at rec
  obtain ⟨⟨⟨a,u⟩,b⟩,first,last⟩ := Option.bind_eq_some_iff.mp rec
  rw [stockRun_bind] at run
  obtain ⟨⟨z,mid⟩,left,right⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨pre,sync',ha,eq⟩ := hf.replay first sync left
  obtain ⟨suf,out,hv,hy⟩ := (hg a u b z pre ha eq).replay last sync' right
  exact ⟨pre.trans suf,out,hv,hy⟩

theorem ForwardOn.lift {α β : Type} {s : Builder} {t : Transcript} (f : Build α) (y : β) {B : α → Builder → Prop}
    {R : (Word → UInt64) → α → β → Prop} (recd : Allocated s → PartialReplay s f B)
    (read : ∀ w, BaseWords w → Agrees w s → Reads w f (fun a => R w a y)) : ForwardOn s t (liftM f)
    (Pure.pure y) B R := by
  constructor
  intro a u b rec q q' z sync run
  cases run
  cases step : f.run s with
  | none => simp [step] at rec
  | some pair =>
    obtain ⟨v,d⟩ := pair
    simp [step] at rec
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := rec
    obtain ⟨hb,e,ha⟩ := (recd sync.allocated).run step
    have hon := e.honest sync.honest
    refine ⟨ForwardPrefix.same e t,⟨hb,sync.ready.lift e,hon,sync.proof,sync.live,
        fun w h => sync.sponge w (e.agrees h)⟩,ha,?_⟩
    intro w hw
    let base : BaseWords w := ⟨(hw 1 hb.base).trans hb.one,(hw 0 (by have := hb.base; omega)).trans hb.zero⟩
    exact ((read w base (e.agrees hw)).read step (hon w hw).1).2

theorem ForwardOn.recordValue {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {z : γ} {p : VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {value : (Word → UInt64) → α → γ} {R : (Word → UInt64) → β → δ → Prop}
    (hf : ForwardOn s t (liftM f) (Pure.pure z) B (fun w a y => value w a=y))
    (hg : ∀ a u b, ForwardPrefix s t b u → B a b → NamedValue b value a z → ForwardOn b u (g a) p C R) :
    ForwardOn s t (liftM f >>= g) p C R := by
  constructor
  intro v tr d rec q q' y sync run
  change ((((liftM f : Walk α).run t).run s).bind _) = _ at rec
  obtain ⟨⟨⟨a,u⟩,b⟩,first,last⟩ := Option.bind_eq_some_iff.mp rec
  obtain ⟨pre,mid,ha,names⟩ := hf.replay first (q' := q) sync rfl
  obtain ⟨suf,out,hv,eq⟩ := (hg a u b pre ha names).replay last mid run
  exact ⟨pre.trans suf,out,hv,eq⟩

end VerifierCircuit.Proof
