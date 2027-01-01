module

public import VerifierCircuit.Proof.WalkStock

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

structure Synchronized (b : Builder) (t : Transcript) (q : VerifierProgramState) : Prop where
  allocated : Allocated b
  ready : Ready t b
  honest : Honest b
  proof : q.proof=t.cursor.proof
  live : t.cursor.exhausted=false
  sponge : ∀ w, Agrees w b → q.sponge=readSponge w t.sponge

structure ForwardPrefix (s : Builder) (t : Transcript) (b : Builder) (u : Transcript) : Prop where
  size : s.values.size≤b.values.size
  agrees : ∀ w, Agrees w b → Agrees w s
  bytes : ∃ xs, u.front.toList=t.front.toList ++ xs ∧
    ∀ w, Agrees w b → t.cursor.proof=frontBytes w xs ++ u.cursor.proof

theorem ForwardPrefix.trans {s b d : Builder} {t u v : Transcript} (a : ForwardPrefix s t b u)
    (c : ForwardPrefix b u d v) :
    ForwardPrefix s t d v := by
  obtain ⟨xs,hx,bx⟩ := a.bytes
  obtain ⟨ys,hy,by'⟩ := c.bytes
  refine ⟨a.size.trans c.size,fun w hw => a.agrees w (c.agrees w hw),xs++ys,by simp [hy,hx],?_⟩
  intro w hw
  rw [bx w (c.agrees w hw),by' w hw]
  simp [frontBytes]

theorem ForwardPrefix.same {s b : Builder} (e : Extends s b) (t : Transcript) : ForwardPrefix s t b t :=
  ⟨e.size,fun _ h => e.agrees h,[],by simp,fun _ _ => rfl⟩

theorem Extends.honest {s b : Builder} (e : Extends s b) (h : Honest s) : Honest b := by
  intro w hw
  have prior := h w (e.agrees hw)
  exact ⟨e.raw w hw prior.1,(e.copies w).mpr prior.2⟩

structure Forward {α β : Type} (s : Builder) (t : Transcript) (f : Walk α) (p : VerifierProgram β)
    (B : α → Builder → Prop) (R : (Word → UInt64) → α → β → Prop) : Prop where
  replay : ∀ {q q' y}, Synchronized s t q → stockRun p q=some (y,q') →
    ∃ a u b, (f.run t).run s=some ((a,u),
        b) ∧ ForwardPrefix s t b u ∧ Synchronized b u q' ∧ B a b ∧ ∀ w, Agrees w b → R w a y

theorem Forward.bind {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {p : VerifierProgram γ} {k : γ → VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {R : (Word → UInt64) → α → γ → Prop} {S : (Word → UInt64) → β → δ → Prop} (hf : Forward s t f p B R)
    (hg : ∀ a u b z, ForwardPrefix s t b u → B a b → (∀ w, Agrees w b → R w a z) → Forward b u (g a) (k z) C S) :
    Forward s t (f >>= g) (p >>= k) C S := by
  constructor
  intro q q' y sync run
  rw [stockRun_bind] at run
  obtain ⟨⟨z,mid⟩,left,right⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨a,u,b,first,pref,sync',ha,names⟩ := hf.replay sync left
  obtain ⟨v,tr,d,last,ext,sync'',hv,good⟩ := (hg a u b z pref ha names).replay sync' right
  refine ⟨v,tr,d,?_,pref.trans ext,sync'',hv,good⟩
  change ((f.run t).run s).bind _ = _
  rw [first]
  exact last

theorem Forward.pure {α β : Type} {s : Builder} {t : Transcript} (a : α) (y : β) {B : α → Builder → Prop}
    {R : (Word → UInt64) → α → β → Prop} (ha : B a s) (h : ∀ w, Agrees w s → R w a y) : Forward s t (pure a)
    (Pure.pure y) B R := by
  constructor
  intro q q' z sync run
  cases run
  exact ⟨a,t,s,rfl,⟨le_rfl,fun _ => id,[],by simp,fun _ _ => rfl⟩,sync,ha,h⟩

theorem Forward.lift {α β : Type} {s : Builder} {t : Transcript} (f : Build α) (y : β) {B : α → Builder → Prop}
    {R : (Word → UInt64) → α → β → Prop} (recd : Allocated s → Replay s f B)
    (read : ∀ w, BaseWords w → Agrees w s → Reads w f (fun a => R w a y)) : Forward s t (liftM f)
    (Pure.pure y) B R := by
  constructor
  intro q q' z sync run
  cases run
  obtain ⟨a,b,re,hb,e,ha⟩ := recd sync.allocated
  have honest := e.honest sync.honest
  refine ⟨a,t,b,?_,ForwardPrefix.same e t,⟨hb,sync.ready.lift e,honest,sync.proof,sync.live,
      fun w h => sync.sponge w (e.agrees h)⟩,ha,?_⟩
  · simp [re]
  intro w hw
  have base : BaseWords w := ⟨(hw 1 hb.base).trans hb.one,(hw 0 (by have := hb.base; omega)).trans hb.zero⟩
  exact ((read w base (e.agrees hw)).read re (honest w hw).1).2

end VerifierCircuit.Proof
