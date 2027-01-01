module

public import VerifierCircuit.Proof.FinishAssert
public import VerifierCircuit.Proof.WalkReplay
public import VerifierCircuit.Proof.WalkSumcheck

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem valBound_grow {v : Val} {s b : Builder} (h : ValBound v s) (size : s.values.size ≤ b.values.size) :
    ValBound v b := fun d hd i hi => Nat.lt_of_lt_of_le (h d hd i hi) size

theorem listBound_grow {xs : List Val} {s b : Builder} (h : ListBound xs s) (size : s.values.size ≤ b.values.size) :
    ListBound xs b := fun x hx => valBound_grow (h x hx) size

theorem Ready.grow {t : Transcript} {s b : Builder} (h : Ready t s) (size : s.values.size ≤ b.values.size) :
    Ready t b := ⟨⟨fun i hi => Nat.lt_of_lt_of_le (h.1.state i hi) size,
      fun p hp => valBound_grow (h.1.pending p hp) size,fun x hx => valBound_grow (h.1.ground x hx) size⟩,h.2⟩

/-- A recording may introduce copy equalities. Its output wires are allocated even before
    selecting an assignment, and each satisfying assignment runs the stock program. -/
structure CheckedWalk {α β : Type} (s : Builder) (t : Transcript) (f : Walk α)
    (stock : (Word → UInt64) → VerifierProgram β) (value : (Word → UInt64) → α → β)
    (bound : α → Builder → Prop) : Prop where
  check : ∀ {a u b}, (f.run t).run s = some ((a,u),b) →
    Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ bound a b ∧
      ∀ w, BaseWords w → Holds w b → Holds w s ∧ FrontRun w t u (stock w) (value w a)

theorem CheckedWalk.ofStage {α β : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {p : (Word → UInt64) → VerifierProgram β} {v : (Word → UInt64) → α → β} {P : α → Builder → Prop}
    (alloc : Stage s t f P) (stock : ∀ w, BaseWords w → WalkReads w f (p w) (v w)) :
    CheckedWalk s t f p v P := by
  obtain ⟨⟨a,u⟩,b,h,hb,e,hu,hp⟩ := alloc
  constructor
  intro x z q he
  rw [h] at he
  cases he
  refine ⟨hb,e.size,hu,hp,?_⟩
  intro w base hw
  obtain ⟨raw,correct⟩ := (stock w base t).read h hw.1
  exact ⟨⟨raw,(e.copies w).mp hw.2⟩,correct⟩

theorem CheckedWalk.ret {α β : Type} {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    {a : α} {v : (Word → UInt64) → α → β} {b : (Word → UInt64) → β} {P : α → Builder → Prop}
    (val : ∀ w, v w a = b w) (bound : P a s) :
    CheckedWalk s t (pure a) (fun w => pure (b w)) v P :=
  ofStage (Stage.pure hs ht bound) (fun w _ => WalkReads.ret (val w))

theorem CheckedWalk.bind {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {p : (Word → UInt64) → VerifierProgram γ} {k : (Word → UInt64) → γ → VerifierProgram δ}
    {v : (Word → UInt64) → α → γ} {out : (Word → UInt64) → β → δ} {P : α → Builder → Prop} {Q : β → Builder → Prop}
    (hf : CheckedWalk s t f p v P) (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size →
      Ready u b → P a b → CheckedWalk b u (g a) (fun w => k w (v w a)) out Q) :
    CheckedWalk s t (f >>= g) (fun w => p w >>= k w) out Q := by
  constructor
  intro y z q he
  change ((f.run t).run s).bind (fun p => ((g p.1.1).run p.1.2).run p.2) = _ at he
  rw [Option.bind_eq_some_iff] at he
  obtain ⟨⟨⟨x,u⟩,b⟩,h₁,h₂⟩ := he
  obtain ⟨hb,size,hu,hx,match₁⟩ := hf.check h₁
  obtain ⟨hq,size',hz,hy,match₂⟩ := (hg x u b hb size hu hx).check h₂
  refine ⟨hq,size.trans size',hz,hy,?_⟩
  intro w base hw
  obtain ⟨hwb,r₂⟩ := match₂ w base hw
  obtain ⟨hws,r₁⟩ := match₁ w base hwb
  exact ⟨hws,r₁.bind r₂⟩

theorem CheckedWalk.liftValue {α β : Type} {s : Builder} {t : Transcript} {f : Build α}
    {v : (Word → UInt64) → α → β} {b : (Word → UInt64) → β} {P : α → Builder → Prop} (ht : Ready t s)
    (alloc : Replay s f P) (read : ∀ w, BaseWords w → Reads w f (fun a => v w a = b w)) :
    CheckedWalk s t (liftM f) (fun w => Pure.pure (b w)) v P :=
  ofStage (Stage.liftBuild ht alloc) (fun w h => WalkReads.lift (read w h))

theorem assertEq_stock {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    CheckedWalk s t (liftM (a.assertEq b)) (fun w => VerifierProgram.require (eval w a = eval w b))
      (fun _ _ => ()) (fun _ _ => True) := by
  constructor
  intro x u q he
  cases x
  simp only [StateT.run_monadLift,StateT.run_bind,StateT.run_pure] at he
  cases heq : (a.assertEq b).run s with
  | none => simp [heq] at he
  | some z =>
    obtain ⟨⟨⟩,v⟩ := z
    simp [heq] at he
    obtain ⟨rfl,rfl⟩ := he
    have law := assertEq_spec hs a b ha hb
    rw [heq] at law
    refine ⟨law.allocated,law.size,Ready.grow ht law.size,True.intro,?_⟩
    intro w base hw
    obtain ⟨hw',eq⟩ := assertEq_reads hs ha hb heq base.oneExt hw
    refine ⟨hw',?_⟩
    simp only [VerifierProgram.require,ite_eq_left eq]
    exact FrontRun.pure w t ()

end VerifierCircuit.Proof
