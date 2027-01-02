module

public import VerifierCircuit.Proof.BusBalanceBounds

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A checked walk at one assignment. Allocation and backward satisfaction hold on every
recording. The value and the stock run may depend on an input relation established upstream. -/
structure CheckedAt {α β : Type} (w : Word → UInt64) (s : Builder) (t : Transcript) (f : Walk α)
    (p : VerifierProgram β) (v : α → β) (bound : α → Builder → Prop) (pre : Prop) (post : α → Prop) : Prop where
  check : ∀ {a u b}, (f.run t).run s = some ((a,u),b) →
    Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ bound a b ∧
    (Holds w b → Holds w s ∧ (pre → post a ∧ FrontRun w t u p (v a)))

theorem CheckedWalk.atAssignment {α β : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {p : (Word → UInt64) → VerifierProgram β} {v : (Word → UInt64) → α → β} {B : α → Builder → Prop}
    (hf : CheckedWalk s t f p v B) (w : Word → UInt64) (h : BaseWords w) (pre : Prop) :
    CheckedAt w s t f (p w) (v w) B pre (fun _ => True) := by
  constructor
  intro a u b he
  obtain ⟨hb,sz,hu,ha,law⟩ := hf.check he
  refine ⟨hb,sz,hu,ha,?_⟩
  intro holds
  obtain ⟨back,run⟩ := law w h holds
  exact ⟨back,fun _ => ⟨trivial,run⟩⟩

theorem CheckedAt.bind {α β γ δ : Type} {s : Builder} {t : Transcript} {w : Word → UInt64}
    {f : Walk α} {g : α → Walk β} {p : VerifierProgram γ} {k : γ → VerifierProgram δ}
    {v : α → γ} {out : β → δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {pre : Prop} {mid : α → Prop} {post : β → Prop} (hf : CheckedAt w s t f p v B pre mid)
    (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → B a b →
      CheckedAt w b u (g a) (k (v a)) out C (pre ∧ mid a) post) :
    CheckedAt w s t (f >>= g) (p >>= k) out C pre post := by
  constructor
  intro y z d he
  change ((f.run t).run s).bind _ = _ at he
  obtain ⟨⟨⟨a,u⟩,b⟩,ha,hy⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨hb,sb,hu,hB,law₁⟩ := hf.check ha
  obtain ⟨hd,bd,hz,hC,law₂⟩ := (hg a u b hb sb hu hB).check hy
  refine ⟨hd,sb.trans bd,hz,hC,?_⟩
  intro sat
  obtain ⟨sat',last⟩ := law₂ sat
  obtain ⟨back,first⟩ := law₁ sat'
  refine ⟨back,?_⟩
  intro pre'
  obtain ⟨middle,left⟩ := first pre'
  obtain ⟨p',right⟩ := last ⟨pre',middle⟩
  exact ⟨p',left.bind right⟩

theorem CheckedAt.plainBind {α β γ δ : Type} {s : Builder} {t : Transcript} {w : Word → UInt64}
    {f : Walk α} {g : α → Walk β} {p : VerifierProgram γ} {k : γ → VerifierProgram δ}
    {v : α → γ} {out : β → δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {pre : Prop} {post : β → Prop} (hf : CheckedAt w s t f p v B pre (fun _ => True))
    (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → B a b →
      CheckedAt w b u (g a) (k (v a)) out C pre post) :
    CheckedAt w s t (f >>= g) (p >>= k) out C pre post := by
  apply hf.bind
  intro a u b hb sb hu ha
  simpa only [and_true] using hg a u b hb sb hu ha

theorem CheckedAt.lift {α β : Type} {s : Builder} {t : Transcript} {w : Word → UInt64}
    {f : Build α} {B : α → Builder → Prop} {pre : Prop} {post : α → Prop} {v : α → β} {b : β}
    (ht : Ready t s) (hf : PartialReplay s f B) (raw : RawAction w f)
    (read : pre → Reads w f (fun a => post a ∧ v a = b)) :
    CheckedAt w s t (liftM f) (pure b) v B pre post := by
  constructor
  intro a u d run
  change (f.run s).bind (fun (x,b) => some ((x,t),b)) = _ at run
  obtain ⟨⟨x,e⟩,he,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  obtain ⟨hd,sd,ha⟩ := hf.run he
  refine ⟨hd,sd.size,ht.lift sd,ha,?_⟩
  intro sat
  refine ⟨⟨(raw.read he sat.1).1,(sd.copies w).mp sat.2⟩,?_⟩
  intro ok
  obtain ⟨pv,e⟩ := ((read ok).read he sat.1).2
  exact ⟨pv,e ▸ FrontRun.pure w t b⟩

theorem CheckedAt.value {α β : Type} {s : Builder} {t : Transcript} {w : Word → UInt64}
    {f : Build α} {B : α → Builder → Prop} {pre : Prop} {v : α → β} {b : β}
    (ht : Ready t s) (hf : PartialReplay s f B) (raw : RawAction w f) (read : pre → Reads w f (fun a => v a = b)) :
    CheckedAt w s t (liftM f) (pure b) v B pre (fun _ => True) :=
  CheckedAt.lift ht hf raw (fun ok => (read ok).imp (fun _ e => ⟨trivial,e⟩))

theorem CheckedAt.letValue {α β γ δ : Type} {s : Builder} {t : Transcript} {w : Word → UInt64}
    {f : Walk α} {g : α → Walk β} {v : α → γ} {out : β → δ} {x : γ} {pre : Prop} {post : β → Prop}
    {B : α → Builder → Prop} {C : β → Builder → Prop} (k : γ → VerifierProgram δ)
    (hf : CheckedAt w s t f (pure x) v B pre (fun _ => True))
    (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → B a b →
        CheckedAt w b u (g a) (k (v a)) out C pre post) :
    CheckedAt w s t (f >>= g) (k x) out C pre post := hf.plainBind hg

end VerifierCircuit.Proof
