module

public import VerifierCircuit.Proof.WalkForwardSumcheck

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A transcript computation may sample challenges while leaving both byte-cursor fields and the serialized word list
intact. -/
def KeepsCursor {α : Type} (f : Walk α) : Prop := ∀ {s b : Builder} {t u : Transcript} {a},
  (f.run t).run s=some ((a,u),b) → u.cursor=t.cursor ∧ u.front=t.front

theorem KeepsCursor.pure {α : Type} (v : α) : KeepsCursor (pure v) := by intro _ _ _ _ _ e; cases e; exact ⟨rfl,rfl⟩

theorem KeepsCursor.lift {α : Type} (f : Build α) : KeepsCursor (liftM f : Walk α) := by
  intro s b t u a re
  cases e : f.run s with
  | none => simp [e] at re
  | some pair => obtain ⟨_,_⟩ := pair; simp [e] at re; obtain ⟨⟨_,rfl⟩,_⟩ := re; exact ⟨rfl,rfl⟩

theorem KeepsCursor.bind {α β : Type} {f : Walk α} {g : α → Walk β} (first : KeepsCursor f)
    (next : ∀ a, KeepsCursor (g a)) :
    KeepsCursor (f >>= g) := by
  intro s b t u a re
  change ((f.run t).run s).bind _ = _ at re
  obtain ⟨⟨⟨v,tr⟩,d⟩,left,right⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨c,h⟩ := first left
  obtain ⟨c',h'⟩ := next v right
  exact ⟨c'.trans c,h'.trans h⟩

theorem sample_keepsCursor : KeepsCursor Transcript.sample := by
  intro s b t u v re
  simp only [Transcript.sample,StateT.run_bind,StateT.run_pure,StateT.run_get,StateT.run_set,StateT.run_monadLift,
      pure_bind,bind_assoc] at re
  change ((t.sponge.sample.run s).bind _) = _ at re
  obtain ⟨⟨⟨_,_⟩,_⟩,_,same⟩ := Option.bind_eq_some_iff.mp re
  cases same; exact ⟨rfl,rfl⟩

theorem samples_keepsCursor (n : Nat) : KeepsCursor (Transcript.samples n) := by
  induction n with
  | zero => apply KeepsCursor.pure
  | succ n ih =>
    simp only [Transcript.samples,List.range_succ_eq_map,List.mapM_cons,List.mapM_map]
    exact sample_keepsCursor.bind (fun _ => ih.bind (fun _ => KeepsCursor.pure _))

/-- For computations with no input bytes, total honest allocation and the existing stock comparison suffice in the
reverse direction. -/
theorem Forward.ofCursor {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (quiet : KeepsCursor f)
    (record : ∀ {q q' y}, Synchronized s t q → stockRun p q=some (y,q') → Stage s t f B)
    (rel : ∀ w, BaseWords w → Agrees w s → WalkRel w f p (R w)) : Forward s t f p B R := by
  constructor
  intro q q' y sync actual
  obtain ⟨⟨a,u⟩,b,re,hb,e,ready,bound⟩ := record sync actual
  obtain ⟨cur,front⟩ := quiet re
  have hon := e.honest sync.honest
  have eq (w : Word →
      UInt64) (hw : Agrees w b) : R w a y ∧ q'.sponge=readSponge w u.sponge ∧ q'.proof=u.cursor.proof := by
    let base : BaseWords w := ⟨(hw 1 hb.base).trans hb.one,(hw 0 (by have := hb.base; omega)).trans hb.zero⟩
    obtain ⟨_,v,⟨xs,sc,app,go⟩,hv⟩ := (rel w base (e.agrees hw) t).read re (hon w hw).1
    have nil : xs=[] := by simpa [front] using app.symm
    subst xs
    have read := go q.proof q.roots q.read
    have input : stockState w t (frontBytes w [] ++ q.proof) q.roots q.read=q := by
      have sp := sync.sponge w (e.agrees hw)
      cases q; simp [stockState,frontBytes,← sp]
    rw [input,actual] at read
    obtain ⟨rfl,state⟩ := Prod.mk.inj (Option.some.inj read)
    exact ⟨hv,congrArg VerifierProgramState.sponge state,cur ▸ (congrArg VerifierProgramState.proof state).trans
        sync.proof⟩
  refine ⟨a,u,b,re,⟨e.size,fun _ h => e.agrees h,[],by simp [front],fun _ _ => by simp [cur,frontBytes]⟩,
    ⟨hb,ready,hon,(eq (hints b) (fun _ _ => rfl)).2.2,cur ▸ sync.live,fun w hw => (eq w hw).2.1⟩,bound,
        fun w hw => (eq w hw).1⟩

end VerifierCircuit.Proof
