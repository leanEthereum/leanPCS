module

public import VerifierCircuit.Proof.RingSwitch

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem walkMapM_length {α β : Type} (f : α → Walk β) (xs : List α) (s : Builder) (t : Transcript)
    {ys : List β} {u : Transcript} {b : Builder} (run : ((xs.mapM f).run t).run s = some ((ys,u),b)) :
    ys.length = xs.length := by
  induction xs generalizing s t ys u b with
  | nil => simpa [List.mapM_nil,StateT.run_pure] using congrArg (Option.map (fun p => p.1.1.length)) run.symm
  | cons x xs ih =>
    simp only [List.mapM_cons,StateT.run_bind,Option.bind_eq_bind] at run
    cases e : ((f x).run t).run s with
    | none => simp [e] at run
    | some p =>
      rcases p with ⟨⟨a,v⟩,c⟩
      cases d : ((xs.mapM f).run v).run c with
      | none => simp [e,d] at run
      | some p =>
        rcases p with ⟨⟨as,q⟩,k⟩
        simp [e,d] at run
        obtain ⟨⟨rfl,_⟩,_⟩ := run
        simp [ih c v d]

theorem WalkReads.bindRel_of_run {α β γ δ : Type} {w : Word → UInt64} {f : Walk α} {g : α → Walk β}
    {p : VerifierProgram γ} {k : γ → VerifierProgram δ} {v : α → γ} {R : β → δ → Prop}
    {P : α → Prop} (hf : WalkReads w f p v)
    (valid : ∀ t s a u b, (f.run t).run s = some ((a,u),b) → P a)
    (hg : ∀ a, P a → WalkRel w (g a) (k (v a)) R) :
    WalkRel w (f >>= g) (p >>= k) R := by
  intro t
  constructor
  intro s bv c run raw
  simp only [StateT.run_bind] at run
  cases e : (f.run t).run s with
  | none => simp [e] at run
  | some au =>
    rcases au with ⟨⟨a,u⟩,b⟩
    simp [e] at run
    obtain ⟨hb,y,hy,rel⟩ := (hg a (valid t s a u b e) u).read run raw
    obtain ⟨hs,hx⟩ := (hf t).read e hb
    exact ⟨hs,y,hx.bind hy,rel⟩

def RingReads (w : Word → UInt64) (v : Val × Weight) (b : E × (List E → E)) :=
  eval w v.1 = b.1 ∧ WeightReads w v.2 b.2

theorem ringSwitch_stock (w : Word → UInt64) (h : BaseWords w) (pt s : List Val) :
    WalkRel w (ringSwitch pt s) (LeanVM.Protocol.Verifier.ringSwitch (pt.map (eval w)) (s.map (eval w))) (RingReads w)
        := by
  apply (samples_stock w h 16).bindRel_of_run (P := fun xs => xs.length = 16)
  · intro t b xs u c run
    simpa using walkMapM_length (fun _ => Transcript.sample) (List.range 16) b t run
  intro xs len
  let f := xs.take 8
  let g := xs.drop 8
  have hf : f.length = LeanVM.Protocol.Verifier.ringMapWidth := by simp [f,len,LeanVM.Protocol.Verifier.ringMapWidth]
  let vf := f.map (eval w)
  let vg := g.map (eval w)
  let target := LeanVM.Protocol.Verifier.ringTarget (s.map (eval w)) vf vg
  let weight := LeanVM.Protocol.Verifier.ringWeight (pt.map (eval w))
  simp only [List.splitAt_eq,← List.map_take,← List.map_drop,LeanVM.Protocol.Verifier.ringMapWidth]
  change WalkRel w (do let cs ← liftM (ringCoefficients f g); let v ← liftM (ringTarget s f g)
                       pure (v,fun x => ringWeight pt x cs))
    (Pure.pure (target,fun x => weight x (LeanVM.Protocol.Verifier.ringCoefficients vf vg))) _
  apply (WalkReads.lift (ringCoefficients_reads w h f g)).bindRel
    (k := fun cs => pure (target,fun x => weight x cs))
  intro cs
  apply (WalkReads.lift (ringTarget_reads w h s f g hf)).bindRel
    (k := fun v => pure (v,fun x => weight x (cs.map (eval w))))
  intro v
  exact WalkRel.ret ⟨rfl,fun x => ringWeight_reads w h pt x cs⟩

end VerifierCircuit.Proof
