module

public import VerifierCircuit.Proof.WalkForwardSumcheck

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem Forward.test {s : Builder} {t : Transcript} (f : Build Unit) (P : Prop) [Decidable P]
    (step : Allocated s → Honest s → P → ∃ b, f.run s=some ((),b) ∧ Allocated b ∧ Honest b ∧
      s.values.size≤b.values.size ∧ ∀ w, Agrees w b → Agrees w s) :
    Forward s t (liftM f) (VerifierProgram.require P) (fun _ _ => True) (fun _ _ _ => True) := by
  constructor
  rintro q q' ⟨⟩ sync run
  by_cases h : P
  · simp only [VerifierProgram.require,ite_eq_left h] at run
    cases run
    obtain ⟨b,re,ab,hon,sz,old⟩ := step sync.allocated sync.honest h
    refine ⟨(),t,b,by simp [re],⟨sz,old,[],by simp,fun _ _ => rfl⟩,
      ⟨ab,sync.ready.grow sz,hon,sync.proof,sync.live,fun w hw => sync.sponge w (old w hw)⟩,trivial,fun _ _ => trivial⟩
  · simp only [VerifierProgram.require,ite_eq_right h] at run
    contradiction

theorem assertEq_forward {s : Builder} (t : Transcript) {a b : Val} {x y : E} (ha : ValBound a s)
    (hb : ValBound b s) (ea : NamedValue s eval a x) (eb : NamedValue s eval b y) :
    Forward s t (liftM (a.assertEq b)) (VerifierProgram.require (x=y)) (fun _ _ => True) (fun _ _ _ => True) := by
  apply Forward.test
  intro hs hon eq
  have right (w : Word → UInt64) (hw : Agrees w s) : eval w a=eval w b := (ea w hw).trans (eq.trans (eb w hw).symm)
  obtain ⟨d,re,law⟩ := assertEq_replay hs ha hb (right _ (fun _ _ => rfl))
  refine ⟨d,re,law.allocated,?_,law.size,fun _ hw => law.checks.agrees hw⟩
  intro w hw
  have prior := hon w (law.checks.agrees hw)
  have raw := law.raw_write w hw prior.1
  have base : Base w := base_reads law.allocated hw
  exact ⟨raw,(law.copies w base.fields.1 raw).mpr ⟨prior.2,right w (law.checks.agrees hw)⟩⟩

theorem assertNonzero_forward {s : Builder} (t : Transcript) {a : Val} {x : E} (ha : ValBound a s)
    (ea : NamedValue s eval a x) :
    Forward s t (liftM a.assertNonzero) (VerifierProgram.require (x≠0)) (fun _ _ => True) (fun _ _ _ => True) := by
  apply Forward.test
  intro hs hon nz
  have ok : eval (hints s) a≠0 := fun h => nz ((ea _ (fun _ _ => rfl)).symm.trans h)
  obtain ⟨b,re,ab,law⟩ := assertNonzero_replay hs ha (fun w hw => (hon w hw).1) ok
  let k := (eval (hints s) a)⁻¹
  obtain ⟨inv,d,vi,ad,sd,bi,_⟩ := val_free_replay hs k
  obtain ⟨v,e,prod,ae,de,bv⟩ := mul_replay ad a inv (ha.lift sd) bi
  have last : (v.assertEq (.constant 1)).run e=some ((),b) := by
    simp only [Val.assertNonzero,Val.value,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at re
    change (do let (i,d) ← (Val.free k).run s; let (v,e) ← (a.mul i).run d; (v.assertEq (.constant 1)).run e)=_ at re
    simpa [vi,prod] using re
  have check := assertEq_spec ae v (.constant 1) bv (fun _ h => by cases h)
  rw [last] at check
  have old {w : Word → UInt64} (hw : Agrees w b) := sd.agrees (de.agrees (check.checks.agrees hw))
  exact ⟨b,re,ab,fun w hw => law w hw (hon w (old hw)),(sd.size.trans de.size).trans check.size,fun _ => old⟩

theorem Forward.strengthen {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B C : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (hf : Forward s t f p B R)
    (bound : ∀ a u b, (f.run t).run s=some ((a,u),b) → B a b → C a b) : Forward s t f p C R := by
  constructor
  intro q q' y sync run
  obtain ⟨a,u,b,re,pre,ok,h,names⟩ := hf.replay sync run
  exact ⟨a,u,b,re,pre,ok,bound a u b re h,names⟩

theorem scalarList_forward (s : Builder) (t : Transcript) (n : Nat) :
    Forward s t (Transcript.nextScalars n) (VerifierProgram.readScalars n) (fun vs b => ListBound vs b ∧ vs.length=n)
      (fun w a y => a.map (eval w)=y) :=
  (nextScalars_forward s t
      n).strengthen fun _ _ _ re h =>
      ⟨h,by simpa using walkMapM_length (fun _ => Transcript.nextScalar) (List.range n) s t re⟩

theorem challengeList_forward (s : Builder) (t : Transcript) (n : Nat) :
    Forward s t (Transcript.samples n) (VerifierProgram.sampleChallenges n) (fun vs b => ListBound vs b ∧ vs.length=n)
      (fun w a y => a.map (eval w)=y) :=
  (samples_forward s t
      n).strengthen fun _ _ _ re h =>
      ⟨h,by simpa using walkMapM_length (fun _ => Transcript.sample) (List.range n) s t re⟩

end VerifierCircuit.Proof
