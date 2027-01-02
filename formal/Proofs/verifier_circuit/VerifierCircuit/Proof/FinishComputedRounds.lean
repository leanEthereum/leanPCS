module

public import VerifierCircuit.Proof.FinishComputedPolynomial
public import VerifierCircuit.Proof.FinishReadOrigins
import VerifierCircuit.Proof.FinishComputedTranscript
import VerifierCircuit.Proof.WhirRunsLevel

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

theorem polynomialHead (v : Val) {s b : Builder} {tr u : Transcript} {cs : List Val}
    (queue : QueueReady tr.sponge) (run : ((Transcript.sumcheckRoundPoly 3 v none).run tr).run s = some ((cs,u),b)) :
    BufferedStep s tr b u ∧ u.sponge.ground = none ∧ ∃ c, cs.head? = some c ∧ BufferedVal b u c := by
  unfold Transcript.sumcheckRoundPoly at run
  obtain ⟨c,ct,cb,r₁,rest⟩ := seqWalk (f := Transcript.nextScalar) run
  obtain ⟨xs,xt,xb,r₂,rest⟩ := seqWalk (f := Transcript.nextScalars _) rest
  have ⟨a,cv,clear⟩ := buffered_scalar queue r₁
  have ⟨d,_,dg⟩ := buffered_scalars _ a.queue r₂
  obtain ⟨sum,st,sb,rr,rest⟩ := seqWalk (f := liftM (xs.foldlM Val.add (.constant 0))) rest
  obtain ⟨c',ft,fb,ra,last⟩ := seqWalk (f := liftM (v.add sum)) rest
  cases last
  have lifted {α : Type} {b e : Builder} {t u : Transcript} {f : Build α} {x}
      (raw : (((liftM f : Walk α).run t).run b) = some ((x,u),e)) : f.run b = some (x,e) ∧ u = t := by
    change (f.run b).bind _ = _ at raw
    obtain ⟨⟨z,a⟩,rd,done⟩ := Option.bind_eq_some_iff.mp raw
    cases done; exact ⟨rd,rfl⟩
  obtain ⟨r₃,rfl⟩ := lifted rr
  obtain ⟨r₄,rfl⟩ := lifted ra
  have g := growthInvariant.trans ((show KeepsPorts _ from sum_ports xs).eq
      r₃) ((KeepsPorts.add (inv := growthInvariant) ..).eq r₄)
  have endStep := d.lift g
  exact ⟨a.trans endStep,dg clear,c,rfl,cv.step endStep⟩

theorem sampleZero {s b : Builder} {tr u : Transcript} {v : Val} (clear : tr.sponge.ground = none)
    (run : (Transcript.sample.run tr).run s = some ((v,u),b)) : v.offset = 0 := by
  simp only [Transcript.sample,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,StateT.run_monadLift,
      pure_bind,bind_assoc] at run
  obtain ⟨⟨⟨c,p⟩,a⟩,sample,done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  simp only [Sponge.sample,clear] at sample
  obtain ⟨⟨sp,q⟩,_,more⟩ := Option.bind_eq_some_iff.mp sample
  obtain ⟨⟨_,_⟩,challenge,last⟩ := Option.bind_eq_some_iff.mp more
  cases last; exact (challenge_zero _).run challenge

theorem cubicPorts (v : Val) : PortsKept (Transcript.sumcheckRoundPoly 3 v none) := by
  unfold Transcript.sumcheckRoundPoly
  apply PortActions.bind scalar_ports; intro c
  apply PortActions.bind (keepPorts_list (m := Walk) _ (fun _ => scalar_ports)); intro xs
  apply PortActions.bind (keepPorts_lift (sum_ports xs)); intro sum
  exact PortActions.bind (keepPorts_lift (keepPorts_add v sum)) (fun _ => PortActions.pure _)

end VerifierCircuit.Proof
