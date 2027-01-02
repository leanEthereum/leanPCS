module

public import VerifierCircuit.Proof.FinishInputWalk
import VerifierCircuit.Proof.FinishFrontCoverage
import VerifierCircuit.Proof.FinishQueue

@[expose] public section
namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

/-- A held challenge came from arithmetic or a permanently referenced word. -/
def ComputedGround (s : Builder) (tr : Transcript) := ∀ v, tr.sponge.ground = some v → ComputedVal (fun _ => False) s v

private theorem duplexOutputs {s b : Builder} {p q : Sponge} (run : p.duplex.run s = some (q,b)) :
    ∀ i ∈ q.state.toList, CoveredWord b i := by
  simp only [Sponge.duplex,StateT.run_bind] at run
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,_⟩,perm,last⟩ := Option.bind_eq_some_iff.mp h
  cases last
  exact fun i m => keccak_covered perm i (List.mem_append_right _ m)

theorem sampled {s b : Builder} {t u : Transcript} {v : Val} (h : ComputedGround s t)
    (run : (Transcript.sample.run t).run s = some ((v,u),b)) :
    ComputedVal (fun _ => False) b v ∧ u.sponge.ground = none := by
  simp only [Transcript.sample,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,StateT.run_monadLift,
      pure_bind,bind_assoc] at run
  obtain ⟨⟨⟨c,p⟩,a⟩,sample,done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  cases grd : t.sponge.ground with
  | some a =>
    simp only [Sponge.sample,grd] at sample
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := sample
    exact ⟨h _ grd,rfl⟩
  | none =>
    simp only [Sponge.sample,grd] at sample
    obtain ⟨⟨sp,q⟩,flush,more⟩ := Option.bind_eq_some_iff.mp sample
    obtain ⟨⟨c,e⟩,add,last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    exact ⟨computed_add_cells (a := Val.fromLimbs _) (b := Val.fromLimbs _) rfl rfl add,
        (duplex_pending flush).2.trans grd⟩

theorem computed_sample {s tr} (hs : ForestReady s) (h : ComputedGround s tr) :
    InputWalk s tr Transcript.sample (fun v u b => ComputedVal (fun _ => False) b v ∧ ComputedGround b u) :=
  InputWalk.quiet hs sample_ports Pins.Transcript.sample_quiet fun r =>
    let ⟨v,g⟩ := sampled h r; ⟨v,fun _ hit => by rw [g] at hit; contradiction⟩

theorem groundNonce {s b : Builder} {p q : Sponge} {v : Val} {j : Word}
    (run : (p.absorbNonce v).run s = some ((j,q),b)) :
    CoveredWord b j ∧ ∀ a, q.ground = some a → ComputedVal (fun _ => False) b a := by
  simp only [Sponge.absorbNonce,StateT.run_bind] at run
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨sp,c⟩,flush,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨cv,d⟩,challenge,last⟩ := Option.bind_eq_some_iff.mp h
  cases last
  have perm := duplexOutputs flush _ (show sp.state[3] ∈ sp.state.toList by simp)
  have g := (show KeepsPorts _ from challenge_ports sp).eq challenge
  refine ⟨g.covered perm,?_⟩
  rintro z ⟨⟩
  exact computed_add_cells (a := Val.fromLimbs _) (b := Val.fromLimbs _) rfl rfl challenge

end VerifierCircuit.Proof
