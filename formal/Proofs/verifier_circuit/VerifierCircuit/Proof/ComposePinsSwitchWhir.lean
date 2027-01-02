module

public import VerifierCircuit.Proof.ComposePinsSwitch
public import VerifierCircuit.Proof.ComposePinsWhirRead

/-! # The WHIR frame of a switched grind

`grindCheckIf` keeps each alone word alone and leaves a new held challenge, as `grindCheck_frame` gives it for
`grindCheck`.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

open Whir in
/-- The WHIR frame of `grindCheckIf`, as `grindCheck_frame` gives it for `grindCheck`. Each alone word stays alone and
a held challenge is new. -/
theorem grindCheckIf_frame {s₁ s : Builder} {tr : Transcript} (sel : Val) (n : Nat) (r : Reach [] s₁ s)
    (g : Ground s₁.parent.size tr) :
    WEnds s tr (Transcript.grindCheckIf sel n) (fun _ u t => Reach [] s₁ t ∧ Ground s₁.parent.size u) := by
  unfold Transcript.grindCheckIf
  split
  · exact grindCheck_frame n r g
  rename_i one
  refine WEnds.bind WEnds.guard fun _ u0 b0 ⟨_,e1,e2⟩ => ?_
  subst u0 b0
  refine WEnds.bind (next_frame r.state) fun nonce u1 b1 ⟨q1,_,_,_,_⟩ => ?_
  have r1 := reach_quiet r q1
  refine WEnds.bind WEnds.get fun x u t ⟨e1,e2,e3⟩ => ?_
  subst x u t
  refine WEnds.bind (WEnds.liftE (absorbNonce_frame _ nonce r1.state)) fun ⟨w,sp⟩ u2 b2 ⟨_,q2,mw,gw⟩ => ?_
  have r2 := reach_quiet r1 q2
  refine WEnds.bind (WEnds.set _) fun _ u3 b3 ⟨e1,e2⟩ => ?_
  subst u3 b3
  have ground : Ground s₁.parent.size { u1 with sponge := sp } := fun c hc => (gw c hc).mono r1.size
  refine WEnds.bind (P := fun _ u t => u = { u1 with sponge := sp } ∧ Reach [] s₁ t)
    (WEnds.lift ⟨fun {bs t} h => ⟨rfl,?_⟩⟩) fun bs u4 b4 ⟨e4,r4⟩ => ?_
  · refine reach_chain r2 (bits_reach h r2.state (List.mem_singleton.mpr rfl)).1 fun w' m => ?_
    rw [List.mem_singleton.mp m]
    exact mw.fine r1
  subst e4
  refine WEnds.bind (WEnds.loop _ _ _ (fun _ _ u t => u = { u1 with sponge := sp } ∧ Reach [] s₁ t) ⟨rfl,r4⟩
    fun pre x rest b u q _ ⟨eu,rq⟩ => ?_) fun _ u t ⟨eu,rt⟩ => WEnds.pure ⟨rt,eu ▸ ground⟩
  subst eu
  refine WEnds.bind (WEnds.lift (P := fun _ u t => u = { u1 with sponge := sp } ∧ Reach [] s₁ t)
    ⟨fun {_ t} h => ⟨rfl,rq.trans (assertEqIf_guarded (fun h => one (.inl h)) x _ h rq.state)⟩⟩) fun _ u' q' ⟨e,h⟩ => ?_
  exact WEnds.pure ⟨_,rfl,e,h⟩

end VerifierCircuit.Proof.Pins
