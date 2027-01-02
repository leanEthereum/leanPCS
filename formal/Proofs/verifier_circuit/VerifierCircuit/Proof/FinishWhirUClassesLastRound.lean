module

public import VerifierCircuit.Proof.FinishTerminalClasses
public import VerifierCircuit.Proof.WalkSwitchSumcheck
import VerifierCircuit.Proof.ComposePinsSwitch
import VerifierCircuit.Proof.FinishUFlushes
import VerifierCircuit.Proof.FinishComputedTranscript
import VerifierCircuit.Proof.FinishComputedRounds

/-! # Copy classes of the switched sumcheck

A selection of two data values with no offset is a data value with no offset. A switched round of the sumcheck and the
switched sumcheck keep the classes of the input words and the ready queue, and return a claim that is a data value with
no offset, at any selectors. The offset excludes the one selection that returns the selector itself, which is the
selection of two claims that differ by the constant one.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pins.Front (walk_bind lift_run)
attribute [local instance] growthInvariant

/-- A selection of two data values with no offset is a data value with no offset, at any selector. -/
theorem computed_mux {sel on off v : Val} {s t : Builder} (hs : ForestReady s) (hon : DataValue s on)
    (zon : on.offset = 0) (hoff : DataValue s off) (zoff : off.offset = 0)
    (run : (mux sel on off).run s = some (v,t)) : DataValue t v ∧ v.offset = 0 := by
  unfold mux at run
  by_cases one : sel = .constant 1
  · simp only [one,↓reduceIte] at run; cases run; exact ⟨hon,zon⟩
  by_cases zero : sel = .constant 0
  · simp only [zero,↓reduceIte] at run; cases run; exact ⟨hoff,zoff⟩
  simp only [one,zero,↓reduceIte,StateT.run_bind] at run
  obtain ⟨⟨d,u⟩,sum,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m,e⟩,product,last⟩ := Option.bind_eq_some_iff.mp run
  have zd : d.offset = 0 := by simpa [zon,zoff] using (add_offset on off).run sum
  have zm := (mul_offset_zero sel d (.inr zd)).run product
  have g := growthInvariant.trans ((KeepsPorts.add on off).eq sum) ((KeepsPorts.mul sel d).eq product)
  exact ⟨computed_add (computed_mul_right zd (computed_add hon hoff sum) product) (hoff.grow hs g) last,
    by simpa [zm,zoff] using (add_offset m off).run last⟩

private theorem headOffset (a : Val) (rest : List Val) (r : Val) (zr : r.offset = 0) :
    BuildReturns (polyEval (a :: rest) r) (fun v => v.offset = a.offset) := by
  simp only [polyEval,List.reverse_cons,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure]
  exact BuildReturns.skip _ fun acc => (mul_offset_zero acc r (.inr zr)).bind fun m hm =>
    (add_offset m a).imp fun v h => by rw [h,hm,zero_add]

private theorem bodyPorts (claim : Val) : PortsKept (sumcheckRound 3 claim none) := by
  unfold sumcheckRound
  exact PortActions.bind (cubicPorts claim) fun _ => PortActions.bind sample_ports fun _ =>
    PortActions.bind (keepPorts_lift (polyEval_ports _ _)) fun _ => PortActions.pure _

private theorem bodyComputed {claim : Val} {s b : Builder} {tr u : Transcript} {p : Val × Val}
    (hs : ForestReady s) (queue : QueueReady tr.sponge)
    (run : ((sumcheckRound 3 claim none).run tr).run s = some ((p,u),b)) : DataValue b p.2 ∧ p.2.offset = 0 := by
  obtain ⟨cs,ct,cb,poly,more⟩ := walk_bind (f := Transcript.sumcheckRoundPoly 3 claim none) run
  obtain ⟨r,rt,rb,pick,more⟩ := walk_bind (f := Transcript.sample) more
  obtain ⟨v,vt,vb,evaluate,last⟩ := walk_bind (f := liftM (polyEval cs r)) more
  cases last
  obtain ⟨evaluate,-⟩ := lift_run evaluate
  obtain ⟨bp,clear,c,head,d,rfl,back⟩ := polynomialHead claim queue poly
  obtain ⟨-,cover⟩ := sample_covers_inputs bp.queue pick
  have hc := ((cubicPorts claim) tr).eq poly |>.forest hs
  have h := ((sample_ports _).eq pick).forest hc
  have zr := sampleZero clear pick
  have hr := ((computed_sample hc fun _ m => nomatch clear.symm.trans m).run pick).2.2.1
  have hd : DataValue rb (.fromLimbs d) :=
    ComputedVal.fromLimbs fun w m => .inr (.inr (.inl (cover w (back w m))))
  refine ⟨computed_horner h head hr zr hd evaluate,?_⟩
  cases cs with
  | nil => cases head
  | cons a rest =>
    cases head
    exact (headOffset _ rest r zr).run evaluate

/-- A switched round of the sumcheck keeps the classes of the input words and the ready queue, and returns a claim
that is a data value with no offset. Where the selector is not the constant one, the incoming claim must be of the same
kind. -/
theorem computed_switchedRound (sel claim : Val) {s tr} (hs : ForestReady s) (queue : QueueReady tr.sponge)
    (old : sel = .constant 1 ∨ DataValue s claim ∧ claim.offset = 0) :
    InputWalk s tr (Transcript.switched sel (Val.constant 0,claim) (sumcheckRound 3 claim none))
      (fun p u b => QueueReady u.sponge ∧ DataValue b p.2 ∧ p.2.offset = 0) := by
  have flush := flushes_round 3 claim none
  have each (a : Val × Val) : PortsKept (Mux.mux a sel (Val.constant 0,claim)) :=
    Mux.prod_ports (fun a b => Mux.val_ports a sel b) (fun a b => Mux.val_ports a sel b) a _
  have kept : QueueKept (Transcript.switched sel (Val.constant 0,claim) (sumcheckRound 3 claim none)) :=
    queueRules.switched sel _ flush ⟨fun h r => ⟨by simp [flush.run h r],fun _ => flush.run h r⟩⟩ each
  apply InputWalk.quiet hs (switched_ports sel _ (bodyPorts claim) each)
    (Pins.switched_quiet sel _ (by unfold sumcheckRound; repeat quiet_step) fun a =>
      Pins.Mux.prod_quiet (fun _ _ => Pins.Mux.val_quiet _ _ _) (fun _ _ => Pins.Mux.val_quiet _ _ _) a _)
  intro p u b run
  have ready := kept.run ⟨queue.rate,queue.ground⟩ run
  refine ⟨⟨ready.1,ready.2⟩,?_⟩
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact bodyComputed hs queue run
  obtain ⟨hc,zc⟩ := old.resolve_left one
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact ⟨hc,zc⟩
  obtain ⟨y,v,c,sp,d,hr,hsp,ho,rfl⟩ := switched_run one zero run
  obtain ⟨tr',v',r,sponge,-,-,-⟩ := readIf_step hr
  obtain ⟨hn,zn⟩ := bodyComputed hs (sponge ▸ queue) r
  have g₁ := (bodyPorts claim tr').eq r
  have g₂ := (Mux.sponge_ports _ _ _).eq hsp
  change ((do return (← Mux.mux y.1 sel (Val.constant 0), ← Mux.mux y.2 sel claim)) : Build _).run d = _ at ho
  rw [StateT.run_bind] at ho
  obtain ⟨⟨a,e⟩,first,ho⟩ := Option.bind_eq_some_iff.mp ho
  rw [StateT.run_bind] at ho
  obtain ⟨⟨x,f⟩,second,ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  have g := growthInvariant.trans g₂ ((Mux.val_ports _ _ _).eq first)
  exact computed_mux ((growthInvariant.trans g₁ g).forest hs) (hn.grow (g₁.forest hs) g) zn
    (hc.grow hs (growthInvariant.trans g₁ g)) zc second

/-- The switched sumcheck with no equality factor keeps the classes of the input words and the ready queue, and
returns a claim that is a data value with no offset, at any selectors. -/
theorem computed_switchedSumcheck (claim : Val) (sels : List Val) {s tr} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (hc : DataValue s claim) (zc : claim.offset = 0) :
    InputWalk s tr (switchedSumcheck claim 3 (sels.map fun sel => (sel,none)))
      (fun p u b => QueueReady u.sponge ∧ DataValue b p.2 ∧ p.2.offset = 0) := by
  induction sels generalizing claim s tr with
  | nil => exact InputWalk.pure ⟨queue,hc,zc⟩
  | cons sel sels ih =>
    rw [List.map_cons,switchedSumcheck_cons]
    refine (computed_switchedRound sel claim hs queue (.inr ⟨hc,zc⟩)).bind fun ⟨_,c⟩ u b g ⟨q,h,z⟩ => ?_
    exact (ih c (g.forest hs) q h z).bind fun ⟨_,_⟩ _ _ _ post => InputWalk.pure post

end VerifierCircuit.Proof
