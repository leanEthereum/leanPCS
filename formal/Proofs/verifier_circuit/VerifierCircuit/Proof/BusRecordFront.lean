module

public import VerifierCircuit.Proof.WalkRecordNonzero
public import VerifierCircuit.Proof.BusRecordBody

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

theorem bytecodeShare_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (ws low : List Val) (hw : ListBound ws s) (hl : ListBound low s) (size : ws.length=2^Spec.Verifier.busBits) :
    RecordingStage s t (bytecodeShare ws low) (fun (a,pt,v) b => ValBound a b ∧ ListBound pt b ∧ ValBound v b) := by
  apply ((nextScalar_stage hs ht).withResult nextScalar_wire).recording.bind
  intro a u b hb sb hu ⟨ha,_,za⟩
  let eqs := List.replicate Spec.Verifier.busBits (none : Option Val)
  have rounds : WalkReturns (sumcheck a 3 eqs) (fun p => p.1.length=Spec.Verifier.busBits ∧ p.2.offset=0) := by
    constructor
    intro _ _ _ _ out raw
    obtain ⟨p,y⟩ := out
    exact ⟨by simpa [eqs] using sumcheck_length a 3 eqs raw,(sumcheck_zero_offsets _ _ a za).run raw⟩
  apply ((sumcheck_stage hb hu 3 a ha eqs (by simp [eqs])).withResult rounds).recording.bind
  rintro ⟨pt,target⟩ q d hd bd hq ⟨⟨hp,hy⟩,np,zy⟩
  apply ((nextScalar_stage hd hq).withResult nextScalar_wire).recording.bind
  intro v tr e he de htr ⟨hv,_,zv⟩
  have dim : BuildReturns (eqKernel pt) (fun p => p.length=2^pt.length) := ⟨fun raw => eqKernel_size _ raw⟩
  apply (Stage.liftBuild htr ((eqKernel_replay he pt (listBound_grow hp de)).withResult dim)).recording.bind
  intro eqs' x f hf ef hx ⟨hxs,nx⟩
  let sf := ((sb.trans bd).trans de).trans ef
  apply (Stage.liftBuild hx (dot_replay hf _ _ hxs (listBound_grow hw sf) (by rw [nx,np,size]))).recording.bind
  intro dot y j hj fj hyy hdot
  apply (Stage.liftBuild hyy ((mul_replay hj dot v hdot (valBound_grow hv (ef.trans fj))).withResult
    (mul_offset_zero dot v (.inr zv)))).recording.bind
  intro val z k hk jk hz ⟨hval,zval⟩
  let dk := ((de.trans ef).trans fj).trans jk
  apply (assertEq_same_offset_records hk hz (valBound_grow hy dk) hval (zy.trans zval.symm)).bind
  intro _ tr' l alloc kl htr' _
  let dl := dk.trans kl
  exact (Stage.pure alloc htr' ⟨valBound_grow ha (bd.trans dl),
    fun x h => (List.mem_append.mp h).elim (fun hx => valBound_grow (hl x hx) ((sb.trans bd).trans dl))
      (fun hx => valBound_grow (hp x hx) dl),valBound_grow hv (((ef.trans fj).trans jk).trans kl)⟩).recording

end VerifierCircuit.Proof
