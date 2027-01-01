module

public import VerifierCircuit.Proof.FinishReplayLift

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.Keccak Spec.Field Spec.VerifierCircuit

private theorem strong_free_replay {s : Builder} (hs : FinishReady s) (v : UInt64) :
    FinishReplay s (Word.free v) (fun i t => i < t.values.size ∧ Names v i t) :=
  .of_step hs (free_replay hs.allocated v) (readyFree v s)

private theorem strong_constant_replay {s : Builder} (hs : FinishReady s) (v : UInt64) :
    FinishReplay s (Word.constant v) (fun i t => i < t.values.size ∧ Names v i t) :=
  .of_step hs (constant_replay hs.allocated v) (readyConstant v s)

private theorem strong_gate_replay {s : Builder} (hs : FinishReady s) (a b c : Ext)
    (ha : Bounded a s) (hb : Bounded b s) (hc : Bounded c s) :
    FinishReplay s (gate a b c) (Named (words (readExt (hints s) a * readExt (hints s) b + readExt (hints s) c))) :=
  .of_step hs (gate_replay hs.allocated a b c ha hb hc) (readyGate ha hb hc)

private theorem strong_keccak_replay {s : Builder} (hs : FinishReady s) (input : Lanes) (hi : Bounded input s) :
    FinishReplay s (keccak_f input) (Named (keccakF1600 (input.map (hints s)))) :=
  .of_step hs (keccak_replay hs.allocated input hi) (readyKeccak hi)

private theorem strong_add_replay {s : Builder} (hs : FinishReady s) (a b : Val) (ha : ValBound a s)
    (hb : ValBound b s) :
    FinishReplay s (a.add b) ValBound :=
  .of_step hs (add_replay hs.allocated a b ha hb) (readyAdd a b ha hb)

private theorem strong_mul_replay {s : Builder} (hs : FinishReady s) (a b : Val) (ha : ValBound a s)
    (hb : ValBound b s) :
    FinishReplay s (a.mul b) ValBound :=
  .of_step hs (mul_replay hs.allocated a b ha hb) (readyMul a b ha hb)

private theorem strong_limbs_replay {s : Builder} (hs : FinishReady s) (v : Val) (hv : ValBound v s) :
    FinishReplay s v.limbs Bounded :=
  .of_step hs (limbs_replay hs.allocated v hv) (readyLimbs v hv)

private theorem strong_multilinearEval_replay {s : Builder} (hs : FinishReady s) (xs pt : List Val)
    (hx : ListBound xs s) (hp : ListBound pt s) (hn : xs.length = 2^pt.length) :
    FinishReplay s (multilinearEval xs pt) ValBound :=
  .of_step hs (multilinearEval_replay hs.allocated xs pt hx hp hn) (multilinearEval_ready hx hp)

private theorem strong_eqKernel_replay {s : Builder} (hs : FinishReady s) (pt : List Val) (hp : ListBound pt s) :
    FinishReplay s (eqKernel pt) ListBound :=
  .of_step hs (eqKernel_replay hs.allocated pt hp) (eqKernel_ready hp)

private theorem strong_sample_stage {s : Builder} {t : Transcript} (hs : FinishReady s) (ht : SpongeBound t.sponge s) :
    FinishStage s t Transcript.sample ValBound :=
  .of_step hs ht (sample_stage hs.allocated ht) (sample_ready s t)

private theorem strong_nextScalar_stage {s : Builder} {t : Transcript} (hs : FinishReady s) (ht : Ready t s) :
    FinishStage s t Transcript.nextScalar ValBound :=
  .of_step hs ht.1 (nextScalar_stage hs.allocated ht) (nextScalar_ready s t)

private theorem strong_assertEq_same_offset_records {s : Builder} {t : Transcript} {a b : Val} (hs : FinishReady s)
    (ht : Ready t s)
    (ha : ValBound a s) (hb : ValBound b s) (off : a.offset=b.offset) :
    FinishRecordingStage s t (liftM (a.assertEq b)) (fun _ _ => True) :=
  .of_step hs ht.1 (assertEq_same_offset_records hs.allocated ht ha hb off) (ReadyWalk.liftBuild
      (readyAssertEq a b ha hb))

private theorem strong_assertEq_cells_records {s : Builder} {t : Transcript} {a b : Val} (hs : FinishReady s)
    (ht : Ready t s)
    (ha : ValBound a s) (hb : ValBound b s) (wires : a.cells.isSome ∨ b.cells.isSome) :
    FinishRecordingStage s t (liftM (a.assertEq b)) (fun _ _ => True) :=
  .of_step hs ht.1 (assertEq_cells_records hs.allocated ht ha hb wires) (ReadyWalk.liftBuild (readyAssertEq a b ha hb))

macro "finish_recording " src:ident " with " fs:ident,+ " to " ts:ident,+ : term =>
  `(finish_replay $src using
    free_replay, constant_replay, gate_replay, keccak_replay, add_replay, mul_replay, limbs_replay,
        multilinearEval_replay, eqKernel_replay, sample_stage, nextScalar_stage, assertEq_same_offset_records,
        assertEq_cells_records, $fs,*
    to strong_free_replay, strong_constant_replay, strong_gate_replay, strong_keccak_replay, strong_add_replay,
        strong_mul_replay, strong_limbs_replay, strong_multilinearEval_replay, strong_eqKernel_replay,
        strong_sample_stage, strong_nextScalar_stage, strong_assertEq_same_offset_records,
        strong_assertEq_cells_records, $ts,*)

end VerifierCircuit.Proof
