module

public import VerifierCircuit.Proof.FinishUReadySizes
public import VerifierCircuit.Proof.FinishURingWeight
public import Spec.VerifierCircuit.Universal.RingSwitch
import Batteries.Control.Lemmas

/-! # The weight of the ring switch at a height that is data keeps the finisher readiness

The ring weight and the q_keccak window are ready steps (`ringWeight_ready`, `window_ready`), so the weight of the
universal ring switch replays with the finisher readiness in each later ready builder where it replays
(`ringWeightU_finishReplay`, the form of `FinishWeight` in `FinishBasisRecording`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (window)

/-- The ring weight is a ready step with a bounded value. -/
theorem ringWeight_ready {s : Builder} (r point cs : List Val) (hr : ListBound r s) (hp : ListBound point s)
    (hc : ListBound cs s) : ReadyStep s (ringWeight r point cs) ValBound := by
  by_cases dim : r.length = point.length
  swap
  · exact ⟨fun _ run => by simp [ringWeight,dim,Option.failure_eq_none] at run⟩
  have inner (xs : List Val) (c : Val) := forIn_fold (m := Build) bitsRow (xs.zip point) (c,#[])
  simp only [bitsRow,bind_assoc,pure_bind] at inner
  have outer := forIn_fold (m := Build) (frobRow point) cs (.constant 0,r)
  simp only [frobRow,bind_assoc,pure_bind] at outer
  simp only [ringWeight,dim,guard_true,pure_bind,inner,outer]
  refine (StateStep.foldList cs _ (frobRow point) (fun p b => ValBound p.1 b ∧ ListBound p.2 b)
    ⟨constant_bound _ _,hr⟩ fun c member b acc sb bounded => ?_).bind fun _ _ _ _ h => StateStep.pure h.1
  unfold frobRow
  refine (StateStep.foldList _ _ bitsRow (fun p b => ValBound p.1 b ∧ ListBound p.2.toList b)
    ⟨valBound_grow (hc _ member) sb,by simp [ListBound]⟩ fun xy hit t prod bt hprod => ?_).bind
    fun pair t _ tb hpair => (readyAdd _ _ (valBound_grow bounded.1 tb) hpair.1).bind fun z u _ ut hz =>
      StateStep.pure ⟨hz,listBound_grow hpair.2 ut⟩
  · obtain ⟨fromX,fromY⟩ := List.of_mem_zip hit
    have xBound := valBound_grow (bounded.2 _ fromX) bt
    have yBound := valBound_grow (hp _ fromY) (sb.trans bt)
    unfold bitsRow
    refine (readyAdd _ _ (constant_bound _ _) xBound).bind fun a q _ tq ha => ?_
    refine (readyAdd _ _ ha (valBound_grow yBound tq)).bind fun a' d _ qd ha' => ?_
    refine (readyMul _ _ (valBound_grow hprod.1 (tq.trans qd)) ha').bind fun m e _ de hm => ?_
    have te := (tq.trans qd).trans de
    refine (readyMul _ _ (valBound_grow xBound te) (valBound_grow xBound te)).bind
      fun v u _ eu hv => StateStep.pure ⟨valBound_grow hm eu,fun z hz => ?_⟩
    rcases Array.mem_push.mp (Array.mem_toList_iff.mp hz) with old | rfl
    · exact valBound_grow (hprod.2 z (Array.mem_toList_iff.mpr old)) (te.trans eu)
    · exact hv

/-- The q_keccak window is a ready step with bounded coordinates. -/
theorem window_ready {s : Builder} (x : List Val) (height : OneHot) (slots : Nat) (hx : ListBound x s)
    (ho : OneHotBound height s) : ReadyStep s (window x height slots) ListBound := by
  unfold window
  refine (OneHot.mask_ready ho).bind fun m b _ sb hm => ?_
  refine (StateStep.mapList (m.zip x) (P := ValBound) (fun h le => valBound_grow h le) fun p hp c sc =>
    readyMul _ _ (valBound_grow (hm _ (List.of_mem_zip hp).1) sc)
      (valBound_grow (hx _ (List.of_mem_zip hp).2) (sb.trans sc))).bind fun step c _ bc hstep => ?_
  refine (StateStep.mapList _ (P := ValBound) (fun h le => valBound_grow h le) fun i _ d cd =>
    OneHot.select_ready (fun e he => valBound_grow (ho e he) ((sb.trans bc).trans cd)) fun v hv => ?_).bind
    fun slot d _ cd hslot => StateStep.pure fun v hv => (List.mem_append.mp hv).elim
      (fun z => valBound_grow (hstep v z) cd) (hslot v)
  obtain ⟨h, _, rfl⟩ := List.mem_map.mp hv
  exact listBound_index (listBound_grow hx ((sb.trans bc).trans cd)) (h + i)

end VerifierCircuit.Proof
