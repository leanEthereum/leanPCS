module

public import VerifierCircuit.Proof.FinishCheckedReplay
public import VerifierCircuit.Proof.FinishMultilinearInputs
public import VerifierCircuit.Proof.KeccakUSponge
public import LeanPCS.Spec.VerifierCircuit.Universal.RingSwitch
public import LeanPCS.Spec.VerifierCircuit.Walk
import all VerifierCircuit.Proof.RingSwitchBounds
import all VerifierCircuit.Proof.KeccakWindowBounds
import Batteries.Control.Lemmas

/-! # Readiness of the ring switch and the Keccak claims

The arithmetic replays of the ring switch and of the Keccak output weights keep the builder ready for the finisher.
The ring switch then bounds its target and gives the ring weight of bounded coefficients, and the Keccak claims bound
their weights and values. A run of the Keccak claims ends with a sample, so it retains no challenge.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.Verifier (keccakBits keccakInputWords)

/-- The sum of two bounded values is a checked replay. -/
theorem CheckedReplay.add {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    CheckedReplay s (a.add b) ValBound := .of_step (add_replay hs a b ha hb).partial (readyAdd a b ha hb)

/-- The product of two bounded values is a checked replay. -/
theorem CheckedReplay.mul {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    CheckedReplay s (a.mul b) ValBound := .of_step (mul_replay hs a b ha hb).partial (readyMul a b ha hb)

private theorem checkedPolyEval {s : Builder} (hs : Allocated s) (xs : List Val) (hx : ListBound xs s) (r : Val)
    (hr : ValBound r s) : CheckedReplay s (polyEval xs r) ValBound :=
  .of_step (polyEval_replay hs xs hx r hr).partial (polyEval_ready xs r hx hr)

private theorem checkedFrobenius8 {s : Builder} (hs : Allocated s) (v : Val) (n : Nat) (hv : ValBound v s) :
    CheckedReplay s (frobenius8 v n) ValBound :=
  CheckedReplay.listFold _ _ hs hv (fun _ _ _ hb _ x hx => CheckedReplay.mul hb x x hx hx)

private theorem checkedRingPsi {s : Builder} (hs : Allocated s) (v : Val) (g : List Val) (hv : ValBound v s)
    (hg : ListBound g s) : CheckedReplay s (ringPsi v g) ValBound :=
  replay_with ringPsi_replay using
    Replay, Replay.bind, Replay.pure, Replay.listFold, mul_replay, add_replay
    to CheckedReplay, CheckedReplay.bind, CheckedReplay.pure, CheckedReplay.listFold, CheckedReplay.mul,
        CheckedReplay.add

private theorem checkedRingCoefficients {s : Builder} (hs : Allocated s) (f g : List Val) (hf : ListBound f s)
    (hg : ListBound g s) : CheckedReplay s (ringCoefficients f g) ListBound :=
  replay_with ringCoefficients_replay using
    Replay, Replay.bind, Replay.pure, Replay.listFold, Replay.listMap, mul_replay, frobenius8_replay
    to CheckedReplay, CheckedReplay.bind, CheckedReplay.pure, CheckedReplay.listFold, CheckedReplay.listMap,
        CheckedReplay.mul, checkedFrobenius8

private theorem checkedRingTarget {s : Builder} (hs : Allocated s) (slices f g : List Val)
    (hz : ListBound slices s) (hf : ListBound f s) (hg : ListBound g s) :
    CheckedReplay s (ringTarget slices f g) ValBound :=
  replay_with ringTarget_replay using
    Replay, Replay.bind, Replay.pure, Replay.listFold, Replay.listMap, mul_replay, add_replay, frobenius8_replay,
        ringPsi_replay, polyEval_replay
    to CheckedReplay, CheckedReplay.bind, CheckedReplay.pure, CheckedReplay.listFold, CheckedReplay.listMap,
        CheckedReplay.mul, CheckedReplay.add, checkedFrobenius8, checkedRingPsi, checkedPolyEval

private theorem checkedWeightsOf {s : Builder} (hs : Allocated s) (windows : Nat → List Spec.Verifier.Window)
    (ws : List Val) (hw : ListBound ws s) (n : Nat) :
    CheckedReplay s (KeccakGkr.weightsOf windows ws n) (fun ys b => ListBound ys b ∧ ys.length = n) :=
  replay_with weightsOf_replay using
    Replay, Replay.bind, Replay.pure, Replay.listFold, mul_replay, add_replay
    to CheckedReplay, CheckedReplay.bind, CheckedReplay.pure, CheckedReplay.listFold, CheckedReplay.mul,
        CheckedReplay.add

/-- The ring coefficients of bounded challenges are bounded. -/
theorem ringCoefficients_ready {s : Builder} {f g : List Val} (hf : ListBound f s) (hg : ListBound g s) :
    ReadyStep s (ringCoefficients f g) ListBound :=
  StateStep.of_ready fun h => (checkedRingCoefficients h.allocated f g hf hg).step

/-- The ring target of bounded slices and challenges is bounded. -/
theorem ringTarget_ready {s : Builder} {slices f g : List Val} (hz : ListBound slices s) (hf : ListBound f s)
    (hg : ListBound g s) : ReadyStep s (ringTarget slices f g) ValBound :=
  StateStep.of_ready fun h => (checkedRingTarget h.allocated slices f g hz hf hg).step

/-- The window weights of bounded words are bounded and there are `n` of them. -/
theorem weightsOf_ready {s : Builder} (windows : Nat → List Spec.Verifier.Window) {ws : List Val}
    (hw : ListBound ws s) (n : Nat) :
    ReadyStep s (KeccakGkr.weightsOf windows ws n) (fun ys b => ListBound ys b ∧ ys.length = n) :=
  StateStep.of_ready fun h => (checkedWeightsOf h.allocated windows ws hw n).step

/-- The ring switch of bounded slices bounds its target. Its weight is the ring weight of bounded coefficients at the
q_keccak window of the point. -/
theorem ringSwitchU_ready (s t) (point : List Val) {slices : List Val} (height : OneHot)
    (hz : ListBound slices s) :
    ReadyWalk s t (Universal.ringSwitch point slices height) (fun r b => ValBound r.1 b ∧ ∃ cs, ListBound cs b ∧
      r.2 = fun x => do ringWeight point (← Universal.window x height (point.length - height.high)) cs) := by
  unfold Universal.ringSwitch
  refine (samples_ready s t 16).bind fun cs u b sb hc => ?_
  have hf : ListBound (cs.take 8) b := fun x hx => hc x (List.mem_of_mem_take hx)
  have hg : ListBound (cs.drop 8) b := fun x hx => hc x (List.mem_of_mem_drop hx)
  simp only [List.splitAt_eq]
  refine (ReadyWalk.liftBuild (ringCoefficients_ready hf hg)).bind fun co v d bd hco => ?_
  refine (ReadyWalk.liftBuild (ringTarget_ready (listBound_grow hz (sb.trans bd)) (listBound_grow hf bd)
    (listBound_grow hg bd))).bind fun x w e de hx => ?_
  exact .pure ⟨hx, co, listBound_grow hco de, rfl⟩

/-- The Keccak claims of bounded words bound their weights and values, with one weight for each Keccak bit and at most
`keccakInputWords` input weights. -/
theorem keccakClaims_ready (s t) {out ins : List Val} (ho : ListBound out s) (hi : ListBound ins s) :
    ReadyWalk s t (keccakClaims out ins) (fun r b => ListBound r.1.1 b ∧ ValBound r.1.2 b ∧ ListBound r.2.1 b ∧
      ValBound r.2.2 b ∧ r.1.1.length = keccakBits ∧ r.2.1.length ≤ keccakInputWords) := by
  unfold keccakClaims KeccakGkr.outputWeights
  refine (samples_ready s t _).bind fun rs u b sb hr => ?_
  refine (ReadyWalk.liftBuild (eqKernel_ready hr)).bind fun ws v d bd hw => ?_
  have ha : ListBound (ws.take Spec.Verifier.keccakOutputWords) d := fun x hx => hw x (List.mem_of_mem_take hx)
  have hb : ListBound ((ws.drop Spec.Verifier.keccakInputBase).take keccakInputWords) d :=
    fun x hx => hw x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  refine (ReadyWalk.liftBuild (weightsOf_ready _ ha _)).bind fun os w e de hos => ?_
  refine (ReadyWalk.liftBuild (dot_ready (listBound_grow ha de) (listBound_grow ho (by omega)))).bind
    fun ov x f ef hov => ?_
  refine (ReadyWalk.liftBuild (dot_ready (listBound_grow hb (de.trans ef)) (listBound_grow hi (by omega)))).bind
    fun iv y g fg hiv => ?_
  exact .pure ⟨listBound_grow hos.1 (ef.trans fg), valBound_grow hov fg, listBound_grow hb ((de.trans ef).trans fg),
    hiv, hos.2, List.length_take_le _ _⟩

theorem sample_grounds : SpongeRuns Transcript.sample (fun _ => True) (·.ground = none) := by
  constructor
  intro s b t u x run _
  simp only [Transcript.sample,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_monadLift,StateT.run_pure,
    bind_assoc,pure_bind] at run
  obtain ⟨⟨q,d⟩,sampled,run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  unfold Sponge.sample at sampled
  split at sampled
  · cases sampled; rfl
  · rename_i none
    obtain ⟨⟨p,e⟩,duplexed,sampled⟩ := Option.bind_eq_some_iff.mp sampled
    obtain ⟨⟨c,f⟩,-,eq⟩ := Option.bind_eq_some_iff.mp sampled
    cases eq
    have kept : BuildReturns t.sponge.duplex (fun q => q.ground = t.sponge.ground) := by
      unfold Sponge.duplex
      exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.pure rfl
    rw [kept.run duplexed]
    cases h : t.sponge.ground with
    | none => rfl
    | some c => exact absurd h (none c)

/-- A run of the Keccak claims ends with a sample, so its sponge retains no challenge. -/
theorem keccakClaims_ground (out ins : List Val) :
    SpongeRuns (keccakClaims out ins) (fun _ => True) (·.ground = none) := by
  unfold keccakClaims Transcript.samples
  rw [show Spec.Verifier.keccakWordBits = (Spec.Verifier.keccakWordBits - 1) + 1 by decide, List.range_succ_eq_map,
    List.mapM_cons]
  refine (sample_grounds.bind fun _ => (SpongeRuns.mapM (fun _ => sample_grounds.imp (fun _ _ => trivial)
    fun _ h => h) _).bind fun _ => SpongeRuns.pure _ _).bind fun _ => ?_
  exact (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
    (SpongeRuns.lift _ _).bind fun _ => SpongeRuns.pure _ _

end VerifierCircuit.Proof
