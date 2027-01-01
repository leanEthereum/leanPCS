-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Moved here from `Pi1/Sound/Rate` (π1's, now
-- every chain's wide draws). Adapted from `Proofs/pcs/PcsUse/Fs.lean`
-- (`simEvals`, `answersOf`), with the whole rate of a path's end in place of its 320-bit digest.
module

public import Spec.Chain
public import PcsUse.Fs

/-!
# The rate answers of a transcript

`PcsUse.answersOf` reads, for each message whose whole sponge path a transcript of permutation queries holds, the
320-bit digest of the path's end. π1's draws read more of it: the chain sponge's whole rate after its last permutation
(`Spec.Chain.chainRateWith`, 136 bytes). On states split as leanPCS's transfer splits them (`LeanPcs.pcsKit`:
a digest part of 40 bytes, the 96 more bytes of the rate, the capacity), the **rate answer** of a message is the rate
block of its path's end: the digest part and the rest (`RateAns`).

* `simRateEvals σ`, `rateEvals T`: the rooted paths' messages with their rate answers, the newest first;
  `rateAnswersOf T`: the answer of a message. Their digests are `PcsUse`'s (`simEvals_eq_map`, `answersOf_eq_map`).
* `rateOf a`: the 136 rate bytes of an answer, digest part first; `stateOfA a`: the chain's state it leaves, its
  digest part (`Spec.Chain.stateBytes`); `chalAtRate a k`: the challenge `k` of a draw (`Spec.Chain.challengeAt`)
  read off it.
-/

@[expose] public section

namespace PcsUse.Rate

open LeanPcs Spec.LeanPcs LeanPcs.Protocol.Rpm LeanVM.Parameters LeanPcs.Protocol LeanPcs.Field LeanPcs.Protocol.Compile
  LeanVM.Protocol
  LeanVM.Protocol.Compile
open PcsUse (SimSt SpSt SpQuery SimLog)

/-- **A rate answer**: the rate block of a path's end, its digest part of 40 bytes and the 96 more bytes. -/
abbrev RateAns : Type := Common.DigestBytes320 × Common.KRest320

/-- Rate evaluations: messages with their rate answers, the newest first. -/
abbrev RateEvals : Type := List (Bytes × RateAns)

/-- **The rate evaluations of the simulator's rooted paths**: each chain whose blocks pad a message, with the rate
block of its end. -/
def simRateEvals (σ : SimSt) : RateEvals :=
  σ.chains.filterMap fun p ↦ (pcsKit.pad.unpad p.2).map fun m ↦ (m, p.1.1)

/-- The rate answers of the simulator's rooted paths. -/
def simRates (σ : SimSt) : Bytes → Option RateAns := lookupEval (simRateEvals σ)

/-- **The rate evaluations of a transcript**: those of the simulator's state replayed from it. -/
def rateEvals (T : LeanVM.PermutationTranscript) : RateEvals :=
  simRateEvals (Common.replay pcsKit.iv (T.map pcsKit.entryTo))

/-- **The rate answers of a transcript.** -/
def rateAnswersOf (T : LeanVM.PermutationTranscript) : Bytes → Option RateAns := lookupEval (rateEvals T)

/-- The digest of a rate answer, on lanes (`Spec.LeanPcs.Digest320`). -/
def RateAns.digest (a : RateAns) : Digest320 := pcsKit.digest.symm a.1

/-! ## The digests are `PcsUse`'s -/

theorem lookupEval_map {D D' : Type} (f : D → D') (L : List (Bytes × D)) (x : Bytes) :
    lookupEval (L.map fun e ↦ (e.1, f e.2)) x = (lookupEval L x).map f := by
  unfold lookupEval
  rw [List.find?_map]
  have e : ((fun y : Bytes × D' ↦ decide (y.1 = x)) ∘ fun e : Bytes × D ↦ (e.1, f e.2)) =
      fun e ↦ decide (e.1 = x) := rfl
  rw [e]
  cases L.find? (fun e ↦ decide (e.1 = x)) <;> rfl

/-- **The simulator's evaluations are its rate evaluations' digests.** -/
theorem simEvals_eq_map (σ : SimSt) :
    PcsUse.simEvals σ = (simRateEvals σ).map fun e ↦ (e.1, e.2.digest) := by
  unfold PcsUse.simEvals simRateEvals Common.simPaths
  rw [List.map_filterMap, List.map_filterMap]
  refine List.filterMap_congr fun p _ ↦ ?_
  cases pcsKit.pad.unpad p.2 <;> rfl

/-- **A transcript's evaluations are its rate evaluations' digests.** -/
theorem pcsEvaluations_eq_map (T : LeanVM.PermutationTranscript) :
    pcsEvaluations T = (rateEvals T).map fun e ↦ (e.1, e.2.digest) := by
  rw [PcsUse.pcsEvaluations_eq, simEvals_eq_map]
  rfl

/-- **A transcript's answers are its rate answers' digests.** -/
theorem answersOf_eq_map (T : LeanVM.PermutationTranscript) (m : Bytes) :
    PcsUse.answersOf T m = (rateAnswersOf T m).map RateAns.digest := by
  unfold PcsUse.answersOf rateAnswersOf
  rw [pcsEvaluations_eq_map, lookupEval_map]

/-- The simulator has no rate answer exactly when it has no digest answer. -/
theorem simRates_eq_none_iff (σ : SimSt) (m : Bytes) :
    simRates σ m = none ↔ PcsUse.simAnswers σ m = none := by
  unfold simRates PcsUse.simAnswers
  rw [simEvals_eq_map, lookupEval_map, Option.map_eq_none_iff]

/-! ## The bytes of a rate answer -/

/-- **The 136 rate bytes of an answer**: the digest part, then the rest. -/
def rateOf (a : RateAns) : Bytes := a.1.toList ++ a.2.toList

/-- A rate answer has 136 bytes. -/
theorem length_rateOf (a : RateAns) : (rateOf a).length = 136 := by
  simp [rateOf]

/-- **The state a rate answer leaves**: its first `Spec.Chain.stateBytes = 40` bytes, the 320-bit digest. -/
def stateOfA (a : RateAns) : Bytes := (rateOf a).take Spec.Chain.stateBytes

/-- The state a rate answer leaves is its digest part. -/
theorem stateOfA_eq (a : RateAns) : stateOfA a = a.1.toList := by
  simp [stateOfA, rateOf]

/-- **Challenge `k` of a draw**, read off a rate answer (`Spec.Chain.challengeAt`). -/
def chalAtRate (a : RateAns) (k : Nat) : E := Spec.Chain.challengeAt (rateOf a) k

end PcsUse.Rate

end
