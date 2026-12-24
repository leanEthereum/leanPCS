-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from membership's
-- `Membership/Soundness/ChainWords.lean` (`known_of_named`, `mem_candsOf`), on rate answers and the chain's
-- commitments.
module

public import Pi1.Sound.Chain.Core

/-!
# The extracted words are candidates

On a transcript with no bad rate answer (`allBad`) and no unstable root (`PcsUse.stableBad`): the words under a root a
chain message names, from the step that message is born on, are the words under it at the end (`known_of_named`:
else the root was named before its tree, `rootBad`), so the words leanPCS's extractor reads under it from any prefix
of the transcript are among `candsOf` at that step (**`mem_candsOf`**).
-/

@[expose] public section

namespace Pi1.Sound.Chain

open Spec LeanVM.Parameters LeanVM.Protocol LeanPcs Pi1.Sound.Rate UniSound
open LeanVM (PermutationTranscript)
open LeanVM.Protocol.Compile
open PcsUse (FreshBad answersOf)

/-- The digests of a prefix's rate evaluations are its evaluations. -/
theorem lookupEval_digests (T' : PermutationTranscript) :
    LeanVM.RpmVcv.lookupEval (digests (rateEvals T')) = answersOf T' := by
  unfold digests
  rw [← pcsEvaluations_eq_map]
  rfl

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)
  {T : PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T)
include hf

/-- **A root a chain message names has its answers from that message's birth on.** -/
theorem known_of_named {x : Spec.Bytes} {a : RateAns} {k : ℕ} (hb : Born T (x ++ [keccakTag]) a k)
    {i : ℕ} (hi : i < S.rounds.length) {sh : LeanPcs.Shape} {cm : LeanPcs.Commitment}
    (hc : S.commit i (x.drop 32) = some (sh, cm)) {Kt : ℕ} (hkK : k ≤ Kt) (hKT : Kt ≤ T.length) :
    ∀ z, PcsUse.shakeAt T z = some cm.root → PcsUse.shakeAt (T.take Kt) z = some cm.root := by
  intro z hz
  have hzr : ∀ {t : ℕ} {r : Digest320}, PcsUse.shakeAt (T.take t) z = some r → r = cm.root := fun {t r} h ↦ by
    rw [PcsUse.shakeAt, answersOf_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨a', ha', rfl⟩ := h
    have h1 := rateAnswersOf_take_le ha'
    rw [PcsUse.shakeAt, answersOf_eq_map, h1] at hz
    exact Option.some.inj hz
  rcases hzj : PcsUse.shakeAt (T.take Kt) z with _ | r'
  · exfalso
    obtain ⟨b, hKb, hbT, hb0, hb1⟩ := PcsUse.exists_birth hKT hzj (by
      show answersOf T (z ++ [LeanPcs.shakeTag]) ≠ none
      rw [show answersOf T (z ++ [LeanPcs.shakeTag]) = some cm.root from hz]
      simp)
    rw [← rate_none_iff] at hb0
    have hb1' : rateAnswersOf (T.take (b + 1)) (z ++ [LeanPcs.shakeTag]) ≠ none := by
      rwa [ne_eq, rate_none_iff]
    obtain ⟨az, haz⟩ := Option.ne_none_iff_exists'.mp hb1'
    have hbz : Born T (z ++ [LeanPcs.shakeTag]) az b := ⟨hbT, hb0, haz⟩
    have hd : az.digest = cm.root := hzr (t := b + 1) (by rw [PcsUse.shakeAt, answersOf_eq_map, haz]; rfl)
    have hkb : k < b := by
      rcases Nat.lt_or_eq_of_le (hkK.trans hKb) with h | h
      · exact h
      · subst h
        have e := eq_of_born_same hb hbz
        have := congrArg List.getLast? e
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at this
        have ht : keccakTag = LeanPcs.shakeTag := Option.some.inj this
        exact absurd ht (by decide)
    refine not_bad_of_born S R hf hbz (Or.inr (Or.inr (Or.inl ⟨_, hb.mem hkb, i, hi, sh, cm, ?_, hd.symm⟩)))
    simpa using hc
  · exact congrArg some (hzr hzj)

/-- **The words the extractor reads under a named root** are among `candsOf` from the naming message's birth on. -/
theorem mem_candsOf (hs : ¬ FreshBad PcsUse.stableBad T) {x : Spec.Bytes} {a : RateAns} {k : ℕ}
    (hb : Born T (x ++ [keccakTag]) a k) {i : ℕ} (hi : i < S.rounds.length) {sh : LeanPcs.Shape}
    {cm : LeanPcs.Commitment} (hc : S.commit i (x.drop 32) = some (sh, cm)) {Kt : ℕ} (hkK : k ≤ Kt) (hKT : Kt ≤ T.length) {log : Rpm.Log}
    {tc : ℕ} (hlog : LeanPcs.commitQueries log = T.take tc) (htc : tc ≤ T.length) {W : Vector K (2 ^ sh.n)}
    (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    W ∈ candsOf sh (rateEvals (T.take Kt)) cm.root := by
  obtain ⟨q, hq, rfl⟩ := PcsUse.pcsExtractor_mem_candidates hW
  have hw : LeanVM.RpmVcv.lookupEval (LeanPcs.commitEvals log) = answersOf (T.take tc) := by
    unfold LeanPcs.commitEvals
    rw [hlog]
    rfl
  rw [hw] at hq
  unfold candsOf
  rw [lookupEval_digests]
  by_cases hknown : ∃ z, PcsUse.shakeAt (T.take tc) z = some cm.root
  · obtain ⟨z, hz⟩ := hknown
    rw [PcsUse.wordUnder_take_eq hs htc sh hz,
      ← PcsUse.wordUnder_take_eq_of_known hs hKT sh (known_of_named S R hf hb hi hc hkK hKT)] at hq
    exact Or.inl ⟨q, hq, rfl⟩
  · rw [PcsUse.wordUnder_of_unknown _ sh fun z hz ↦ hknown ⟨z, hz⟩] at hq
    exact Or.inr ⟨q, hq, rfl⟩

end Pi1.Sound.Chain

/-- info: 'Pi1.Sound.Chain.mem_candsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Chain.mem_candsOf

end
