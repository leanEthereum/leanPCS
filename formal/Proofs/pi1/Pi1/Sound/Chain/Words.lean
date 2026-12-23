-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from membership's
-- `Membership/Soundness/ChainWords.lean` (`wordUnder_of_unknown`, `wordUnder_take_eq'`, `known_of_named`,
-- `mem_candsOf`), on rate answers and the chain's commitments.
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

/-- A climb ends at its start or at an answer. -/
theorem climb_some (H : Spec.Bytes → Option Digest320) {r : Digest320} :
    ∀ (path : List Digest320) (n : Digest320) (q : ℕ), Merkle.climb (m := Option) H n q path = some r →
      n = r ∨ ∃ x, H x = some r
  | [], n, q, h => by
    simp only [Merkle.climb, pure, Option.some.injEq] at h
    exact Or.inl h
  | s :: ss, n, q, h => by
    rw [Rom.climb_cons, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, hc⟩ := h
    rcases climb_some H ss p (q / 2) hc with rfl | hx
    · exact Or.inr ⟨_, hp⟩
    · exact Or.inr hx

/-- An opening accepted under a root makes the root an answer. -/
theorem answered_of_openOne {H : Spec.Bytes → Option Digest320} {r : Digest320} {ht w q : ℕ} {o : Merkle.Opening 5}
    (h : Merkle.openOne (m := Option) H r ht w q o = some true) : ∃ x, H x = some r := by
  rw [Rom.openOne_eq_some_true_iff] at h
  obtain ⟨-, -, ld, hld, hc⟩ := h
  rcases climb_some H o.path ld q hc with rfl | hx
  · exact ⟨_, hld⟩
  · exact hx

/-- **The word under a root no answer gives** is the word under no answer. -/
theorem wordUnder_of_unknown (A : Spec.Bytes → Option Digest320) (shape : LeanPcs.Shape) {r : Digest320}
    (h : ∀ z, A (z ++ [LeanPcs.shakeTag]) ≠ some r) :
    LeanPcs.wordUnder A shape r = LeanPcs.wordUnder (fun _ ↦ none) shape r := by
  unfold LeanPcs.wordUnder Rom.extract
  funext p
  show Rom.pickLeaf _ _ = Rom.pickLeaf _ _
  congr 1
  funext o
  refine propext ⟨fun ho ↦ ?_, fun ho ↦ ?_⟩
  · obtain ⟨x, hx⟩ := answered_of_openOne ho
    exact absurd hx (h x)
  · obtain ⟨x, hx⟩ := answered_of_openOne ho
    cases hx

/-- **The word under a root at a prefix is the word at the end** when every message the end answers with the root
is answered with it at the prefix. -/
theorem wordUnder_take_eq' {T : PermutationTranscript} (hT : ¬ FreshBad PcsUse.stableBad T) {t : ℕ}
    (ht : t ≤ T.length) (shape : LeanPcs.Shape) {r : Digest320}
    (hrk : ∀ z, PcsUse.shakeAt T z = some r → PcsUse.shakeAt (T.take t) z = some r) :
    LeanPcs.wordUnder (answersOf (T.take t)) shape r = LeanPcs.wordUnder (answersOf T) shape r := by
  have hmono : ∀ x v, PcsUse.shakeAt (T.take t) x = some v → PcsUse.shakeAt T x = some v :=
    fun _ _ h ↦ PcsUse.answersOf_take_end hT h
  unfold LeanPcs.wordUnder Rom.extract
  funext p
  show Rom.pickLeaf _ _ = Rom.pickLeaf _ _
  congr 1
  funext o
  refine propext ⟨Rom.openOne_mono hmono, fun h ↦ ?_⟩
  rw [Rom.openOne_eq_some_true_iff] at h ⊢
  obtain ⟨hw, hl, ld, hld, hc⟩ := h
  obtain ⟨hc', hldk⟩ := PcsUse.climb_known hT ht o.path ld p hc hrk
  exact ⟨hw, hl, ld, hldk _ hld, hc'⟩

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
      ← wordUnder_take_eq' hs hKT sh (known_of_named S R hf hb hi hc hkK hKT)] at hq
    exact Or.inl ⟨q, hq, rfl⟩
  · rw [wordUnder_of_unknown _ sh fun z hz ↦ hknown ⟨z, hz⟩] at hq
    exact Or.inr ⟨q, hq, rfl⟩

end Pi1.Sound.Chain

/-- info: 'Pi1.Sound.Chain.mem_candsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Chain.mem_candsOf

end
