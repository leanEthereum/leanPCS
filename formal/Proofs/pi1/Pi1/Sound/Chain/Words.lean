-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from membership's
-- `Membership/Soundness/ChainWords.lean` (`known_of_named`, `mem_candsOf`), on rate answers and the chain's
-- commitments.
module

public import Pi1.Sound.Chain.Ood

/-!
# The extracted words are the chain's choices

On a transcript with no bad rate answer (`allBad`) and no unstable root (`PcsUse.stableBad`): the words under a root a
chain message names, from the step that message is born on, are the words under it at the end (`known_of_named`:
else the root was named before its tree or by that message itself, `rootBad`). Off the out-of-domain events too
(`oodBad`, `lateBad`), the words leanPCS's extractor reads under the commitment from any prefix of the transcript are
the sole survivor there, in one of the two readings (**`mem_survOf`**): its candidate fits the commitment's answer at
the message's birth (else a coordinate made it fit late, `lateBad`), and no other candidate does (else a coordinate
made two candidates agree, `collBad`, in a reading of the word at that step: the word read at the birth, unless the
root was found after that coordinate was asked, `oodRootBad`).
-/

@[expose] public section

namespace Pi1.Sound.Chain

open Spec Spec.Field LeanPcs.Protocol LeanPcs Spec.LeanPcs Pi1.Sound.Rate Pi1.Rounds
open LeanPcs (PermutationTranscript)
open LeanPcs.Protocol.Compile
open PcsUse (FreshBad answersOf)

/-- The digests of a prefix's rate evaluations are its evaluations. -/
theorem lookupEval_digests (T' : LeanPcs.PermutationTranscript) :
    LeanPcs.Protocol.Rpm.lookupEval (digests (rateEvals T')) = answersOf T' := by
  unfold digests
  rw [← pcsEvaluations_eq_map]
  rfl

/-- **The extractor's words are its sole survivor's.** -/
theorem extract_sole {sh : Spec.LeanPcs.Shape} {cm : Spec.LeanPcs.Commitment} {log : Security.Rpm.Log}
    {W : Vector K (2 ^ sh.n)} (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    ∃ q, LeanPcs.survivors sh.n sh.logInvRate (thr0 sh)
      (wordUnder (LeanPcs.Protocol.Rpm.lookupEval (LeanPcs.commitEvals log)) sh cm.root)
      (pointOf (LeanPcs.Protocol.Rpm.lookupEval (LeanPcs.commitEvals log)) sh.n cm.root) cm.oodValue = {q} ∧
      q.values = W := by
  unfold LeanPcs.pcsExtractor extractOn extractAt at hW
  split at hW
  · rename_i hex
    exact ⟨hex.choose, hex.choose_spec, Option.some.inj hW⟩
  · cases hW

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)
  {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T)
include hf

/-- **A root a chain message names has its answers from that message's birth on.** -/
theorem known_of_named {x : Spec.Bytes} {a : RateAns} {k : ℕ} (hb : Born T (x ++ [shakeTag]) a k)
    {i : ℕ} (hi : i < S.rounds.length) {sh : Spec.LeanPcs.Shape} {cm : Spec.LeanPcs.Commitment}
    (hc : S.commit i (x.drop Spec.Pi1.stateBytes) = some (sh, cm)) {Kt : ℕ} (hkK : k ≤ Kt) (hKT : Kt ≤ T.length) :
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
      show answersOf T (z ++ [shakeTag]) ≠ none
      rw [show answersOf T (z ++ [shakeTag]) = some cm.root from hz]
      simp)
    rw [← rate_none_iff] at hb0
    have hb1' : rateAnswersOf (T.take (b + 1)) (z ++ [shakeTag]) ≠ none := by
      rwa [ne_eq, rate_none_iff]
    obtain ⟨az, haz⟩ := Option.ne_none_iff_exists'.mp hb1'
    have hbz : Born T (z ++ [shakeTag]) az b := ⟨hbT, hb0, haz⟩
    have hd : az.digest = cm.root := hzr (t := b + 1) (by rw [PcsUse.shakeAt, answersOf_eq_map, haz]; rfl)
    rcases Nat.lt_or_eq_of_le (hkK.trans hKb) with hkb | hkb
    · refine not_bad_of_born S R hf hbz (Or.inr (Or.inr (Or.inl ⟨_, List.mem_cons_of_mem _
        (List.mem_map_of_mem (f := Prod.fst) (hb.mem hkb)), i, hi, sh, cm, ?_, hd.symm⟩)))
      simpa using hc
    · subst hkb
      have e := eq_of_born_same hb hbz
      refine not_bad_of_born S R hf hbz (Or.inr (Or.inr (Or.inl ⟨_, List.mem_cons_self, i, hi, sh, cm, ?_, hd.symm⟩)))
      rw [← e]
      simpa using hc
  · exact congrArg some (hzr hzj)

/-- **The words the extractor reads under a named commitment** are the chain's choices there, from the naming
message's birth on. -/
theorem mem_survOf (hod : ¬ FreshRateBad (oodBad S) T) (hl : ¬ FreshRateBad (lateBad S) T)
    (hs : ¬ FreshBad PcsUse.stableBad T) {Lb nmax : ℕ} (hsb : ShapesBound S Lb nmax) {x : Spec.Bytes} {a : RateAns}
    {k : ℕ} (hb : Born T (x ++ [shakeTag]) a k) {i : ℕ} (hi : i < S.rounds.length) {sh : Spec.LeanPcs.Shape}
    {cm : Spec.LeanPcs.Commitment} (hc : S.commit i (x.drop Spec.Pi1.stateBytes) = some (sh, cm)) {Kt : ℕ}
    (hkK : k ≤ Kt) (hKT : Kt ≤ T.length) {log : Security.Rpm.Log}
    {tc : ℕ} (hlog : LeanPcs.commitQueries log = T.take tc) (htc : tc ≤ T.length) {W : Vector K (2 ^ sh.n)}
    (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    W ∈ survOf sh (rateEvals (T.take Kt)) cm := by
  have hsh : sh ∈ S.shapes := hsb.1 i hi _ sh cm hc
  have hn : sh.n < 256 := n_lt_of_valid (hsb.2 sh hsh).1
  set r := cm.root with hr
  set v := cm.oodValue with hv
  set P : ℕ → List (Option E) := fun t ↦ pointOf (answersOf (T.take t)) sh.n r with hP
  have hev : ∀ t, ansOf (rateEvals (T.take t)) = answersOf (T.take t) := fun t ↦ lookupEval_digests _
  have hw : LeanPcs.Protocol.Rpm.lookupEval (LeanPcs.commitEvals log) = answersOf (T.take tc) := by
    unfold LeanPcs.commitEvals
    rw [hlog]
    rfl
  obtain ⟨q, hq, rfl⟩ := extract_sole hW
  rw [hw] at hq
  have hqm : q ∈ LeanPcs.survivors sh.n sh.logInvRate (thr0 sh) (wordUnder (answersOf (T.take tc)) sh r) (P tc) v := by
    rw [hq]
    rfl
  -- the message's birth is before every out-of-domain message's it is compared with
  have hbefore : ∀ {s b} {a' : RateAns}, Born T (oodMsg sh.n r b) a' s → k ≤ s → k < s := fun {s b a'} hb' hks ↦ by
    rcases Nat.lt_or_eq_of_le hks with h | rfl
    · exact h
    · exact absurd (eq_of_born_same hb' hb) (oodMsg_ne _ _ _ _)
  -- the reading `Wd`: the word the extractor read, a reading at every later step and at every earlier coordinate's
  obtain ⟨Wd, hWtc, hlate, hearly, htarget⟩ : ∃ Wd : Spec.Prover.Word, wordUnder (answersOf (T.take tc)) sh r = Wd ∧
      (∀ s, Kt ≤ s → s ≤ T.length → Wd ∈ readings sh (rateEvals (T.take s)) r) ∧
      (∀ s b a', s < Kt → b < sh.n → Born T (oodMsg sh.n r b) a' s → Wd ∈ readings sh (rateEvals (T.take s)) r) ∧
      (∀ w, w ∈ soleOf sh Wd (P Kt) v → w ∈ survOf sh (rateEvals (T.take Kt)) cm) := by
    by_cases hknown : ∃ z, PcsUse.shakeAt (T.take tc) z = some r
    · obtain ⟨z, hz⟩ := hknown
      have hend := known_of_named S R hf hb hi hc hkK hKT
      have hzT : PcsUse.shakeAt T z = some r := PcsUse.answersOf_take_end hs hz
      have hwT : ∀ s, s ≤ T.length → (∃ z', PcsUse.shakeAt (T.take s) z' = some r) →
          wordUnder (answersOf (T.take s)) sh r = wordUnder (answersOf T) sh r := fun s hsT ⟨z', hz'⟩ ↦
        PcsUse.wordUnder_take_eq hs hsT sh hz'
      refine ⟨wordUnder (answersOf T) sh r, hwT tc htc ⟨z, hz⟩, fun s hKs hsT ↦ ?_, fun s b a' hsK hbn hb' ↦ ?_,
        fun w hw ↦ ?_⟩
      · refine List.mem_cons.mpr (Or.inl ?_)
        rw [hev, hwT s hsT ⟨z, answersOf_mono hKs (hend z hzT)⟩]
      · refine List.mem_cons.mpr (Or.inl ?_)
        rw [hev]
        by_cases hks : ∃ z', PcsUse.shakeAt (T.take s) z' = some r
        · exact (hwT s (by omega) hks).symm
        · exfalso
          -- the root is found between the coordinate's birth and `Kt`
          have hzK := hend z hzT
          have hzs : answersOf (T.take s) (z ++ [shakeTag]) = none := by
            rcases hzs : answersOf (T.take s) (z ++ [shakeTag]) with _ | r'
            · rfl
            · have := (answersOf_mono hsK.le hzs).symm.trans hzK
              exact absurd ⟨z, hzs.trans (by rw [Option.some.inj this])⟩ hks
          obtain ⟨s', hss', hs'T, hs'0, hs'1⟩ := PcsUse.exists_birth (by omega : s ≤ T.length) hzs
            (by rw [show answersOf T (z ++ [shakeTag]) = some r from hzT]; simp)
          rw [← rate_none_iff] at hs'0
          have hs'1' : rateAnswersOf (T.take (s' + 1)) (z ++ [shakeTag]) ≠ none := by
            rwa [ne_eq, rate_none_iff]
          obtain ⟨az, haz⟩ := Option.ne_none_iff_exists'.mp hs'1'
          have hbz : Born T (z ++ [shakeTag]) az s' := ⟨hs'T, hs'0, haz⟩
          have hd : az.digest = r := by
            have h1 : answersOf (T.take (s' + 1)) (z ++ [shakeTag]) = some az.digest := by
              rw [answersOf_eq_map, haz]; rfl
            exact Option.some.inj ((PcsUse.answersOf_take_end hs h1).symm.trans hzT)
          have hss : s < s' := by
            rcases Nat.lt_or_eq_of_le hss' with h | rfl
            · exact h
            · exact absurd (eq_of_born_same hb' hbz) (oodMsg_ne _ _ _ _)
          refine hod ⟨s', hs'T, _, az, haz, hs'0, Or.inr ⟨_, List.mem_map_of_mem (f := Prod.fst) (hb'.mem hss),
            sh.n, b, hn, by omega, ?_⟩⟩
          rw [hd]
      · refine Set.mem_union_left _ ?_
        have hK : wordUnder (ansOf (rateEvals (T.take Kt))) sh cm.root = wordUnder (answersOf T) sh r := by
          rw [hev]
          exact hwT Kt hKT ⟨z, hend z hzT⟩
        unfold soleOf at hw ⊢
        rw [hK, ptOf, hev]
        exact hw
    · have hnone : wordUnder (answersOf (T.take tc)) sh r = wordUnder (fun _ ↦ none) sh r :=
        PcsUse.wordUnder_of_unknown _ sh fun z hz ↦ hknown ⟨z, hz⟩
      refine ⟨_, hnone, fun s _ _ ↦ List.mem_cons_of_mem _ List.mem_cons_self,
        fun s _ _ _ _ _ ↦ List.mem_cons_of_mem _ List.mem_cons_self, fun w hw ↦ Set.mem_union_right _ ?_⟩
      unfold soleOf at hw ⊢
      rw [ptOf, hev]
      exact hw
  rw [hWtc] at hqm
  obtain ⟨hqc, hqf⟩ := hqm
  -- the candidate fits at `Kt`
  have hfit : FitsOn q (P Kt) v := by
    rcases Nat.le_total tc Kt with h | h
    · exact fitsOn_mono (ext_point h _ _) hqf
    · by_contra hnf
      obtain ⟨s, hKs, hstc, b, hb', a', hborn, -, hns, hs1⟩ :=
        point_transition (P := fun p ↦ FitsOn q p v) hn r h htc hnf hqf
      refine hl ⟨s, hborn.lt, _, a', hborn.after, hborn.before, ?_, ?_⟩
      · rw [hev, answersOf_eq_map, hborn.before]
        rfl
      refine ⟨_, List.mem_map_of_mem (f := Prod.fst) (hb.mem (hbefore hborn (hkK.trans hKs))), i, hi, sh, cm,
        ⟨by simp, by simpa using hc⟩, b, hb', rfl, Wd, hlate s hKs (by omega), q, hqc, ?_, ?_⟩
      · rw [ptOf, hev]
        exact hns
      · rw [ptOf, hev]
        exact hs1
  -- and is the only one there
  have huniq : LeanPcs.survivors sh.n sh.logInvRate (thr0 sh) Wd (P Kt) v = {q} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hqc, hfit⟩, fun q' ⟨hq'c, hq'f⟩ ↦ ?_⟩
    by_contra hne
    obtain ⟨s, -, hsK, b, hb', a', hborn, -, hns, hs1⟩ :=
      point_transition (P := fun p ↦ AgreeOn q' q p) hn r (Nat.zero_le Kt) hKT
        (by rw [point_zero]; exact not_agreeOn_replicate hne) (hq'f.agreeOn hfit)
    refine hod ⟨s, hborn.lt, _, a', hborn.after, hborn.before, Or.inl ⟨?_, sh, hsh, r, b, hb', rfl, Wd,
      hearly s b a' hsK hb' hborn, q', hq'c, q, hqc, ?_, ?_⟩⟩
    · rw [hev, answersOf_eq_map, hborn.before]
      rfl
    · rw [ptOf, hev]
      exact hns
    · rw [ptOf, hev]
      exact hs1
  exact htarget _ ⟨q, huniq, rfl⟩

end Pi1.Sound.Chain

end
