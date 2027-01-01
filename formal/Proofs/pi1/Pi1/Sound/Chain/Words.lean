-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Chain.Core

/-!
# The extracted words are the chain's choices

On a transcript with no bad rate answer (`allBad`) and no unstable root (`PcsUse.stableBad`): the words under a root a
chain message names, from the step that message is born on, are the words under it at the end (`known_of_named`:
else the root was named before its tree or by that message itself, `rootBad`). So the words leanPCS's extractor reads
under the commitment from any prefix of the transcript are the chain's choices there (**`mem_survOf`**,
`PcsUse.Words.mem_survOf`: the sole candidate of the word under the root, leanPCS's level `0` being in the
unique-decoding regime, in one of its two readings).
-/

@[expose] public section

namespace Pi1.Sound.Chain

open Spec LeanVM.Parameters LeanPcs.Protocol LeanPcs Spec.LeanPcs PcsUse.Rate Pi1.Rounds LeanVM.Protocol
open PcsUse (FreshBad)

/-- A rate birth is a birth of its digest. -/
theorem Born.digest {T : LeanVM.PermutationTranscript} {m : Bytes} {a : RateAns} {k : ℕ} (hb : Born T m a k) :
    PcsUse.Chain.Born T m a.digest k :=
  ⟨hb.lt, (rate_none_iff _ _).mp hb.before, by rw [answersOf_eq_map, hb.after]; rfl⟩

/-- A digest birth is the birth of a rate answer of that digest. -/
theorem kBorn_of_born {T : LeanVM.PermutationTranscript} {m : Bytes} {d : Digest320} {k : ℕ}
    (hb : PcsUse.Chain.Born T m d k) : ∃ a : RateAns, Born T m a k ∧ a.digest = d := by
  obtain ⟨hk, h0, h1⟩ := hb
  rw [answersOf_eq_map, Option.map_eq_some_iff] at h1
  obtain ⟨a, ha, hd⟩ := h1
  exact ⟨a, ⟨hk, (rate_none_iff _ _).mpr h0, ha⟩, hd⟩

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)
  {T : LeanVM.PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T)
include hf

/-- **A root a chain message names has its answers from that message's birth on.** -/
theorem known_of_named (hs : ¬ FreshBad PcsUse.stableBad T) {x : Spec.Bytes} {a : RateAns} {k : ℕ}
    (hb : Born T (x ++ [chainTag]) a k) {i : ℕ} (hi : i < S.rounds.length) {sh : Spec.LeanPcs.Shape}
    {cm : Spec.LeanPcs.Commitment} (hc : S.commit i (x.drop Spec.Pi1.stateBytes) = some (sh, cm)) {Kt : ℕ}
    (hkK : k ≤ Kt) (hKT : Kt ≤ T.length) :
    ∀ z, PcsUse.shakeAt T z = some cm.root → PcsUse.shakeAt (T.take Kt) z = some cm.root :=
  PcsUse.Words.known_of_named hs hkK hKT fun z s hks hbz ↦ by
    obtain ⟨az, ⟨hzT, hz0, hz1⟩, hd⟩ := kBorn_of_born hbz
    have hbz' : Born T (z ++ [shakeTag]) az s := ⟨hzT, hz0, hz1⟩
    have hroot : ∀ y ∈ (z ++ [shakeTag]) :: (rateEvals (T.take s)).map Prod.fst, y = x ++ [chainTag] →
        rootBad S (rateEvals (T.take s)) (z ++ [shakeTag]) az :=
      fun y hy he ↦ ⟨y, hy, i, hi, sh, cm, by rw [he]; simpa using hc, hd.symm⟩
    rcases Nat.lt_or_eq_of_le hks with hks | rfl
    · exact not_bad_of_born S R hf hbz' (Or.inr (Or.inr (Or.inl
        (hroot _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.fst) (hb.mem hks))) rfl))))
    · exact not_bad_of_born S R hf hbz' (Or.inr (Or.inr (Or.inl (hroot _ List.mem_cons_self
        (eq_of_born_same hb hbz').symm))))

/-- **The words the extractor reads under a named commitment** are the chain's choices there, from the naming
message's birth on. -/
theorem mem_survOf (hs : ¬ FreshBad PcsUse.stableBad T) {x : Spec.Bytes} {a : RateAns}
    {k : ℕ} (hb : Born T (x ++ [chainTag]) a k) {i : ℕ} (hi : i < S.rounds.length) {sh : Spec.LeanPcs.Shape}
    {cm : Spec.LeanPcs.Commitment} (hc : S.commit i (x.drop Spec.Pi1.stateBytes) = some (sh, cm)) {Kt : ℕ}
    (hkK : k ≤ Kt) (hKT : Kt ≤ T.length) {log : Rpm.Log}
    {tc : ℕ} (hlog : LeanPcs.commitQueries log = T.take tc) (htc : tc ≤ T.length) {W : Vector K (2 ^ sh.n)}
    (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    W ∈ survOf sh (rateEvals (T.take Kt)) cm := by
  show W ∈ PcsUse.Words.survOf sh (ansOf (rateEvals (T.take Kt))) cm.root
  simp only [ansOf, lookupEval_digests]
  exact PcsUse.Words.mem_survOf hs hKT (known_of_named S R hf hs hb hi hc hkK hKT) hlog htc hW

end Pi1.Sound.Chain

end
