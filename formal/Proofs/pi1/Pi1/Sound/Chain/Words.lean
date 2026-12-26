-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Chain.Ood

/-!
# The extracted words are the chain's choices

On a transcript with no bad rate answer (`allBad`) and no unstable root (`PcsUse.stableBad`): the words under a root a
chain message names, from the step that message is born on, are the words under it at the end (`known_of_named`:
else the root was named before its tree or by that message itself, `rootBad`). Off the out-of-domain events too
(`oodBad`, `lateBad`), the words leanPCS's extractor reads under the commitment from any prefix of the transcript are
the chain's choices there (**`mem_survOf`**, `PcsUse.Ood.mem_survOf`).
-/

@[expose] public section

namespace Pi1.Sound.Chain

open Spec Spec.Field LeanPcs.Protocol LeanPcs Spec.LeanPcs Pi1.Sound.Rate Pi1.Rounds
open PcsUse (FreshBad)

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)
  {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T)
include hf

/-- **A root a chain message names has its answers from that message's birth on.** -/
theorem known_of_named (hs : ¬ FreshBad PcsUse.stableBad T) {x : Spec.Bytes} {a : RateAns} {k : ℕ}
    (hb : Born T (x ++ [shakeTag]) a k) {i : ℕ} (hi : i < S.rounds.length) {sh : Spec.LeanPcs.Shape}
    {cm : Spec.LeanPcs.Commitment} (hc : S.commit i (x.drop Spec.Pi1.stateBytes) = some (sh, cm)) {Kt : ℕ}
    (hkK : k ≤ Kt) (hKT : Kt ≤ T.length) :
    ∀ z, PcsUse.shakeAt T z = some cm.root → PcsUse.shakeAt (T.take Kt) z = some cm.root :=
  PcsUse.Ood.known_of_named hs hkK hKT fun z s hks hbz ↦ by
    obtain ⟨az, ⟨hzT, hz0, hz1⟩, hd⟩ := PcsUse.Ood.kBorn_of_born rateKit hbz
    have hbz' : Born T (z ++ [shakeTag]) az s := ⟨hzT, hz0, hz1⟩
    have hroot : ∀ y ∈ (z ++ [shakeTag]) :: (rateEvals (T.take s)).map Prod.fst, y = x ++ [shakeTag] →
        rootBad S (rateEvals (T.take s)) (z ++ [shakeTag]) az :=
      fun y hy he ↦ ⟨y, hy, i, hi, sh, cm, by rw [he]; simpa using hc, hd.symm⟩
    rcases Nat.lt_or_eq_of_le hks with hks | rfl
    · exact not_bad_of_born S R hf hbz' (Or.inr (Or.inr (Or.inl
        (hroot _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.fst) (hb.mem hks))) rfl))))
    · exact not_bad_of_born S R hf hbz' (Or.inr (Or.inr (Or.inl (hroot _ List.mem_cons_self
        (eq_of_born_same hb hbz').symm))))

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
  exact PcsUse.Ood.mem_survOf rateKit (named S) (List.range S.rounds.length) S.shapes hs
    (fun m a s hb hbad ↦ hod ⟨s, hb.1, m, a, hb.2.2, hb.2.1, hbad⟩)
    (fun m a s hb hbad ↦ hl ⟨s, hb.1, m, a, hb.2.2, hb.2.1, hbad⟩) hb.digest (List.mem_range.mpr hi)
    (by simpa [named] using hc) hsh (hsb.2 sh hsh).1.n_lt hkK hKT (known_of_named S R hf hs hb hi hc hkK hKT) hlog
    htc hW

end Pi1.Sound.Chain

end
