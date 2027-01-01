-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi2.Chain.Words
public import PcsUse.Rate.Count
public import PcsUse.Rate.Fresh

/-!
# The transcript's bad rate answers, counted

**`ncard_allBad_le`**: the transcript's bad rate answers of a message, after `|H|` evaluations, number at most
`chainSum L B n + (2 |H| + 1) · 2^768 + (|H| + 1) · n · 2^768` (`stateBad`, `sameStateBad`: an answer's state, its
digest, fixes 320 of its 1088 bits; `rootBad`: so does a root its digest must be).
-/

open LeanPCS

@[expose] public section

open Security

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi2.Chain

open Spec LeanPcs.Protocol LeanPcs Spec.LeanPcs PcsUse.Rate Pi2.Rounds
open LeanPcs (PermutationTranscript)
open PcsUse (FreshBad answersOf)
open PcsUse.Chain (ncard_mono ncard_or_le ncard_exists_mem_le)

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
theorem ncard_stateBad_le (H : RateEvals) (m : Spec.Bytes) :
    {a | stateBad H m a}.ncard ≤ (H.length + 1) * 2 ^ 768 := by
  have h1 : {a | ∃ p ∈ H, p.1.take Spec.Chain.stateBytes = stateOfA a}.ncard ≤ H.length * 2 ^ 768 :=
    (ncard_mono fun a ⟨p, hp, he⟩ ↦ ⟨p, hp, he.symm⟩).trans
      (ncard_exists_mem_le (fun p a ↦ stateOfA a = p.1.take Spec.Chain.stateBytes) (fun _ ↦ ncard_stateOfA_eq_le _) H)
  have h2 : {a | m.take Spec.Chain.stateBytes = stateOfA a}.ncard ≤ 2 ^ 768 :=
    (ncard_mono fun a h ↦ h.symm).trans (ncard_stateOfA_eq_le (m.take Spec.Chain.stateBytes))
  refine (ncard_or_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

theorem ncard_shakeBad_le (H : RateEvals) (m : Spec.Bytes) :
    {a | sameStateBad H m a}.ncard ≤ H.length * 2 ^ 768 :=
  (ncard_mono (q := fun a ↦ ∃ p ∈ H, stateOfA a = stateOfA p.2) fun _ ⟨_, p, hp, _, _, he⟩ ↦ ⟨p, hp, he.symm⟩).trans
    (ncard_exists_mem_le _ (fun _ ↦ ncard_stateOfA_eq_le _) H)

theorem ncard_rootBad_le (H : RateEvals) (m : Spec.Bytes) :
    {a | rootBad S H m a}.ncard ≤ (H.length + 1) * (S.rounds.length * 2 ^ 768) := by
  have hround : ∀ (x : Spec.Bytes) (k : ℕ), {a : RateAns |
      ∃ sh cm, S.commit k x = some (sh, cm) ∧ cm.root = a.digest}.ncard ≤ 2 ^ 768 := fun x k ↦ by
    rcases hc : S.commit k x with _ | ⟨sh, cm⟩
    · have he : {a : RateAns | ∃ sh cm, (none : Option (Spec.LeanPcs.Shape × Spec.LeanPcs.Commitment)) = some (sh, cm) ∧
          cm.root = a.digest} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ⟨_, _, h, _⟩ ↦ by cases h
      rw [he, Set.ncard_empty]
      exact Nat.zero_le _
    · refine (ncard_mono fun a ⟨sh', cm', h, hr⟩ ↦ ?_).trans (ncard_digest_eq_le cm.root)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hr.symm
  have hp : ∀ x : Spec.Bytes, {a : RateAns | ∃ k < S.rounds.length,
      ∃ sh cm, S.commit k (x.dropLast.drop Spec.Chain.stateBytes) = some (sh, cm) ∧ cm.root = a.digest}.ncard ≤
        S.rounds.length * 2 ^ 768 := fun x ↦ by
    have := ncard_exists_mem_le _ (hround (x.dropLast.drop Spec.Chain.stateBytes)) (List.range S.rounds.length)
    rw [List.length_range] at this
    exact (ncard_mono fun a ⟨k, hk, hrest⟩ ↦ ⟨k, List.mem_range.mpr hk, hrest⟩).trans this
  have h := ncard_exists_mem_le _ hp (m :: H.map Prod.fst)
  rwa [List.length_cons, List.length_map] at h

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **The transcript's bad rate answers.** -/
theorem ncard_allBad_le {L B : ℕ → ℕ} (hL : ListBound S L)
    (hB : ∀ j < S.rounds.length, ∀ s p mm, p.length = j →
      {a : RateAns | ¬ R.pre s p mm ∧ R.post s p mm (S.chals j a)}.ncard ≤ B j)
    (H : RateEvals) (m : Spec.Bytes) :
    {a | allBad S R H m a}.ncard ≤
      chainSum L B S.rounds.length + (2 * H.length + 1) * 2 ^ 768 + (H.length + 1) * S.rounds.length * 2 ^ 768 := by
  have h1 : {a | chainBad S R H m a}.ncard ≤ chainSum L B S.rounds.length := by
    classical
    have := card_chainBad_le S R hL (fun j hj s p mm hp ↦ by
      rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
      exact hB j hj s p mm hp) H m
    rwa [← Set.ncard_coe_finset, Finset.coe_filter_univ] at this
  have e1 := ncard_or_le (chainBad S R H m) fun a ↦ stateBad H m a ∨ rootBad S H m a ∨ sameStateBad H m a
  have e2 := ncard_or_le (stateBad H m) fun a ↦ rootBad S H m a ∨ sameStateBad H m a
  have e3 := ncard_or_le (rootBad S H m) (sameStateBad H m)
  have h2 := ncard_stateBad_le H m
  have h3 := ncard_rootBad_le S H m
  have h4 := ncard_shakeBad_le H m
  change {a | chainBad S R H m a ∨ stateBad H m a ∨ rootBad S H m a ∨ sameStateBad H m a}.ncard ≤ _
  nlinarith

end Pi2.Chain

end
