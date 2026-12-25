module

public import Membership.Soundness.ChainBad
public import PcsUse.Chain

/-!
# The transcript off its bad answers

On a transcript with no bad answer (`allBad`) and no capacity collision (`PcsUse.CapBad`):

* a message answered at the end has a step at which it is first answered (`PcsUse.Chain.born_of_answer`), a chain
  message is born after the message whose state it starts with (`PcsUse.Chain.born_before`, as `allBad` holds
  `stateBad`), and that message is the one its state finds (`PcsUse.Chain.prevOf_eq`, as it holds `keccakBad`);
* the words under a root a chain message names, from the step that message is born on, are the words under it at
  the end (`known_of_named`: else the root was named before its tree, `rootBad`), so a word the extractor
  reads under it from any prefix of the transcript is among `candsOf` at that step (`mem_candsOf`).
-/

@[expose] public section

namespace Membership.Soundness

open PcsUse.Chain

open Spec Spec.Membership Spec.Field Spec.LeanIsa LeanPcs.Protocol
open PcsUse (Evals BadSet FreshBad answersOf)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320)

/-! ## Off the bad answers -/

section Bad

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop} {T : LeanPcs.PermutationTranscript}
  (hf : ¬ FreshBad (allBad bad₁ bad₂ bad₃t bad₃r) T)
include hf

theorem not_freshBad {X : BadSet} (hX : ∀ L m d, X L m d → allBad bad₁ bad₂ bad₃t bad₃r L m d) :
    ¬ FreshBad X T := fun h ↦ hf (freshBad_mono hX h)

theorem not_stable : ¬ FreshBad PcsUse.stableBad T :=
  not_freshBad hf fun _ _ _ h ↦ Or.inr (Or.inl h)

omit hf in
/-- `allBad` holds `stateBad`. -/
theorem allBad_of_state : ∀ H m d, stateBad H m d → allBad bad₁ bad₂ bad₃t bad₃r H m d :=
  fun _ _ _ h ↦ Or.inr (Or.inr (Or.inr (Or.inl h)))

omit hf in
/-- `allBad` holds `keccakBad`. -/
theorem allBad_of_keccak : ∀ H m d, PcsUse.keccakBad H m d → allBad bad₁ bad₂ bad₃t bad₃r H m d :=
  fun _ _ _ h ↦ Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- **A root a chain message names has its answers from that message's birth on**: a message the end answers with
the root is answered with it at every later prefix. -/
theorem known_of_named {x : Bytes} {d : Digest320} {k : ℕ} (hb : Born T (x ++ [LeanPcs.keccakTag]) d k)
    {r : Digest320} (hr : rootAt x = some r) {j : ℕ} (hkj : k ≤ j) (hjT : j ≤ T.length) :
    ∀ z, PcsUse.shakeAt T z = some r → PcsUse.shakeAt (T.take j) z = some r := by
  intro z hz
  rcases hzj : PcsUse.shakeAt (T.take j) z with _ | r'
  · exfalso
    obtain ⟨b, hjb, hbT, hb0, hb1⟩ := PcsUse.exists_birth hjT hzj (by
      show answersOf T (z ++ [LeanPcs.shakeTag]) ≠ none
      rw [show answersOf T (z ++ [LeanPcs.shakeTag]) = some r from hz]
      simp)
    obtain ⟨r'', hr''⟩ := Option.ne_none_iff_exists'.mp hb1
    have hrr : r'' = r := Option.some.inj ((PcsUse.answersOf_take_end hf hr'').symm.trans hz)
    subst hrr
    have hbz : Born T (z ++ [LeanPcs.shakeTag]) r'' b := ⟨hbT, hb0, hr''⟩
    have hkb : k < b := by
      rcases Nat.lt_or_eq_of_le (hkj.trans hjb) with h | h
      · exact h
      · subst h
        have e := PcsUse.eq_of_born_same hb.lt hb.before (by rw [hb.after]; simp) hb0 (by rw [hr'']; simp)
        have := congrArg List.getLast? e
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at this
        exact absurd (Option.some.inj this) (by decide)
    exact not_bad_of_born hf hbz (Or.inr (Or.inr (Or.inl ⟨_, born_mem hf hb hkb, by simpa using hr⟩)))
  · have := (PcsUse.answersOf_take_end hf hzj).symm.trans hz
    rw [Option.some.inj this]

/-- **The words the extractor reads under a named root** are among `candsOf` from the naming message's birth on. -/
theorem mem_candsOf {x : Bytes} {d : Digest320} {k : ℕ} (hb : Born T (x ++ [LeanPcs.keccakTag]) d k)
    {r : Digest320} (hr : rootAt x = some r) {j : ℕ} (hkj : k ≤ j) (hjT : j ≤ T.length) {log : Security.Rpm.Log} {tc :
      ℕ}
    (hlog : LeanPcs.commitQueries log = T.take tc) (htc : tc ≤ T.length) (shape : Spec.LeanPcs.Shape)
    (oodValue : E) {W : Vector K (2 ^ shape.n)} (hW : LeanPcs.pcsExtractor shape ⟨r, oodValue⟩ log = some W) :
    W ∈ candsOf shape (LeanPcs.pcsEvaluations (T.take j)) r := by
  obtain ⟨q, hq, rfl⟩ := PcsUse.pcsExtractor_mem_candidates hW
  have hw : LeanPcs.Protocol.Rpm.lookupEval (LeanPcs.commitEvals log) = answersOf (T.take tc) := by
    unfold LeanPcs.commitEvals
    rw [hlog]
    rfl
  rw [hw] at hq
  by_cases hknown : ∃ z, PcsUse.shakeAt (T.take tc) z = some r
  · obtain ⟨z, hz⟩ := hknown
    rw [PcsUse.wordUnder_take_eq (not_stable hf) htc shape hz,
      ← PcsUse.wordUnder_take_eq_of_known (not_stable hf) hjT shape (known_of_named hf hb hr hkj hjT)] at hq
    exact Or.inl ⟨q, hq, rfl⟩
  · rw [PcsUse.wordUnder_of_unknown _ shape fun z hz ↦ hknown ⟨z, hz⟩] at hq
    exact Or.inr ⟨q, hq, rfl⟩

end Bad

end Membership.Soundness

end
