-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Lifted from membership's
-- `Membership/Soundness/{ChainBad,ChainWords}.lean` and π1's `Pi1/Sound/Chain/Words.lean`, now its instances.
module

public import PcsUse.TranscriptChain
public import LeanPcs.Params.Deployed
public import LeanPcs.Sound.PcsExtractor

/-!
# The words under a commitment along a Fiat–Shamir chain

A chain message names a commitment, its root alone: leanPCS's opening analyses level `0` in the unique-decoding
regime, so the word under a root has at most one candidate, and the words leanPCS's extractor reads under the
commitment are that candidate's (`extract_sole`). A chain's choices (`survOf`) are the sole candidate in each of two
readings of the word under the root (by the answers known, by none): **at most two words** (`survOf_facts`).

**`mem_survOf`**: on a transcript whose words under known roots never change (`PcsUse.stableBad`), the words the
extractor reads under a commitment whose tree is known from step `j` on (`known_of_named`: else its root was named
before its tree) are the chain's choices at `j`.
-/

@[expose] public section

namespace PcsUse.Words

open Spec LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
open PcsUse (BadSet FreshBad answersOf)
open PcsUse.Chain (Born)
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)

/-! ## The chain's words -/

/-- A shape's candidates of a word, at level `0`'s threshold. -/
noncomputable abbrev candsW (sh : Spec.LeanPcs.Shape) (W : LeanVM.Protocol.Compile.Word) : Set (Column sh.n) :=
  EndToEnd.Candidates sh.n sh.logInvRate (LeanPcs.thr0 sh) W

/-- **The sole candidate's words**: the words of the one candidate of `W`, if there is exactly one. -/
def soleOf (shape : Spec.LeanPcs.Shape) (W : LeanVM.Protocol.Compile.Word) : Set (Vector K (2 ^ shape.n)) :=
  {w | ∃ q, candsW shape W = {q} ∧ q.values = w}

/-- **The words the extractor may read under a root**, as far as `A` answers: the sole candidate's of the word under
the root, and of the word under no answer. -/
noncomputable def survOf (shape : Spec.LeanPcs.Shape) (A : Bytes → Option Digest320) (r : Digest320) :
    Set (Vector K (2 ^ shape.n)) :=
  soleOf shape (LeanPcs.wordUnder A shape r) ∪ soleOf shape (LeanPcs.wordUnder (fun _ ↦ none) shape r)

/-- A sole candidate's words are at most one. -/
theorem soleOf_subsingleton (shape : Spec.LeanPcs.Shape) (W : LeanVM.Protocol.Compile.Word) :
    (soleOf shape W).Subsingleton := by
  rintro w ⟨q, hq, rfl⟩ w' ⟨q', hq', rfl⟩
  rw [hq] at hq'
  rw [Set.singleton_eq_singleton_iff.mp hq']

/-- **At most two words under a root.** -/
theorem survOf_facts (shape : Spec.LeanPcs.Shape) (A : Bytes → Option Digest320) (r : Digest320) :
    (survOf shape A r).Finite ∧ (survOf shape A r).ncard ≤ 2 := by
  have h : ∀ W, (soleOf shape W).Finite ∧ (soleOf shape W).ncard ≤ 1 := fun W ↦
    ⟨(soleOf_subsingleton _ _).finite, Set.ncard_le_one_iff_subsingleton.mpr (soleOf_subsingleton _ _)⟩
  obtain ⟨hf1, hn1⟩ := h (LeanPcs.wordUnder A shape r)
  obtain ⟨hf2, hn2⟩ := h (LeanPcs.wordUnder (fun _ ↦ none) shape r)
  exact ⟨hf1.union hf2, (Set.ncard_union_le _ _).trans (by omega)⟩

/-! ## The extractor's words -/

/-- **The extractor's words are the sole candidate's** of the word under the commitment's root, read from the log's
answers. -/
theorem extract_sole {sh : Spec.LeanPcs.Shape} {cm : Spec.LeanPcs.Commitment} {log : Rpm.Log}
    {W : Vector K (2 ^ sh.n)} (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    W ∈ soleOf sh (LeanPcs.wordUnder (Rpm.lookupEval (LeanPcs.commitEvals log)) sh cm.root) := by
  unfold LeanPcs.pcsExtractor LeanPcs.extractOn LeanPcs.extractAt at hW
  split at hW
  · rename_i hex
    exact ⟨hex.choose, hex.choose_spec, Option.some.inj hW⟩
  · cases hW

section Transcript

variable {T : PermutationTranscript}

/-- **A root named at step `k` has its answers from `k` on**, when no message born at `k` or later is answered with
it. -/
theorem known_of_named {Bad : BadSet} (hT : ¬ FreshBad Bad T) {r : Digest320} {k j : ℕ} (hkj : k ≤ j)
    (hjT : j ≤ T.length) (hroot : ∀ z s, k ≤ s → Born T (z ++ [LeanPcs.shakeTag]) r s → False) :
    ∀ z, PcsUse.shakeAt T z = some r → PcsUse.shakeAt (T.take j) z = some r := by
  intro z hz
  rcases hzj : PcsUse.shakeAt (T.take j) z with _ | r'
  · exfalso
    obtain ⟨s, hjs, hsT, hs0, hs1⟩ := PcsUse.exists_birth hjT hzj (by
      show answersOf T (z ++ [LeanPcs.shakeTag]) ≠ none
      rw [show answersOf T (z ++ [LeanPcs.shakeTag]) = some r from hz]
      simp)
    obtain ⟨r'', hr''⟩ := Option.ne_none_iff_exists'.mp hs1
    obtain rfl : r'' = r := Option.some.inj ((PcsUse.answersOf_take_end hT hr'').symm.trans hz)
    exact hroot z s (hkj.trans hjs) ⟨hsT, hs0, hr''⟩
  · exact (PcsUse.answersOf_take_end hT hzj).symm.trans hz

/-- **The words the extractor reads under a commitment** are the chain's choices at `j`, when the commitment's tree
is known from `j` on (`hend`) and the words under known roots never change. -/
theorem mem_survOf (hs : ¬ FreshBad PcsUse.stableBad T) {sh : Spec.LeanPcs.Shape} {cm : Spec.LeanPcs.Commitment}
    {j : ℕ} (hjT : j ≤ T.length)
    (hend : ∀ z, PcsUse.shakeAt T z = some cm.root → PcsUse.shakeAt (T.take j) z = some cm.root)
    {log : Rpm.Log} {tc : ℕ} (hlog : LeanPcs.commitQueries log = T.take tc) (htc : tc ≤ T.length)
    {W : Vector K (2 ^ sh.n)} (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    W ∈ survOf sh (answersOf (T.take j)) cm.root := by
  have hw : Rpm.lookupEval (LeanPcs.commitEvals log) = answersOf (T.take tc) := by
    unfold LeanPcs.commitEvals
    rw [hlog]
    rfl
  have hq := extract_sole hW
  rw [hw] at hq
  by_cases hknown : ∃ z, PcsUse.shakeAt (T.take tc) z = some cm.root
  · obtain ⟨z, hz⟩ := hknown
    have hzT : PcsUse.shakeAt T z = some cm.root := PcsUse.answersOf_take_end hs hz
    refine Set.mem_union_left _ ?_
    rw [PcsUse.wordUnder_take_eq hs htc sh hz, ← PcsUse.wordUnder_take_eq hs hjT sh (hend z hzT)] at hq
    exact hq
  · refine Set.mem_union_right _ ?_
    rwa [PcsUse.wordUnder_of_unknown _ sh fun z hz ↦ hknown ⟨z, hz⟩] at hq

end Transcript

end PcsUse.Words

end
