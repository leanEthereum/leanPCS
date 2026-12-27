-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/ChainWords.lean`, for v5p at `2^23` rows and any circuit.
module

public import Plain.Soundness.ChainBad
public import PcsUse.TranscriptChain

/-!
# The transcript off its bad answers

On a transcript with no bad answer (`allBad`) and no capacity collision (`PcsUse.CapBad`):

* a message answered at the end has a step at which it is first answered (`PcsUse.Chain.born_of_answer`), a chain
  message is born after the message whose state it starts with (`PcsUse.TranscriptChain.born_before`), and that message
  is the one its state finds (`PcsUse.TranscriptChain.prevOf_eq`), as `allBad` holds `stateBad`;
* the words under a root a chain message names, from the step that message is born on, are the words under it at
  the end (`known_of_named`: else the root was named before its tree, `rootBad`);
* so, off the late fits too (`lateBad`), the words the extractor reads under a named commitment from any prefix of the
  transcript are the sole survivor there, in one of the two readings (`mem_survOf`, `PcsUse.Ood.mem_survOf`).
-/

@[expose] public section

namespace Plain.Soundness

open PcsUse.Chain (Born born_mem not_bad_of_born freshBad_mono)
open PcsUse.TranscriptChain (stateBad)

open Spec Spec.Membership Spec.Field LeanPcs.Protocol
open Membership.Soundness (rootAt oodAt survOf memNamed memNamed_tagged)
open PcsUse (BadSet FreshBad)
open Spec.LeanPcs (Digest320)

/-! ## Off the bad answers -/

section Bad

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshBad (allBad bad₁ bad₂) T)
include hf

theorem not_freshBad {X : BadSet} (hX : ∀ L m d, X L m d → allBad bad₁ bad₂ L m d) :
    ¬ FreshBad X T := fun h ↦ hf (freshBad_mono hX h)

theorem not_stable : ¬ FreshBad PcsUse.stableBad T :=
  not_freshBad hf fun _ _ _ h ↦ Or.inr (Or.inl h)

omit hf in
/-- `allBad` holds `stateBad`. -/
theorem allBad_of_state : ∀ H m d, stateBad H m d → allBad bad₁ bad₂ H m d :=
  fun _ _ _ h ↦ Or.inr (Or.inr (Or.inr (Or.inl h)))

omit hf in
/-- `allBad` holds `oodBad`. -/
theorem allBad_of_ood : ∀ H m d, oodBad H m d → allBad bad₁ bad₂ H m d :=
  fun _ _ _ h ↦ Or.inr (Or.inr (Or.inr (Or.inr h)))


/-- **A root a chain message names has its answers from that message's birth on**: a message the end answers with
the root is answered with it at every later prefix (else the root was named before its tree, `rootBad`). -/
theorem known_of_named {x : Bytes} {d : Digest320} {k : ℕ} (hb : Born T (x ++ [LeanPcs.chainTag]) d k)
    {r : Digest320} (hr : rootAt x = some r) {j : ℕ} (hkj : k ≤ j) (hjT : j ≤ T.length) :
    ∀ z, PcsUse.shakeAt T z = some r → PcsUse.shakeAt (T.take j) z = some r :=
  PcsUse.Ood.known_of_named hf hkj hjT fun z s hks hbz ↦ by
    rcases Nat.lt_or_eq_of_le hks with hks | rfl
    · exact not_bad_of_born hf hbz (Or.inr (Or.inr (Or.inl (Or.inl ⟨_, born_mem hf hb hks, by simpa using hr⟩))))
    · have e := PcsUse.eq_of_born_same hb.lt hb.before (by rw [hb.after]; simp) hbz.before (by rw [hbz.after]; simp)
      exact not_bad_of_born hf hbz (Or.inr (Or.inr (Or.inl (Or.inr (by rw [← e]; simpa using hr)))))

/-- **The words the extractor reads under a named commitment** are the sole survivor's there, from the naming
message's birth on (`PcsUse.Ood.mem_survOf`). -/
theorem mem_survOf (hl : ¬ FreshBad lateBad T) {x : Bytes} {d : Digest320} {k : ℕ}
    (hb : Born T (x ++ [LeanPcs.chainTag]) d k) (hx : x.length = 104) {sh : Spec.LeanPcs.Shape}
    (hsh : sh ∈ memShapes) {r : Digest320} (hr : rootAt x = some r) {j : ℕ} (hkj : k ≤ j) (hjT : j ≤ T.length)
    {log : Security.Rpm.Log} {tc : ℕ} (hlog : LeanPcs.commitQueries log = T.take tc) (htc : tc ≤ T.length)
    {W : Vector K (2 ^ sh.n)} (hW : LeanPcs.pcsExtractor sh ⟨r, oodAt x⟩ log = some W) :
    W ∈ survOf sh (LeanPcs.pcsEvaluations (T.take j)) r (oodAt x) :=
  PcsUse.Ood.mem_survOf PcsUse.Ood.digestKit memNamed memShapes memShapes (not_stable hf)
    (fun m a s hb hbad ↦ hf ⟨s, hb.1, m, a, hb.2.2, Or.inl ⟨hb.2.1, allBad_of_ood _ _ _ hbad⟩⟩)
    (fun m a s hb hbad ↦ hl ⟨s, hb.1, m, a, hb.2.2, Or.inl ⟨hb.2.1, hbad⟩⟩) hb hsh (memNamed_tagged hx hr sh) hsh
    (memShapes_facts hsh).1.n_lt hkj hjT (known_of_named hf hb hr hkj hjT) hlog htc hW

end Bad

end Plain.Soundness

end
