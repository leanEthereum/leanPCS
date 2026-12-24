module

public import Membership.Soundness.ChainBad
public import PcsUse.Chain

/-!
# The transcript off its bad answers

On a transcript with no bad answer (`allBad`) and no capacity collision (`PcsUse.CapBad`):

* a message answered at the end has a step at which it is first answered (`born_of_answer`, `Born`), and the
  evaluations from then on hold it (`Born.mem`);
* a chain message is born after the message whose state it starts with (`born_before`: else a state was used before
  it was drawn, `stateBad`), and that message is the one its state finds (`prevOf_eq`: Keccak-256 does not collide);
* the words under a root a chain message names, from the step that message is born on, are the words under it at
  the end (`wordUnder_eq_of_named`: else the root was named before its tree, `rootBad`), so a word the extractor
  reads under it from any prefix of the transcript is among `candsOf` at that step (`mem_candsOf`).
-/

@[expose] public section

namespace Membership.Soundness

open PcsUse.Chain

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Evals BadSet FreshBad answersOf)
open LeanVM (PermutationTranscript)
open LeanPcs (Digest320)

/-! ## Off the bad answers -/

section Bad

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop} {T : PermutationTranscript}
  (hf : ¬ FreshBad (allBad bad₁ bad₂ bad₃t bad₃r) T)
include hf

theorem not_freshBad {X : BadSet} (hX : ∀ L m d, X L m d → allBad bad₁ bad₂ bad₃t bad₃r L m d) :
    ¬ FreshBad X T := fun h ↦ hf (freshBad_mono hX h)

theorem not_stable : ¬ FreshBad PcsUse.stableBad T :=
  not_freshBad hf fun _ _ _ h ↦ Or.inr (Or.inl h)

theorem not_keccak : ¬ FreshBad PcsUse.keccakBad T :=
  not_freshBad hf fun _ _ _ h ↦ Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- **A message answered at the end is born.** -/
theorem born_of_answer {m : Bytes} {d : Digest320} (h : answersOf T m = some d) : ∃ k, Born T m d k := by
  obtain ⟨k, hk, h0, h1⟩ := PcsUse.exists_birth_nil (by rw [h]; simp : answersOf T m ≠ none)
  obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp h1
  have := (PcsUse.answersOf_take_end hf hd').symm.trans h
  cases this
  exact ⟨k, hk, h0, hd'⟩

theorem Born.answer {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) : answersOf T m = some d :=
  PcsUse.answersOf_take_end hf hb.after

omit hf in
theorem Born.answer_le {m : Bytes} {d : Digest320} {k : ℕ} (hf : ¬ FreshBad (allBad bad₁ bad₂ bad₃t bad₃r) T)
    (hb : Born T m d k) {j : ℕ} (hj : k < j) : answersOf (T.take j) m = some d :=
  PcsUse.answersOf_take_le hf hb.after j hj

theorem Born.mem {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) {j : ℕ} (hj : k < j) :
    (m, d) ∈ LeanPcs.pcsEvaluations (T.take j) :=
  PcsUse.lookupEval_mem (Born.answer_le hf hb hj)

/-- **A bad answer at a birth is a bad answer of the transcript.** -/
theorem not_bad_of_born {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) :
    ¬ allBad bad₁ bad₂ bad₃t bad₃r (LeanPcs.pcsEvaluations (T.take k)) m d :=
  fun hB ↦ hf ⟨k, hb.lt, m, d, hb.after, Or.inl ⟨hb.before, hB⟩⟩

/-- **A chain message is born after the message whose state it starts with.** -/
theorem born_before {xp xn : Bytes} {dp dn : Digest320} {kp kn : ℕ}
    (hp : Born T (xp ++ [LeanPcs.keccakTag]) dp kp) (hn : Born T (xn ++ [LeanPcs.keccakTag]) dn kn)
    (hxn : 32 ≤ xn.length) (hs : xn.take 32 = stateOf dp) : kp < kn := by
  by_contra hle
  push Not at hle
  apply not_bad_of_born hf hp
  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
  have htake : (xn ++ [LeanPcs.keccakTag]).take 32 = stateOf dp := by
    rw [List.take_append_of_le_length hxn, hs]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl ⟨_, Born.mem hf hn hlt, htake⟩
  · subst heq
    have e := PcsUse.eq_of_born_same hp.lt hn.before (by rw [hn.after]; simp) hp.before (by rw [hp.after]; simp)
    exact Or.inr (e ▸ htake)

/-- **The message a state finds** is the one whose answer it is. -/
theorem prevOf_eq {xp : Bytes} {dp : Digest320} {kp : ℕ} (hp : Born T (xp ++ [LeanPcs.keccakTag]) dp kp)
    {j : ℕ} (hj : kp < j) :
    prevOf (LeanPcs.pcsEvaluations (T.take j)) (stateOf dp) = some (xp ++ [LeanPcs.keccakTag], dp) := by
  have hmem := Born.mem hf hp hj
  unfold prevOf
  rcases hq : List.find? (fun p ↦ p.1.getLast? == some LeanPcs.keccakTag && stateOf p.2 == stateOf dp)
    (LeanPcs.pcsEvaluations (T.take j)) with _ | q
  · rw [List.find?_eq_none] at hq
    exact (hq _ hmem (by simp)).elim
  · have hP := List.find?_some hq
    have hqm := List.mem_of_find?_eq_some hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hP
    have hqT : answersOf T q.1 = some q.2 :=
      PcsUse.answersOf_take_end hf (PcsUse.answersOf_of_mem (fun h ↦ hf (freshBad_of_take h)) hqm)
    have h1 : q.1 = xp ++ [LeanPcs.keccakTag] :=
      PcsUse.keccak_inj (not_keccak hf) (PcsUse.lookupEval_mem hqT) (PcsUse.lookupEval_mem (Born.answer hf hp)) hP.1
        (by simp [PcsUse.IsKeccakMsg]) (KeccakHash.digestBytes_injective hP.2)
    have h2 : q.2 = dp := by
      have := hqT.symm.trans (h1 ▸ Born.answer hf hp)
      exact Option.some.inj this
    rw [hq]
    exact congrArg some (Prod.ext h1 h2)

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
    exact not_bad_of_born hf hbz (Or.inr (Or.inr (Or.inl ⟨_, Born.mem hf hb hkb, by simpa using hr⟩)))
  · have := (PcsUse.answersOf_take_end hf hzj).symm.trans hz
    rw [Option.some.inj this]

/-- **The words the extractor reads under a named root** are among `candsOf` from the naming message's birth on. -/
theorem mem_candsOf {x : Bytes} {d : Digest320} {k : ℕ} (hb : Born T (x ++ [LeanPcs.keccakTag]) d k)
    {r : Digest320} (hr : rootAt x = some r) {j : ℕ} (hkj : k ≤ j) (hjT : j ≤ T.length) {log : Rpm.Log} {tc : ℕ}
    (hlog : LeanPcs.commitQueries log = T.take tc) (htc : tc ≤ T.length) (shape : LeanPcs.Shape)
    (oodValue : E) {W : Vector K (2 ^ shape.n)} (hW : LeanPcs.pcsExtractor shape ⟨r, oodValue⟩ log = some W) :
    W ∈ candsOf shape (LeanPcs.pcsEvaluations (T.take j)) r := by
  obtain ⟨q, hq, rfl⟩ := PcsUse.pcsExtractor_mem_candidates hW
  have hw : LeanVM.RpmVcv.lookupEval (LeanPcs.commitEvals log) = answersOf (T.take tc) := by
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

/-- info: 'Membership.Soundness.born_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.born_before

/-- info: 'Membership.Soundness.prevOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.prevOf_eq

/-- info: 'Membership.Soundness.known_of_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.known_of_named

/-- info: 'Membership.Soundness.mem_candsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.mem_candsOf

end
