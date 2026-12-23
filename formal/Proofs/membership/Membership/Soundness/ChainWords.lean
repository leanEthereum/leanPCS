module

public import Membership.Soundness.ChainBad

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

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Evals BadSet FreshBad answersOf)
open LeanVM (PermutationTranscript)
open LeanPcs (Digest320)

/-! ## Words under a root -/

section Words

open LeanVM.Protocol.Compile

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
is answered with it at the prefix (`PcsUse.wordUnder_take_eq`'s argument). -/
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

end Words

/-! ## Off the bad answers -/

theorem freshBad_mono {B B' : BadSet} (h : ∀ L m d, B L m d → B' L m d) {T : PermutationTranscript}
    (hB : FreshBad B T) : FreshBad B' T := by
  obtain ⟨t, ht, m, d, hd, h'⟩ := hB
  refine ⟨t, ht, m, d, hd, h'.imp (fun h'' ↦ ⟨h''.1, h _ _ _ h''.2⟩) id⟩

theorem freshBad_of_take {B : BadSet} {T : PermutationTranscript} {j : ℕ} (hB : FreshBad B (T.take j)) :
    FreshBad B T := by
  obtain ⟨t, ht, m, d, hd, h'⟩ := hB
  have htj : t < j := lt_of_lt_of_le ht (by simp)
  have htT : t < T.length := lt_of_lt_of_le ht (by simp)
  rw [List.take_take, Nat.min_eq_left (by omega)] at hd
  rw [List.take_take, Nat.min_eq_left (by omega)] at h'
  exact ⟨t, htT, m, d, hd, h'⟩

/-- **A message first answered at step `k`**, with the answer `d`. -/
structure Born (T : PermutationTranscript) (m : Bytes) (d : Digest320) (k : ℕ) : Prop where
  lt : k < T.length
  before : answersOf (T.take k) m = none
  after : answersOf (T.take (k + 1)) m = some d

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
  PcsUse.lookupEval_mem (hb.answer_le hf hj)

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
  · exact Or.inl ⟨_, hn.mem hf hlt, htake⟩
  · subst heq
    have e := PcsUse.eq_of_born_same hp.lt hn.before (by rw [hn.after]; simp) hp.before (by rw [hp.after]; simp)
    exact Or.inr (e ▸ htake)

/-- **The message a state finds** is the one whose answer it is. -/
theorem prevOf_eq {xp : Bytes} {dp : Digest320} {kp : ℕ} (hp : Born T (xp ++ [LeanPcs.keccakTag]) dp kp)
    {j : ℕ} (hj : kp < j) :
    prevOf (LeanPcs.pcsEvaluations (T.take j)) (stateOf dp) = some (xp ++ [LeanPcs.keccakTag], dp) := by
  have hmem := hp.mem hf hj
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
      PcsUse.keccak_inj (not_keccak hf) (PcsUse.lookupEval_mem hqT) (PcsUse.lookupEval_mem (hp.answer hf)) hP.1
        (by simp [PcsUse.IsKeccakMsg]) (KeccakHash.digestBytes_injective hP.2)
    have h2 : q.2 = dp := by
      have := hqT.symm.trans (h1 ▸ hp.answer hf)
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
    exact not_bad_of_born hf hbz (Or.inr (Or.inr (Or.inl ⟨_, hb.mem hf hkb, by simpa using hr⟩)))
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
      ← wordUnder_take_eq' (not_stable hf) hjT shape (known_of_named hf hb hr hkj hjT)] at hq
    exact Or.inl ⟨q, hq, rfl⟩
  · rw [wordUnder_of_unknown _ shape fun z hz ↦ hknown ⟨z, hz⟩] at hq
    exact Or.inr ⟨q, hq, rfl⟩

end Bad

end Membership.Soundness

/-- info: 'Membership.Soundness.wordUnder_of_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.wordUnder_of_unknown

/-- info: 'Membership.Soundness.wordUnder_take_eq'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.wordUnder_take_eq'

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
