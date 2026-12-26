-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Generalises membership's
-- `Membership/Soundness/{ChainBad,ChainWords}.lean` to `n` rounds and rate answers.
module

public import Pi1.Sound.Chain.Count
public import PcsUse.Sponge
public import PcsUse.Stable

/-!
# The chain off its bad answers

**The transcript's bad rate answers** (`allBad`): the chain's (`chainBad`), a state used before it is drawn
(`stateBad`), a root named before its tree or by its own message (`rootBad`), and two chain messages of one state
(`sameStateBad`).

**`not_lostWon`** (`Pi1.Sound.Chain.Main`): on a transcript with none of them, none of the out-of-domain events
(`Pi1.Sound.Chain.Ood`) and no unstable root (`PcsUse.stableBad`), a chain of the
transcript (`ChainIn`: a label, then messages each starting with the state its predecessor's answer leaves) read with
the words leanPCS's extractor reads under its commitments from a prefix of the transcript is not lost at the start and
won at the end. For the round `j` the round-by-round argument finds (`RbrPiop.exists_bad_of_lostWon`), at the step
round `j`'s message is first answered: the messages before it and the label are born before it (`born_before`) and
its walk back finds them (`walk_eq`); the extracted words are the choices there (`mem_survOf`); so its
answer is in `BadAt j`.
-/

@[expose] public section

namespace Pi1.Sound.Chain

open Spec Spec.Field LeanPcs.Protocol LeanPcs Pi1.Sound.Rate Pi1.Rounds LeanPcs.Field
open LeanPcs (PermutationTranscript)
open PcsUse (FreshBad answersOf)

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)

/-! ## The bad answers -/

/-- **A state used before it is drawn**: an earlier message, or the message, starts with the answer's state. -/
def stateBad : RateBadSet := fun H m a ↦
  (∃ p ∈ H, p.1.take Spec.Pi1.stateBytes = stateOfA a) ∨ m.take Spec.Pi1.stateBytes = stateOfA a

/-- **A root named before its tree**: the answer's digest is a root an earlier chain message, or the message itself,
names. -/
def rootBad : RateBadSet := fun H m a ↦
  ∃ x ∈ m :: H.map Prod.fst, ∃ k < S.rounds.length, ∃ sh cm,
    S.commit k (x.dropLast.drop Spec.Pi1.stateBytes) = some (sh, cm) ∧ cm.root = a.digest

/-- **Two chain messages of one state.** -/
def sameStateBad : RateBadSet := fun H m a ↦
  m.getLast? = some chainTag ∧ ∃ p ∈ H, p.1 ≠ m ∧ p.1.getLast? = some chainTag ∧ stateOfA p.2 = stateOfA a

/-- **The transcript's bad rate answers.** -/
def allBad : RateBadSet := fun H m a ↦ chainBad S R H m a ∨ stateBad H m a ∨ rootBad S H m a ∨ sameStateBad H m a

/-! ## Births -/

/-- A message has no rate answer exactly when it has no digest answer. -/
theorem rate_none_iff (T : LeanPcs.PermutationTranscript) (m : Bytes) : rateAnswersOf T m = none ↔ answersOf T m =
    none := by
  rw [answersOf_eq_map, Option.map_eq_none_iff]

/-- **A message first answered at step `k`**, with the rate answer `a`. -/
structure Born (T : LeanPcs.PermutationTranscript) (m : Bytes) (a : RateAns) (k : ℕ) : Prop where
  lt : k < T.length
  before : rateAnswersOf (T.take k) m = none
  after : rateAnswersOf (T.take (k + 1)) m = some a

/-- A message with a rate answer was born at some step `k`. -/
theorem born_of_answer {T : LeanPcs.PermutationTranscript} {m : Bytes} {a : RateAns} (h : rateAnswersOf T m = some a) :
    ∃ k, Born T m a k := by
  obtain ⟨k, hk, h0, h1⟩ := PcsUse.exists_birth_nil (T := T) (m := m) (by
    rw [ne_eq, ← rate_none_iff, h]; simp)
  rw [← rate_none_iff] at h0
  have h1' : rateAnswersOf (T.take (k + 1)) m ≠ none := by rwa [ne_eq, rate_none_iff]
  obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp h1'
  have := (rateAnswersOf_take_le ha').symm.trans h
  cases this
  exact ⟨k, hk, h0, ha'⟩

/-- A message born at `k` is an evaluation from `k + 1` on. -/
theorem Born.mem {T : LeanPcs.PermutationTranscript} {m : Bytes} {a : RateAns} {k : ℕ} (hb : Born T m a k) {K : ℕ}
    (hK : k < K) : (m, a) ∈ rateEvals (T.take K) := by
  have h : rateAnswersOf ((T.take K).take (k + 1)) m = some a := by
    rw [List.take_take, Nat.min_eq_left hK]
    exact hb.after
  exact PcsUse.lookupEval_mem (rateAnswersOf_take_le h)

theorem Born.answer {T : LeanPcs.PermutationTranscript} {m : Bytes} {a : RateAns} {k : ℕ} (hb : Born T m a k) :
    rateAnswersOf T m = some a :=
  rateAnswersOf_take_le hb.after

/-- **Two messages of one step are one.** -/
theorem eq_of_born_same {T : LeanPcs.PermutationTranscript} {m m' : Bytes} {a a' : RateAns} {k : ℕ} (hb : Born T m a k)
    (hb' : Born T m' a' k) : m = m' :=
  PcsUse.eq_of_born_same hb.lt ((rate_none_iff _ _).mp hb.before)
    (by rw [ne_eq, ← rate_none_iff, hb.after]; simp) ((rate_none_iff _ _).mp hb'.before)
    (by rw [ne_eq, ← rate_none_iff, hb'.after]; simp)

section Off

variable {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T)
include hf

/-- A message born at step `k` has an answer that is not bad for the evaluations before `k`. -/
theorem not_bad_of_born {m : Bytes} {a : RateAns} {k : ℕ} (hb : Born T m a k) :
    ¬ allBad S R (rateEvals (T.take k)) m a :=
  fun hB ↦ hf ⟨k, hb.lt, m, a, hb.after, hb.before, hB⟩

/-- **Chain messages of one state are one.** -/
theorem chain_inj {m m' : Bytes} {a a' : RateAns} (hm : rateAnswersOf T m = some a)
    (hm' : rateAnswersOf T m' = some a') (hk : m.getLast? = some chainTag) (hk' : m'.getLast? = some chainTag)
    (hs : stateOfA a = stateOfA a') : m = m' := by
  by_contra hne
  obtain ⟨k, hb⟩ := born_of_answer hm
  obtain ⟨k', hb'⟩ := born_of_answer hm'
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact not_bad_of_born S R hf hb' (Or.inr (Or.inr (Or.inr ⟨hk', _, hb.mem hlt, hne, hk, hs⟩)))
  · subst heq
    exact hne (eq_of_born_same hb hb')
  · exact not_bad_of_born S R hf hb (Or.inr (Or.inr (Or.inr ⟨hk, _, hb'.mem hgt, Ne.symm hne, hk', hs.symm⟩)))

/-- **A chain message is born after the message whose state it starts with.** -/
theorem born_before {xp xn : Bytes} {ap an : RateAns} {kp kn : ℕ} (hp : Born T xp ap kp) (hn : Born T xn an kn)
    (hs : xn.take Spec.Pi1.stateBytes = stateOfA ap) : kp < kn := by
  by_contra hle
  push Not at hle
  apply not_bad_of_born S R hf hp
  refine Or.inr (Or.inl ?_)
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl ⟨_, hn.mem hlt, hs⟩
  · subst heq
    exact Or.inr (eq_of_born_same hp hn ▸ hs)

/-- **The message a state finds** is the one whose answer it is. -/
theorem prevR_eq {y : Bytes} {a : RateAns} {k : ℕ} (hb : Born T (y ++ [chainTag]) a k) {K : ℕ} (hK : k < K) :
    prevR (rateEvals (T.take K)) (stateOfA a) = some (y ++ [chainTag], a) := by
  have hmem := hb.mem hK
  unfold prevR
  rcases hq : List.find? (fun p ↦ p.1.getLast? == some chainTag && stateOfA p.2 == stateOfA a)
    (rateEvals (T.take K)) with _ | q
  · rw [List.find?_eq_none] at hq
    exact (hq _ hmem (by simp)).elim
  · have hP := List.find?_some hq
    have hqm := List.mem_of_find?_eq_some hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hP
    have hqT : rateAnswersOf T q.1 = some q.2 := rateAnswersOf_of_mem (rateEvals_take_le T K _ hqm)
    have h1 : q.1 = y ++ [chainTag] := chain_inj S R hf hqT hb.answer hP.1 (by simp) hP.2
    have h2 : q.2 = a := Option.some.inj (hqT.symm.trans (h1 ▸ hb.answer))
    obtain ⟨q1, q2⟩ := q
    dsimp only at h1 h2
    subst h1 h2
    exact hq

end Off

end Pi1.Sound.Chain

end
