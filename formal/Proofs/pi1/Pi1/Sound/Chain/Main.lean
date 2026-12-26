-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The argument is membership's
-- `Membership/Soundness/ChainBound.lean` (`chainHit_bad`), on `n` rounds.
module

public import Pi1.Sound.Chain.Words

/-!
# A chain of the transcript is not lost at the start and won at the end

**A chain of a transcript** (`ChainIn T lab msgs`): the label `lab` and the messages `msgs` (without their suffix
byte) are answered by the transcript (rate answers), each message starting with the state its predecessor's answer
leaves (the label's for the first). **The words read under its commitments** (`WordsAt`): where round `k`'s message
names a commitment, the words leanPCS's extractor reads under it from a log whose permutation queries are a prefix of
the transcript; none elsewhere.

**`not_lostWon`**: on a transcript with no bad rate answer (`allBad`) and no unstable root, a chain of at most `n`
messages whose label names the statement `s`, read with those words, is not lost at the start and won at the end for
the round-by-round PIOP `R`. So, off the bad answers (`Bound.lean`'s `Pr_lostWon_le` bounds them), a verifier whose
transcript holds a chain won at the end extracts a statement whose round `0` holds.
-/

@[expose] public section

open Security

namespace Pi1.Sound.Chain

open Spec Spec.Field LeanPcs.Protocol LeanPcs Pi1.Sound.Rate Pi1.Rounds
open LeanPcs (PermutationTranscript)
open PcsUse (FreshBad answersOf)

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)

/-- **A chain of the transcript**: the label's answer, then each message's, each message starting with the state
its predecessor's answer leaves. -/
def ChainIn (T : LeanPcs.PermutationTranscript) (lab : Spec.Bytes) (msgs : List (Spec.Bytes × RateAns)) : Prop :=
  ∃ a₀, rateAnswersOf T (lab ++ [shakeTag]) = some a₀ ∧
    ∀ k (hk : k < msgs.length), rateAnswersOf T (msgs[k].1 ++ [shakeTag]) = some msgs[k].2 ∧
      msgs[k].1.take Spec.Pi1.stateBytes = stateOfA (((lab, a₀) :: msgs)[k]'(by simp; omega)).2

/-- **The words read under round `k`'s commitment** from `log`: leanPCS's extractor's, none without a commitment. -/
def WordsAt (log : Rpm.Log) (k : ℕ) (x : Spec.Bytes) (w : Option Words) : Prop :=
  match S.commit k (x.drop Spec.Pi1.stateBytes) with
  | none => w = none
  | some (sh, cm) => ∃ W, LeanPcs.pcsExtractor sh cm log = some W ∧ w = some ⟨sh.n, W⟩

/-- A message starting with a state starts with it with its suffix byte. -/
theorem take_append_tag {x : Spec.Bytes} {a : RateAns} (h : x.take Spec.Pi1.stateBytes = stateOfA a) :
    (x ++ [shakeTag]).take Spec.Pi1.stateBytes = stateOfA a := by
  have hl : (x.take Spec.Pi1.stateBytes).length = Spec.Pi1.stateBytes := by
    rw [h, stateOfA, List.length_take, length_rateOf]
    rfl
  rw [List.take_append_of_le_length (by rw [List.length_take] at hl; omega), h]

/-! ## The opened transcript -/

theorem opened_getElem? (ws : List (Option Words)) (msgs : List (Spec.Bytes × RateAns)) (k : ℕ) :
    (S.opened ws msgs)[k]? = msgs[k]?.map fun p ↦
      ((ws.getD k none, S.values k (p.1.drop Spec.Pi1.stateBytes)), S.chals k p.2) := by
  simp only [ChainSpec.opened, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]
  rfl

theorem opened_take (ws : List (Option Words)) (msgs : List (Spec.Bytes × RateAns)) (j : ℕ) :
    (S.opened ws msgs).take j = S.opened ws (msgs.take j) := by
  refine List.ext_getElem? fun k ↦ ?_
  rw [List.getElem?_take, opened_getElem?, opened_getElem?, List.getElem?_take]
  split_ifs <;> rfl

theorem opened_congr {ws ws' : List (Option Words)} (msgs : List (Spec.Bytes × RateAns))
    (h : ∀ k < msgs.length, ws.getD k none = ws'.getD k none) : S.opened ws msgs = S.opened ws' msgs := by
  refine List.ext_getElem? fun k ↦ ?_
  rw [opened_getElem?, opened_getElem?]
  by_cases hk : k < msgs.length
  · rw [h k hk]
  · rw [List.getElem?_eq_none (by omega)]
    rfl

theorem getD_range (ws : List (Option Words)) (n k : ℕ) (hk : k < n) :
    ((List.range n).map fun i ↦ ws.getD i none).getD k none = ws.getD k none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

/-! ## The walk finds the chain -/

section Off

variable {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T)
include hf

/-- **The walk from a chain message finds the chain before it**, at a step after the births of the label and the
messages before it. -/
theorem walk_eq {lab : Spec.Bytes} {a₀ : RateAns} {kl : ℕ} (hl : Born T (lab ++ [shakeTag]) a₀ kl)
    {msgs : List (Spec.Bytes × RateAns)}
    (hs : ∀ k (hk : k < msgs.length),
      msgs[k].1.take Spec.Pi1.stateBytes = stateOfA (((lab, a₀) :: msgs)[k]'(by simp; omega)).2)
    (kb : ∀ i, i < msgs.length → ℕ) (hkb : ∀ i (h : i < msgs.length),
        Born T (msgs[i].1 ++ [shakeTag]) msgs[i].2 (kb i h))
    {K : ℕ} (hlK : kl < K) :
    ∀ i (hi : i < msgs.length), (∀ i' (h' : i' < i), kb i' (by omega) < K) →
      walk (rateEvals (T.take K)) i msgs[i].1 = some (lab, msgs.take i)
  | 0, hi, _ => by
    have h0 := hs 0 hi
    simp only [List.getElem_cons_zero] at h0
    simp only [walk, h0, prevR_eq S R hf hl hlK, Option.map_some, List.dropLast_concat, List.take_zero]
  | i + 1, hi, hK => by
    have h1 := hs (i + 1) hi
    simp only [List.getElem_cons_succ] at h1
    have ih := walk_eq hl hs kb hkb hlK i (by omega) fun i' h' ↦ hK i' (by omega)
    simp only [walk, h1, prevR_eq S R hf (hkb i (by omega)) (hK i (by omega)), Option.bind_eq_bind,
      Option.bind_some, List.dropLast_concat, ih, List.take_add_one,
          List.getElem?_eq_getElem (by omega : i < msgs.length),
      Option.toList_some]
    rfl

end Off

/-! ## The chain is not lost and won -/

/-- **A chain's answers are born in order**: off the bad answers, the label's answer before every message's, and each
message's after every earlier one's (each message starts with the state its predecessor's answer leaves). -/
theorem born_ordered {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T) {lab : Spec.Bytes}
    {msgs : List (Spec.Bytes × RateAns)} {a₀ : RateAns} {kl : ℕ} (hl : Born T (lab ++ [shakeTag]) a₀ kl)
    (hch : ∀ k (hk : k < msgs.length), rateAnswersOf T (msgs[k].1 ++ [shakeTag]) = some msgs[k].2 ∧
      msgs[k].1.take Spec.Pi1.stateBytes = stateOfA (((lab, a₀) :: msgs)[k]'(by simp; omega)).2)
    (kb : ∀ i, i < msgs.length → ℕ) (hkb : ∀ i h, Born T (msgs[i].1 ++ [shakeTag]) msgs[i].2 (kb i h)) :
    ∀ i (h : i < msgs.length), kl < kb i h ∧ ∀ i' (h' : i' < i), kb i' (by omega) < kb i h := by
  intro i
  induction i with
  | zero =>
    intro h
    have h0 := (hch 0 h).2
    simp only [List.getElem_cons_zero] at h0
    exact ⟨born_before S R hf hl (hkb 0 h) (take_append_tag h0), fun _ h' ↦ absurd h' (Nat.not_lt_zero _)⟩
  | succ i ih =>
    intro h
    have h1 := (hch (i + 1) h).2
    simp only [List.getElem_cons_succ] at h1
    have hlt := born_before S R hf (hkb i (by omega)) (hkb (i + 1) h) (take_append_tag h1)
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    refine ⟨ih1.trans hlt, fun i' h' ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h'' | rfl
    · exact (ih2 i' h'').trans hlt
    · exact hlt

/-- **A chain of a transcript off its bad answers is not lost at the start and won at the end.** -/
theorem not_lostWon {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T)
    (hstab : ¬ FreshBad PcsUse.stableBad T) (hod : ¬ FreshRateBad (oodBad S) T) (hlate : ¬ FreshRateBad (lateBad S) T)
    {Lc nmax : ℕ} (hsb : ShapesBound S Lc nmax) {lab : Spec.Bytes} {msgs : List (Spec.Bytes × RateAns)}
    (hc : ChainIn T lab msgs) (hlen : msgs.length ≤ S.rounds.length) {s : St} (hlab : S.label lab = some s)
    {log : Rpm.Log} {tc : ℕ} (hlog : LeanPcs.commitQueries log = T.take tc) (htc : tc ≤ T.length)
    {ws : List (Option Words)} (hws : ∀ k (hk : k < msgs.length), WordsAt S log k msgs[k].1 (ws.getD k none)) :
    ¬ R.LostWon s (S.opened ws msgs) := by
  intro hlw
  obtain ⟨p, m, c, rest, he, hpre, hpost⟩ := R.exists_bad_of_lostWon s _ hlw
  obtain ⟨a₀, ha₀, hch⟩ := hc
  -- round `j`'s message
  obtain ⟨j, hj⟩ : ∃ j, j = p.length := ⟨_, rfl⟩
  have hget : (S.opened ws msgs)[j]? = some (m, c) := by
    rw [he, hj, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  rw [opened_getElem?] at hget
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hget
  have hjl : j < msgs.length := (List.getElem?_eq_some_iff.mp hq).1
  have hqj : msgs[j] = q := (List.getElem?_eq_some_iff.mp hq).2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe.symm
  have hp : p = S.opened ws (msgs.take j) := by
    rw [← opened_take, he, hj, List.take_left]
  -- the births, in order
  obtain ⟨kl, hl⟩ := born_of_answer ha₀
  have hB : ∀ i (h : i < msgs.length), ∃ k, Born T (msgs[i].1 ++ [shakeTag]) msgs[i].2 k :=
    fun i h ↦ born_of_answer (hch i h).1
  choose kb hkb using hB
  have hord := born_ordered S R hf hl hch kb hkb
  set K := kb j hjl with hK
  have hKT : K ≤ T.length := (hkb j hjl).lt.le
  -- round `j`'s answer is bad at its birth
  apply not_bad_of_born S R hf (hkb j hjl)
  refine Or.inl ⟨j, lt_of_lt_of_le hjl hlen, by simp, lab, msgs.take j, ?_, s, hlab,
    (List.range (j + 1)).map fun i ↦ ws.getD i none, ?_, ?_, ?_⟩
  · rw [List.dropLast_concat]
    exact walk_eq S R hf hl (fun k hk ↦ (hch k hk).2) kb hkb (hord j hjl).1 j hjl fun i' h' ↦ (hord j hjl).2 i' h'
  · have hxs : (msgs.take j).map Prod.fst ++ [(msgs[j].1 ++ [shakeTag]).dropLast] =
        (msgs.take (j + 1)).map Prod.fst := by
      rw [List.dropLast_concat, List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some, List.map_append]
      rfl
    rw [hxs, List.forall₂_iff_get]
    refine ⟨by simp [ChainSpec.choiceList]; omega, fun i h1 h2 ↦ ?_⟩
    have hi : i < j + 1 := by simpa using h1
    simp only [ChainSpec.choiceList, List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, List.getElem_range,
      List.getElem_take, Nat.zero_add]
    have hw := hws i (by omega)
    unfold WordsAt at hw
    unfold ChainSpec.choices
    split at hw
    next hcn =>
      rw [hcn, hw]
      rfl
    next sh cm hcs =>
      obtain ⟨W, hW, hwe⟩ := hw
      rw [hcs, hwe]
      refine ⟨W, mem_survOf S R hf hod hlate hstab hsb (hkb i (by omega)) (by omega) hcs ?_ hKT hlog htc hW, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact ((hord j hjl).2 i h).le
      · exact le_rfl
  · rw [opened_congr S (msgs.take j) (fun k hk ↦ getD_range ws (j + 1) k (by simp at hk; omega)), ← hp]
    unfold ChainSpec.openedAt
    rw [getD_range ws (j + 1) j (by omega), List.dropLast_concat, hqj]
    exact hpre
  · rw [opened_congr S (msgs.take j) (fun k hk ↦ getD_range ws (j + 1) k (by simp at hk; omega)), ← hp]
    unfold ChainSpec.openedAt
    rw [getD_range ws (j + 1) j (by omega), List.dropLast_concat, hqj]
    exact hpost

end Pi1.Sound.Chain

end
