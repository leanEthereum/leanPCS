-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Sound/Chain/Main.lean`,
-- `Pi1/Sound/Chain/Bound.lean` and `Pi1/Sound/Chain/Sound.lean` of `formal/Proofs/pi1` at `9c933c59a`.
module

public import Pi2.Chain.Bound
public import Pi2.Sound.ChainMain
public import PcsUse.Rate.Count
public import PcsUse.Rate.Fresh

/-!
# The chain theorem

A chain of a transcript (`ChainIn`) is a label and messages that the transcript answers, each message starting with
the state of the answer before it. `WordsAt` gives the words that the extractor reads under the commitment of a round.
Off the bad rate answers, such a chain is not lost at the start and won at the end (`not_lostWon`). The chain theorem
(`Pr_lostWon_le`) bounds the probability of a game whose transcript holds such a chain by `chainBound`.
`ncard_chals_le` counts the rate answers whose challenges are in a set.
-/

@[expose] public section

open Security

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Proof.FiatShamir

open Spec LeanVM.Parameters LeanPcs.Protocol LeanPcs PcsUse.Rate Pi2.Rounds Pi2.Chain
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (PermutationTranscript)
open PcsUse (FreshBad answersOf)

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)

/-- **A chain of the transcript**: the label's answer, then each message's, each message starting with the state
its predecessor's answer leaves. -/
def ChainIn (T : LeanVM.PermutationTranscript) (lab : Spec.Bytes) (msgs : List (Spec.Bytes × RateAns)) : Prop :=
  ∃ a₀, rateAnswersOf T (lab ++ [chainTag]) = some a₀ ∧
    ∀ k (hk : k < msgs.length), rateAnswersOf T (msgs[k].1 ++ [chainTag]) = some msgs[k].2 ∧
      msgs[k].1.take Spec.Chain.stateBytes = stateOfA (((lab, a₀) :: msgs)[k]'(by simp; omega)).2

/-- **The words read under round `k`'s commitment** from `log`: leanPCS's extractor's, none without a commitment. -/
def WordsAt (log : Rpm.Log) (k : ℕ) (x : Spec.Bytes) (w : Option Words) : Prop :=
  match S.commit k (x.drop Spec.Chain.stateBytes) with
  | none => w = none
  | some (sh, cm) => ∃ W, LeanPcs.pcsExtractor sh cm log = some W ∧ w = some ⟨sh.n, W⟩

/-! ## The opened transcript -/

theorem opened_getElem? (ws : List (Option Words)) (msgs : List (Spec.Bytes × RateAns)) (k : ℕ) :
    (S.opened ws msgs)[k]? = msgs[k]?.map fun p ↦
      ((ws.getD k none, S.values k (p.1.drop Spec.Chain.stateBytes)), S.chals k p.2) := by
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

/-! ## The chain is not lost and won -/

/-- **A chain of a transcript off its bad answers is not lost at the start and won at the end.** -/
theorem not_lostWon {T : LeanVM.PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T)
    (hstab : ¬ FreshBad PcsUse.stableBad T) {lab : Spec.Bytes} {msgs : List (Spec.Bytes × RateAns)}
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
  have hB : ∀ i (h : i < msgs.length), ∃ k, Born T (msgs[i].1 ++ [chainTag]) msgs[i].2 k :=
    fun i h ↦ born_of_answer (hch i h).1
  choose kb hkb using hB
  have hord := Pi2.Sound.born_ordered S R hf hl (fun k hk ↦ (hch k hk).2) kb hkb
  set K := kb j hjl with hK
  have hKT : K ≤ T.length := (hkb j hjl).lt.le
  -- round `j`'s answer is bad at its birth
  apply not_bad_of_born S R hf (hkb j hjl)
  refine Or.inl ⟨j, lt_of_lt_of_le hjl hlen, by simp, lab, msgs.take j, ?_, s, hlab,
    (List.range (j + 1)).map fun i ↦ ws.getD i none, ?_, ?_, ?_⟩
  · rw [List.dropLast_concat]
    exact walk_eq S R hf hl (fun k hk ↦ (hch k hk).2) kb hkb (hord j hjl).1 j hjl fun i' h' ↦ (hord j hjl).2 i' h'
  · have hxs : (msgs.take j).map Prod.fst ++ [(msgs[j].1 ++ [chainTag]).dropLast] =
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
      refine ⟨W, mem_survOf S R hf hstab (hkb i (by omega)) (by omega) hcs ?_ hKT hlog htc hW, rfl⟩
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

/-! ## The chain theorem -/

/-- **A transcript holds a chain lost at the start and won at the end**, read with the words extracted from a log of
a prefix of it. -/
def LostWonIn (T : LeanVM.PermutationTranscript) : Prop :=
  ∃ (lab : Spec.Bytes) (msgs : List (Spec.Bytes × RateAns)) (s : St) (log : Rpm.Log) (tc : ℕ)
    (ws : List (Option Words)), ChainIn T lab msgs ∧ msgs.length ≤ S.rounds.length ∧ S.label lab = some s ∧
      LeanPcs.commitQueries log = T.take tc ∧ tc ≤ T.length ∧
      (∀ k (hk : k < msgs.length), WordsAt S log k msgs[k].1 (ws.getD k none)) ∧ R.LostWon s (S.opened ws msgs)

/-- The chain theorem's bound. -/
def chainBound (L B : ℕ → ℕ) (n Q : ℕ) : ℚ :=
  (Q : ℚ) * ((chainSum L B n + (2 * Q + 1) * 2 ^ 768 + (Q + 1) * n * 2 ^ 768 : ℕ) : ℚ) / 2 ^ 1088 +
    (Q : ℚ) * ((3 * Q : ℕ) : ℚ) / 2 ^ 320 + 2 * ((Q : ℚ) ^ 2 / 2 ^ 508)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
open Classical in
/-- **The chain theorem.** In a recorded game of at most `Q` calls of `π`, `π⁻¹`, its transcript holds a chain lost at
the start and won at the end, read with the extracted words, with probability at most `chainBound L B n Q`. -/
theorem Pr_lostWon_le {α : Type} (G : Rpm.Comp α) {Q : ℕ} (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    {L B : ℕ → ℕ} (hL : ListBound S L)
    (hB : ∀ j < S.rounds.length, ∀ s p mm, p.length = j →
      {a : RateAns | ¬ R.pre s p mm ∧ R.post s p mm (S.chals j a)}.ncard ≤ B j) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ LostWonIn S R (LeanPcs.commitQueries p.2)) ≤
      chainBound L B S.rounds.length Q := by
  have himp : ∀ p : α × Rpm.Log, LostWonIn S R (LeanPcs.commitQueries p.2) →
      FreshRateBad (allBad S R) (LeanPcs.commitQueries p.2) ∨
        FreshBad PcsUse.stableBad (LeanPcs.commitQueries p.2) := fun p h ↦ by
    by_contra hno
    push Not at hno
    obtain ⟨lab, msgs, s, log, tc, ws, hc, hlen, hlab, hlog, htc, hws, hlw⟩ := h
    exact not_lostWon S R hno.1 hno.2 hc hlen hlab hlog htc hws hlw
  refine (PcsUse.Pr_run_mono _ himp).trans ((PcsUse.Pr_run_or_le _ _ _).trans ?_)
  have h1 := freshRate_le G hG (allBad S R)
    (b := chainSum L B S.rounds.length + (2 * Q + 1) * 2 ^ 768 + (Q + 1) * S.rounds.length * 2 ^ 768)
    fun H m hH ↦ by
      rw [Fintype.card_eq_nat_card]
      refine ((Nat.card_coe_set_eq {a | allBad S R H m a}).trans_le (ncard_allBad_le S R hL hB H m)).trans ?_
      have := hH.le
      gcongr
  have h2 := PcsUse.fresh_le G hG PcsUse.stableBad (b := 3 * Q) fun H m hH ↦
    (PcsUse.card_stableBad_le H m).trans (Nat.mul_le_mul_left 3 hH.le)
  unfold chainBound
  linarith

/-! ## Counting challenges -/

open Classical in
/-- **A set of challenge tuples, read off the rate.** -/
theorem ncard_chals_le {count : ℕ} (hc : count ≤ 5) (P : List E → Prop) {c : ℕ}
    (hP : (Finset.univ.filter fun v : Fin count → E ↦ P (List.ofFn v)).card ≤ c) :
    {a : RateAns | P (chalsOf count a)}.ncard ≤ c * 2 ^ (1088 - 192 * count) := by
  let S : Finset (List E) := (Finset.univ.filter fun v : Fin count → E ↦ P (List.ofFn v)).image List.ofFn
  have hS : S.card ≤ c := Finset.card_image_le.trans hP
  have hsub : {a : RateAns | P (chalsOf count a)} ⊆ ↑(Finset.univ.filter fun a : RateAns ↦ chalsOf count a ∈ S) := by
    intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have he : List.ofFn (fun i : Fin count ↦ chalAtRate a i) = chalsOf count a := by
      refine List.ext_getElem (by simp [chalsOf]) fun i h1 h2 ↦ ?_
      simp [chalsOf, List.getElem_ofFn]
    refine Finset.mem_image.mpr ⟨fun i ↦ chalAtRate a i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    rw [he]
    exact ha
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (card_chals_le hc S).trans (Nat.mul_le_mul_right _ hS)

end Pi1.Proof.FiatShamir

end
