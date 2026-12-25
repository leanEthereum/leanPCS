-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The pattern is membership's
-- `Membership/Soundness/ChainBound.lean` (`chain_le`), on `n` rounds and rate answers.
module

public import Pi1.Sound.Chain.Main
public import Pi1.Sound.Rate.Count

/-!
# The chain theorem

**`ncard_allBad_le`**: the transcript's bad rate answers of a message, after `|H|` evaluations, number at most
`chainSum L B n + (2 |H| + 1) · 2^832 + |H| · n · 2^768` (`stateBad`, `keccakBad`: an answer's state fixes 256 of
its 1088 bits; `rootBad`: its digest fixes 320).

**`Pr_lostWon_le` (the chain theorem)**: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, an outcome whose
transcript holds a chain (`ChainIn`) of at most `n` messages, whose label names a statement, read with the words
leanPCS's extractor reads under its commitments from a log of a prefix of the transcript (`WordsAt`), and lost at the
start and won at the end for the round-by-round PIOP `R`, has probability at most

`Q · (chainSum L B n + (2Q + 1) · 2^832 + Q · n · 2^768) / 2^1088 + Q · 3Q / 2^320 + 2 Q² / 2^508`

(`not_lostWon`, `card_chainBad_le` and `Rate.freshRate_le` on all the bad answers, `PcsUse.fresh_le` on
`PcsUse.stableBad`).

**What π1's instance takes from the code link** (`Pi1/Sound/Code`): the `ChainSpec` of `Spec.Pi1.reduce` at a shape
(its rounds; round `k`'s commitment in its chunk: `C1`'s root at bytes `24 … 64` and answer at `64 … 88` of round
`0`, `C2`'s after its 64 slices; the values; the challenges: `Rate.chalsOf (ns + 1)` for a wide or plain draw, the
narrow cut of `chalsOf 1` for the batch's; the label `name ‖ iv ‖ public input` naming the statement); that an
accepted run's draws are a `ChainIn` of the game's transcript (`Rate.always_recorded_keccak256RateWith`,
`Rate.rateAnswersOf_of_run`, off `PcsUse.capBad_le`); and the last link: an accepted run whose claims hold of the words
`WordsAt` reads makes the last round won, and round `0`'s state the Keccak VM's relation of the decoded witness.
-/

@[expose] public section

open Security

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Sound.Chain

open Spec Spec.Field LeanPcs.Protocol LeanPcs Spec.LeanPcs Pi1.Sound.Rate Pi1.Rounds
open LeanPcs (PermutationTranscript)
open PcsUse (FreshBad answersOf)

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)

/-! ## Counting -/

/-- A weaker predicate holds of at least as many rate answers. -/
theorem ncard_mono {p q : RateAns → Prop} (h : ∀ a, p a → q a) : {a | p a}.ncard ≤ {a | q a}.ncard :=
  Set.ncard_le_ncard h (Set.toFinite _)

/-- The count of `p ∨ q` is at most the counts of `p` and `q` summed. -/
theorem ncard_or_le (p q : RateAns → Prop) : {a | p a ∨ q a}.ncard ≤ {a | p a}.ncard + {a | q a}.ncard := by
  rw [Set.ofPred_or]
  exact Set.ncard_union_le _ _

/-- **A union over a list.** -/
theorem ncard_exists_mem_le {ι : Type} (B : ι → RateAns → Prop) {b : ℕ} (hB : ∀ i, {a | B i a}.ncard ≤ b) :
    ∀ l : List ι, {a | ∃ i ∈ l, B i a}.ncard ≤ l.length * b
  | [] => by simp
  | x :: l => by
    have hsub : ∀ a, (∃ i ∈ x :: l, B i a) → B x a ∨ ∃ i ∈ l, B i a := fun a ⟨i, hi, hb⟩ ↦ by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hb
      · exact Or.inr ⟨i, hi, hb⟩
    have h := (ncard_mono hsub).trans ((ncard_or_le _ _).trans (add_le_add (hB x) (ncard_exists_mem_le B hB l)))
    rw [List.length_cons]
    linarith

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **The rate answers of one state**: at most `2^832`. -/
theorem ncard_stateOfA_eq_le (st : Spec.Bytes) : {a : RateAns | stateOfA a = st}.ncard ≤ 2 ^ 832 := by
  have hinj : Set.InjOn (fun a : RateAns ↦
      (⟨((rateOf a).drop 32).toArray, by simp [length_rateOf]⟩ : Vector UInt8 104)) {a | stateOfA a = st} := by
    intro a ha b hb hab
    have hab' : (rateOf a).drop 32 = (rateOf b).drop 32 := by
      simpa using congrArg (fun v : Vector UInt8 104 ↦ v.toList) hab
    have ht : (rateOf a).take 32 = (rateOf b).take 32 := (show stateOfA a = st from ha).trans hb.symm
    refine rateOf_injective ?_
    rw [← List.take_append_drop 32 (rateOf a), ← List.take_append_drop 32 (rateOf b), ht, hab']
  refine (Set.ncard_le_ncard_of_injOn _ (Set.mapsTo_univ _ _) hinj (Set.toFinite _)).trans (le_of_eq ?_)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Common.card_vector_uInt8]
  norm_num

/-- **The rate answers of one digest**: `2^768`. -/
theorem ncard_digest_eq_le (r : Digest320) : {a : RateAns | a.digest = r}.ncard ≤ 2 ^ 768 := by
  have hinj : Set.InjOn (fun a : RateAns ↦ a.2) {a | a.digest = r} := by
    intro a ha b hb hab
    have h1 : a.1 = b.1 := pcsKit.digest.symm.injective (by
      show RateAns.digest a = RateAns.digest b
      rw [show a.digest = r from ha, show b.digest = r from hb])
    exact Prod.ext h1 hab
  refine (Set.ncard_le_ncard_of_injOn _ (Set.mapsTo_univ _ _) hinj (Set.toFinite _)).trans (le_of_eq ?_)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_kRest320]

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
theorem ncard_stateBad_le (H : RateEvals) (m : Spec.Bytes) :
    {a | stateBad H m a}.ncard ≤ (H.length + 1) * 2 ^ 832 := by
  have h1 : {a | ∃ p ∈ H, p.1.take 32 = stateOfA a}.ncard ≤ H.length * 2 ^ 832 :=
    (ncard_mono fun a ⟨p, hp, he⟩ ↦ ⟨p, hp, he.symm⟩).trans
      (ncard_exists_mem_le (fun p a ↦ stateOfA a = p.1.take 32) (fun p ↦ ncard_stateOfA_eq_le _) H)
  have h2 : {a | m.take 32 = stateOfA a}.ncard ≤ 2 ^ 832 :=
    (ncard_mono fun a h ↦ h.symm).trans (ncard_stateOfA_eq_le (m.take 32))
  refine (ncard_or_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

theorem ncard_keccakBad_le (H : RateEvals) (m : Spec.Bytes) :
    {a | keccakBad H m a}.ncard ≤ H.length * 2 ^ 832 :=
  (ncard_mono (q := fun a ↦ ∃ p ∈ H, stateOfA a = stateOfA p.2) fun _ ⟨_, p, hp, _, _, he⟩ ↦ ⟨p, hp, he.symm⟩).trans
    (ncard_exists_mem_le _ (fun _ ↦ ncard_stateOfA_eq_le _) H)

theorem ncard_rootBad_le (H : RateEvals) (m : Spec.Bytes) :
    {a | rootBad S H m a}.ncard ≤ H.length * (S.rounds.length * 2 ^ 768) := by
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
  have hp : ∀ p : Spec.Bytes × RateAns, {a : RateAns | ∃ k < S.rounds.length,
      ∃ sh cm, S.commit k (p.1.dropLast.drop 32) = some (sh, cm) ∧ cm.root = a.digest}.ncard ≤
        S.rounds.length * 2 ^ 768 := fun p ↦ by
    have := ncard_exists_mem_le _ (hround (p.1.dropLast.drop 32)) (List.range S.rounds.length)
    rw [List.length_range] at this
    exact (ncard_mono fun a ⟨k, hk, hrest⟩ ↦ ⟨k, List.mem_range.mpr hk, hrest⟩).trans this
  exact ncard_exists_mem_le _ hp H

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **The transcript's bad rate answers.** -/
theorem ncard_allBad_le {L B : ℕ → ℕ} (hL : ListBound S L)
    (hB : ∀ j < S.rounds.length, ∀ s p mm, p.length = j →
      {a : RateAns | ¬ R.pre s p mm ∧ R.post s p mm (S.chals j a)}.ncard ≤ B j)
    (H : RateEvals) (m : Spec.Bytes) :
    {a | allBad S R H m a}.ncard ≤
      chainSum L B S.rounds.length + (2 * H.length + 1) * 2 ^ 832 + H.length * S.rounds.length * 2 ^ 768 := by
  have h1 : {a | chainBad S R H m a}.ncard ≤ chainSum L B S.rounds.length := by
    classical
    have := card_chainBad_le S R hL (fun j hj s p mm hp ↦ by
      rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
      exact hB j hj s p mm hp) H m
    rwa [← Set.ncard_coe_finset, Finset.coe_filter_univ] at this
  have e1 := ncard_or_le (chainBad S R H m) fun a ↦ stateBad H m a ∨ rootBad S H m a ∨ keccakBad H m a
  have e2 := ncard_or_le (stateBad H m) fun a ↦ rootBad S H m a ∨ keccakBad H m a
  have e3 := ncard_or_le (rootBad S H m) (keccakBad H m)
  have h2 := ncard_stateBad_le H m
  have h3 := ncard_rootBad_le S H m
  have h4 := ncard_keccakBad_le H m
  change {a | chainBad S R H m a ∨ stateBad H m a ∨ rootBad S H m a ∨ keccakBad H m a}.ncard ≤ _
  nlinarith

/-! ## The chain theorem -/

/-- **A transcript holds a chain lost at the start and won at the end**, read with the words extracted from a log of
a prefix of it. -/
def LostWonIn (T : LeanPcs.PermutationTranscript) : Prop :=
  ∃ (lab : Spec.Bytes) (msgs : List (Spec.Bytes × RateAns)) (s : St) (log : Rpm.Log) (tc : ℕ)
    (ws : List (Option Words)), ChainIn T lab msgs ∧ msgs.length ≤ S.rounds.length ∧ S.label lab = some s ∧
      LeanPcs.commitQueries log = T.take tc ∧ tc ≤ T.length ∧
      (∀ k (hk : k < msgs.length), WordsAt S log k msgs[k].1 (ws.getD k none)) ∧ R.LostWon s (S.opened ws msgs)

/-- The chain theorem's bound. -/
def chainBound (L B : ℕ → ℕ) (n Q : ℕ) : ℚ :=
  (Q : ℚ) * ((chainSum L B n + (2 * Q + 1) * 2 ^ 832 + Q * n * 2 ^ 768 : ℕ) : ℚ) / 2 ^ 1088 +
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
    (b := chainSum L B S.rounds.length + (2 * Q + 1) * 2 ^ 832 + Q * S.rounds.length * 2 ^ 768)
    fun H m hH ↦ by
      rw [Fintype.card_eq_nat_card]
      refine ((Nat.card_coe_set_eq {a | allBad S R H m a}).trans_le (ncard_allBad_le S R hL hB H m)).trans ?_
      have := hH.le
      gcongr
  have h2 := PcsUse.fresh_le G hG PcsUse.stableBad (b := 3 * Q) fun H m hH ↦
    (PcsUse.card_stableBad_le H m).trans (Nat.mul_le_mul_left 3 hH.le)
  unfold chainBound
  linarith

end Pi1.Sound.Chain

end
