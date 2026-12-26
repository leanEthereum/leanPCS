-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The pattern is membership's
-- `Membership/Soundness/ChainBound.lean` (`chain_le`), on `n` rounds and rate answers.
module

public import Pi1.Sound.Chain.Main
public import Pi1.Sound.Chain.OodCount
public import Pi1.Sound.Rate.Count
public import Pi1.Sound.Rate.Budget

/-!
# The chain theorem

**`ncard_allBad_le`**: the transcript's bad rate answers of a message, after `|H|` evaluations, number at most
`chainSum L B n + (2 |H| + 1) · 2^768 + (|H| + 1) · n · 2^768` (`stateBad`, `sameStateBad`: an answer's state, its
digest, fixes 320 of its 1088 bits; `rootBad`: so does a root its digest must be).

**`Pr_lostWon_le` (the chain theorem)**: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, an outcome whose
transcript holds a chain (`ChainIn`) of at most `n` messages, whose label names a statement, read with the words
leanPCS's extractor reads under its commitments from a log of a prefix of the transcript (`WordsAt`), and lost at the
start and won at the end for the round-by-round PIOP `R`, has probability at most

`Q · (chainSum L B n + (2Q + 1) · 2^768 + (Q + 1) · n · 2^768) / 2^1088 + Q · 3Q / 2^320 + 2 Q² / 2^508`

and the out-of-domain events' `oodChainBound` (`not_lostWon`, `card_chainBad_le` and `Rate.freshRate_le` on all the
bad answers and on `oodBad`, `Rate.freshRate_budget_le` on `lateBad`, `PcsUse.fresh_le` on `PcsUse.stableBad`).

**What π1's instance takes from the code link** (`Pi1/Sound/Code`): the `ChainSpec` of `Spec.Pi1.reduce` at a shape
(its rounds; round `k`'s commitment in its chunk: `C1`'s root at bytes `24 … 64` and answer at `64 … 88` of round
`0`, `C2`'s after its 64 slices; the values; the challenges: `Rate.chalsOf (ns + 1)` for a wide or plain draw; the
label `name ‖ iv ‖ public input` naming the statement); that an
accepted run's draws are a `ChainIn` of the game's transcript (`Rate.always_recorded_chainRateWith`,
`Rate.rateAnswersOf_of_run`, off `PcsUse.capBad_le`); and the last link: an accepted run whose claims hold of the words
`WordsAt` reads makes the last round won, and round `0`'s state the Keccak VM's relation of the decoded witness.
-/

@[expose] public section

open Security

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Sound.Chain

open Spec LeanPcs.Protocol LeanPcs Spec.LeanPcs Pi1.Sound.Rate Pi1.Rounds
open LeanPcs (PermutationTranscript)
open PcsUse (FreshBad answersOf)

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)

/-! ## Counting -/

/-- **The rate answers of one state**: at most `2^768`, the state being the digest part. -/
theorem ncard_stateOfA_eq_le (st : Spec.Bytes) : {a : RateAns | stateOfA a = st}.ncard ≤ 2 ^ 768 := by
  have hinj : Set.InjOn (fun a : RateAns ↦ a.2) {a | stateOfA a = st} := by
    intro a ha b hb hab
    have h1 : a.1.toList = b.1.toList := by
      rw [← stateOfA_eq, ← stateOfA_eq, show stateOfA a = st from ha, show stateOfA b = st from hb]
    exact Prod.ext (Vector.toList_inj.mp h1) hab
  refine (Set.ncard_le_ncard_of_injOn _ (Set.mapsTo_univ _ _) hinj (Set.toFinite _)).trans (le_of_eq ?_)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_kRest320]

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
theorem ncard_stateBad_le (H : RateEvals) (m : Spec.Bytes) :
    {a | stateBad H m a}.ncard ≤ (H.length + 1) * 2 ^ 768 := by
  have h1 : {a | ∃ p ∈ H, p.1.take Spec.Pi1.stateBytes = stateOfA a}.ncard ≤ H.length * 2 ^ 768 :=
    (ncard_mono fun a ⟨p, hp, he⟩ ↦ ⟨p, hp, he.symm⟩).trans
      (ncard_exists_mem_le (fun p a ↦ stateOfA a = p.1.take Spec.Pi1.stateBytes) (fun _ ↦ ncard_stateOfA_eq_le _) H)
  have h2 : {a | m.take Spec.Pi1.stateBytes = stateOfA a}.ncard ≤ 2 ^ 768 :=
    (ncard_mono fun a h ↦ h.symm).trans (ncard_stateOfA_eq_le (m.take Spec.Pi1.stateBytes))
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
      ∃ sh cm, S.commit k (x.dropLast.drop Spec.Pi1.stateBytes) = some (sh, cm) ∧ cm.root = a.digest}.ncard ≤
        S.rounds.length * 2 ^ 768 := fun x ↦ by
    have := ncard_exists_mem_le _ (hround (x.dropLast.drop Spec.Pi1.stateBytes)) (List.range S.rounds.length)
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
  (Q : ℚ) * ((chainSum L B n + (2 * Q + 1) * 2 ^ 768 + (Q + 1) * n * 2 ^ 768 : ℕ) : ℚ) / 2 ^ 1088 +
    (Q : ℚ) * ((3 * Q : ℕ) : ℚ) / 2 ^ 320 + 2 * ((Q : ℚ) ^ 2 / 2 ^ 508)

/-- **The out-of-domain events' bound**, for `ns` shapes of at most `L` candidates and `nmax` variables and `n`
rounds: `collBad` and `oodRootBad` on every call (`ncard_oodBad_le`), and `lateBad` paid by its potential
(`lateCap_add_latePot_le`). -/
def oodChainBound (ns n L nmax Q : ℕ) : ℚ :=
  (Q : ℚ) * ((ns * (2 * L.choose 2 * 2 ^ 896) + Q * 2 ^ 768 : ℕ) : ℚ) / 2 ^ 1088 +
    (Q : ℚ) * ((n * (2 * L * 2 ^ 896 * nmax) : ℕ) : ℚ) / 2 ^ 1088 + 2 * ((Q : ℚ) ^ 2 / 2 ^ 508)

/-- The out-of-domain events' bound grows with the shapes, rounds, lists and variables. -/
theorem oodChainBound_mono {ns ns' n n' L L' nmax nmax' : ℕ} (hs : ns ≤ ns') (hn : n ≤ n') (hL : L ≤ L')
    (hm : nmax ≤ nmax') (Q : ℕ) : oodChainBound ns n L nmax Q ≤ oodChainBound ns' n' L' nmax' Q := by
  unfold oodChainBound
  have hc : L.choose 2 ≤ L'.choose 2 := Nat.choose_le_choose 2 hL
  have h1 : ns * (2 * L.choose 2 * 2 ^ 896) + Q * 2 ^ 768 ≤ ns' * (2 * L'.choose 2 * 2 ^ 896) + Q * 2 ^ 768 := by
    gcongr
  have h2 : n * (2 * L * 2 ^ 896 * nmax) ≤ n' * (2 * L' * 2 ^ 896 * nmax') := by gcongr
  have h1' : ((ns * (2 * L.choose 2 * 2 ^ 896) + Q * 2 ^ 768 : ℕ) : ℚ) ≤
      ((ns' * (2 * L'.choose 2 * 2 ^ 896) + Q * 2 ^ 768 : ℕ) : ℚ) := by exact_mod_cast h1
  have h2' : ((n * (2 * L * 2 ^ 896 * nmax) : ℕ) : ℚ) ≤ ((n' * (2 * L' * 2 ^ 896 * nmax') : ℕ) : ℚ) := by
    exact_mod_cast h2
  have hQ : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  gcongr

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
open Classical in
/-- **The chain theorem.** In a recorded game of at most `Q` calls of `π`, `π⁻¹`, its transcript holds a chain lost at
the start and won at the end, read with the extracted words, with probability at most `chainBound L B n Q` and the
out-of-domain events' `oodChainBound`. -/
theorem Pr_lostWon_le {α : Type} (G : Rpm.Comp α) {Q : ℕ} (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    {L B : ℕ → ℕ} (hL : ListBound S L) {Lc nmax : ℕ} (hsb : ShapesBound S Lc nmax)
    (hB : ∀ j < S.rounds.length, ∀ s p mm, p.length = j →
      {a : RateAns | ¬ R.pre s p mm ∧ R.post s p mm (S.chals j a)}.ncard ≤ B j) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ LostWonIn S R (LeanPcs.commitQueries p.2)) ≤
      chainBound L B S.rounds.length Q + oodChainBound S.shapes.length S.rounds.length Lc nmax Q := by
  have himp : ∀ p : α × Rpm.Log, LostWonIn S R (LeanPcs.commitQueries p.2) →
      (FreshRateBad (allBad S R) (LeanPcs.commitQueries p.2) ∨
        FreshBad PcsUse.stableBad (LeanPcs.commitQueries p.2)) ∨
        (FreshRateBad (oodBad S) (LeanPcs.commitQueries p.2) ∨
          FreshRateBad (lateBad S) (LeanPcs.commitQueries p.2)) := fun p h ↦ by
    by_contra hno
    push Not at hno
    obtain ⟨lab, msgs, s, log, tc, ws, hc, hlen, hlab, hlog, htc, hws, hlw⟩ := h
    exact not_lostWon S R hno.1.1 hno.1.2 hno.2.1 hno.2.2 hsb hc hlen hlab hlog htc hws hlw
  refine (PcsUse.Pr_run_mono _ himp).trans ((PcsUse.Pr_run_or_le _ _ _).trans ?_)
  have h12 := (PcsUse.Pr_run_or_le (Security.Frame.recorded G)
    (fun p ↦ FreshRateBad (allBad S R) (LeanPcs.commitQueries p.2))
    (fun p ↦ FreshBad PcsUse.stableBad (LeanPcs.commitQueries p.2)))
  have h34 := (PcsUse.Pr_run_or_le (Security.Frame.recorded G)
    (fun p ↦ FreshRateBad (oodBad S) (LeanPcs.commitQueries p.2))
    (fun p ↦ FreshRateBad (lateBad S) (LeanPcs.commitQueries p.2)))
  have h1 := freshRate_le G hG (allBad S R)
    (b := chainSum L B S.rounds.length + (2 * Q + 1) * 2 ^ 768 + (Q + 1) * S.rounds.length * 2 ^ 768)
    fun H m hH ↦ by
      rw [Fintype.card_eq_nat_card]
      refine ((Nat.card_coe_set_eq {a | allBad S R H m a}).trans_le (ncard_allBad_le S R hL hB H m)).trans ?_
      have := hH.le
      gcongr
  have h2 := PcsUse.fresh_le G hG PcsUse.stableBad (b := 3 * Q) fun H m hH ↦
    (PcsUse.card_stableBad_le H m).trans (Nat.mul_le_mul_left 3 hH.le)
  have h3 := freshRate_le G hG (oodBad S)
    (b := S.shapes.length * (2 * Lc.choose 2 * 2 ^ 896) + Q * 2 ^ 768)
    fun H m hH ↦ by
      rw [Fintype.card_eq_nat_card]
      refine ((Nat.card_coe_set_eq {a | oodBad S H m a}).trans_le (ncard_oodBad_le S hsb H m)).trans ?_
      have := hH.le
      gcongr
  have h4 := freshRate_budget_le G hG (lateBad S) (lateCap S (2 * Lc * 2 ^ 896)) (latePot S (2 * Lc * 2 ^ 896))
    (S.rounds.length * (2 * Lc * 2 ^ 896 * nmax))
    (fun H m ↦ by
      rw [Fintype.card_eq_nat_card]
      exact (Nat.card_coe_set_eq {a | lateBad S H m a}).trans_le (ncard_lateBad_le S hsb H m))
    (by simp [latePot, potSum])
    (fun H m hm ↦ lateCap_add_latePot_le S hsb _ H hm)
    (fun ks m _ ↦ latePot_cons_le S hsb _ m ks)
  unfold chainBound oodChainBound
  linarith

end Pi1.Sound.Chain

end
