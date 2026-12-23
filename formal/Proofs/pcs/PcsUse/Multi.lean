module

public import PcsUse.Run

/-!
# Several openings in one game

A protocol's game records a computation (`game`: the setup and the adversary), checks its output
(`pre`: the PIOP's verifier), and, if a gate opens, verifies openings with leanPCS's verifier, one
after another (`openingExperiment`, the shape of `Spec.Frame.blockProvesWith`). Then
(`openings_extracted`): except with probability `k · extractionBound (Q + Qpre + k · 2^15)`, every
accepted opening's claim holds of the words a straight-line extractor reads under its commitment
from the game's log (`ClaimExtracted`); for leanPCS's extractor, `openings_extracted_pcs`.

The extractor is a function of the shape, the commitment and the log: claims on one commitment
read the same words (`ClaimExtracted`), so two claims on one commitment, S32's on `W` among them,
hold of the same words.

The proof is leanPCS's extraction (`LeanPcs.Extraction`), once for each opening: an adversary
commits when the game ends, to the commitment of the `i`-th opening's claim, and opens it after
`pre` and the verifications before it (`adversaryAt`); its commit log is the game's log.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics
open Security.Frame (recorded)

/-! ## Claims and their words -/

/-- **A claim's bytes hold of the words extracted from a log**: if the bytes are a claim on a
commitment at leanPCS's rate (`LeanPcs.decodeClaim`), the extractor reads words under the
commitment from `log`, and the claim holds of them. -/
def ClaimExtracted (extractor : LeanPcs.CommitmentExtractor) (log : Rpm.Log) (claim : List UInt8) :
    Prop :=
  ∀ d ∈ LeanPcs.decodeClaim Spec.Frame.logInvRate claim,
    ∃ words, extractor d.1 d.2.1 log = some words ∧ d.2.2.Holds words

/-- A decoded claim's shape has the rate it was decoded at. -/
theorem decodeClaim_logInvRate {r : ℕ} {bytes : List UInt8}
    {d : (shape : LeanPcs.Shape) × LeanPcs.Commitment × LeanPcs.PcsClaim shape.n}
    (h : LeanPcs.decodeClaim r bytes = some d) : d.1.logInvRate = r := by
  unfold LeanPcs.decodeClaim at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    simp only [guard] at h
    split at h
    · obtain ⟨_, -, h⟩ := h
      injection h with h
      subst h
      rfl
    · obtain ⟨_, h, -⟩ := h
      exact absurd h (by intro h; cases h)
  · cases h

/-- **The verifier on bytes**, at a decoded claim, is the verifier on the claim. -/
theorem verifyBytesWith_of_decode {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    {r : ℕ} {bytes proof : List UInt8}
    {d : (shape : LeanPcs.Shape) × LeanPcs.Commitment × LeanPcs.PcsClaim shape.n}
    (h : LeanPcs.decodeClaim r bytes = some d) :
    LeanPcs.verifyBytesWith π r bytes proof = LeanPcs.verifyWith π d.1 d.2.1 d.2.2 proof := by
  unfold LeanPcs.verifyBytesWith
  rw [h]

/-- The verifier on bytes rejects bytes that are no claim. -/
theorem verifyBytesWith_of_decode_none {m : Type → Type} [Monad m]
    (π : KeccakState → m KeccakState) {r : ℕ} {bytes proof : List UInt8}
    (h : LeanPcs.decodeClaim r bytes = none) :
    LeanPcs.verifyBytesWith π r bytes proof = pure false := by
  unfold LeanPcs.verifyBytesWith
  rw [h]

/-! ## The game -/

/-- An opening verified by leanPCS's verifier over the model's `π`. -/
def verifyOpening (opening : List UInt8 × List UInt8) : Rpm.Comp Bool :=
  LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate opening.1 opening.2

/-- **What a game with openings outputs**: the game's value and log, the check's value, the
verdicts of the openings, and the rest. -/
structure OpeningOutcome (α β γ : Type) where
  value : α
  log : Rpm.Log
  checked : β
  verdicts : List Bool
  rest : γ

section Game

variable {α β γ : Type} (game : Rpm.Comp α) (pre : α → Rpm.Comp β) (gate : α → β → Bool)
  (openings : α → List (List UInt8 × List UInt8)) (post : α → β → List Bool → Rpm.Comp γ)

/-- **A game with openings**: `game`, its calls recorded; `pre` on its value; if the gate opens, the
openings verified in order (`verifyOpening`), else none; then `post`. -/
def openingExperiment : Rpm.Comp (OpeningOutcome α β γ) :=
  recorded game >>= fun p ↦ pre p.1 >>= fun b ↦
    (if gate p.1 b then (openings p.1).mapM verifyOpening else pure []) >>= fun verdicts ↦
      post p.1 b verdicts >>= fun c ↦ pure ⟨p.1, p.2, b, verdicts, c⟩

/-- **Some accepted opening's claim does not hold of the extracted words.** -/
def OpeningBroken (extractor : LeanPcs.CommitmentExtractor) (z : OpeningOutcome α β γ) : Prop :=
  ∃ (i : ℕ) (o : List UInt8 × List UInt8), z.verdicts[i]? = some true ∧
    (openings z.value)[i]? = some o ∧ ¬ ClaimExtracted extractor z.log o.1

/-- The `i`-th opening accepted, its claim not extracted. -/
def BrokenAt (extractor : LeanPcs.CommitmentExtractor) (i : ℕ) (z : OpeningOutcome α β γ) :
    Prop :=
  ∃ o : List UInt8 × List UInt8, z.verdicts[i]? = some true ∧ (openings z.value)[i]? = some o ∧
    ¬ ClaimExtracted extractor z.log o.1

/-! ## The adversary of the `i`-th opening -/

/-- Its opening phase: `pre`, and, if the gate opens, the verifications before the `i`-th; then
the claim and the proof. -/
def openingPhaseAt (i : ℕ) (a : α) {n : ℕ} (claim : LeanPcs.PcsClaim n) (proof : List UInt8) :
    Rpm.Comp (LeanPcs.PcsClaim n × List UInt8) :=
  pre a >>= fun b ↦
    (if gate a b then ((openings a).take i).mapM verifyOpening else pure []) >>= fun _ ↦
      pure (claim, proof)

/-- What it commits to when the game ends: the commitment of the `i`-th opening's claim, then
`openingPhaseAt`; nothing to open if there is no such claim. -/
def commitAt (i : ℕ) (a : α) : LeanPcs.CommitmentAndOpening :=
  match (openings a)[i]? with
  | some o =>
    match LeanPcs.decodeClaim Spec.Frame.logInvRate o.1 with
    | some ⟨shape, commitment, claim⟩ =>
      ⟨shape.n, commitment, openingPhaseAt pre gate openings i a claim o.2⟩
    | none => ⟨0, default, pure (⟨#v[], 0⟩, [])⟩
  | none => ⟨0, default, pure (⟨#v[], 0⟩, [])⟩

/-- **The adversary of the `i`-th opening**: the game, then `commitAt`. -/
def adversaryAt (i : ℕ) : LeanPcs.ExtractionAdversary := commitAt pre gate openings i <$> game

/-! ## The `i`-th opening against the adversary's -/

/-- What follows the game in `openingExperiment`. -/
def restOpen (a : α) (log : Rpm.Log) : Rpm.Comp (OpeningOutcome α β γ) :=
  pre a >>= fun b ↦
    (if gate a b then (openings a).mapM verifyOpening else pure []) >>= fun verdicts ↦
      post a b verdicts >>= fun c ↦ pure ⟨a, log, b, verdicts, c⟩

/-- What follows the game in the extraction experiment of `adversaryAt`. -/
def restExtract (i : ℕ) (a : α) (log : Rpm.Log) : Rpm.Comp LeanPcs.ExtractionOutcome :=
  (commitAt pre gate openings i a).opening >>= fun r ↦
    LeanPcs.verifyWith Rpm.queryPermutation ⟨(commitAt pre gate openings i a).n, Spec.Frame.logInvRate⟩
      (commitAt pre gate openings i a).commitment r.1 r.2 >>= fun accepted ↦
        pure ⟨⟨(commitAt pre gate openings i a).n, Spec.Frame.logInvRate⟩,
          (commitAt pre gate openings i a).commitment, log, r.1, r.2, accepted⟩

theorem openingExperiment_eq :
    openingExperiment game pre gate openings post =
      recorded game >>= fun p ↦ restOpen pre gate openings post p.1 p.2 := rfl

/-- **The extraction experiment of `adversaryAt`** is the game, then `restExtract`. -/
theorem extractionExperiment_adversaryAt (i : ℕ) :
    LeanPcs.extractionExperiment Spec.Frame.logInvRate (adversaryAt game pre gate openings i) =
      recorded game >>= fun p ↦ restExtract pre gate openings i p.1 p.2 := by
  unfold LeanPcs.extractionExperiment adversaryAt
  rw [show ((commitAt pre gate openings i <$> game).interp Rpm.recordQuery).run [] =
    recorded (commitAt pre gate openings i <$> game) from rfl, recorded_map, bind_map_left]
  rfl

end Game

/-! ## Lists of verdicts -/

/-- A list cut, or padded with `default`, to `n` elements. -/
def fixLen {β : Type} [Inhabited β] : ℕ → List β → List β
  | 0, _ => []
  | n + 1, [] => default :: fixLen n []
  | n + 1, x :: xs => x :: fixLen n xs

theorem length_fixLen {β : Type} [Inhabited β] : ∀ (n : ℕ) (xs : List β), (fixLen n xs).length = n
  | 0, _ => rfl
  | n + 1, [] => congrArg Nat.succ (length_fixLen n [])
  | n + 1, _ :: xs => congrArg Nat.succ (length_fixLen n xs)

theorem fixLen_fixLen {β : Type} [Inhabited β] : ∀ (n : ℕ) (xs : List β),
    fixLen n (fixLen n xs) = fixLen n xs
  | 0, _ => rfl
  | n + 1, [] => congrArg (default :: ·) (fixLen_fixLen n [])
  | n + 1, _ :: xs => congrArg (_ :: ·) (fixLen_fixLen n xs)

/-- **A list's `mapM` returns as many elements as the list has**, in a form that shows it. -/
theorem mapM_fixLen {δ β : Type} [Inhabited β] (f : δ → Rpm.Comp β) :
    ∀ l : List δ, l.mapM f = fixLen l.length <$> l.mapM f
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons]
    conv_lhs => rw [mapM_fixLen f l]
    simp only [bind_map_left, map_bind, map_pure, List.length_cons, fixLen]

/-- **`mapM` split at the `i`-th element**: the elements before it, as many as they are, the
`i`-th, and those after it. -/
theorem mapM_split {δ β : Type} [Inhabited β] (f : δ → Rpm.Comp β) {l : List δ} {i : ℕ} {o : δ}
    (h : l[i]? = some o) :
    l.mapM f = ((l.take i).mapM f >>= fun xs ↦ f o >>= fun x ↦
      (l.drop (i + 1)).mapM f >>= fun ys ↦ pure (fixLen i xs ++ x :: ys)) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi, List.mapM_append,
    mapM_fixLen f (l.take i), List.length_take_of_le hi.le]
  simp only [bind_map_left, List.mapM_cons, bind_assoc, pure_bind]

theorem getElem?_fixLen_append {β : Type} [Inhabited β] (i : ℕ) (xs ys : List β) (x : β) :
    (fixLen i xs ++ x :: ys)[i]? = some x := by
  rw [List.getElem?_append_right (le_of_eq (length_fixLen i xs)), length_fixLen, Nat.sub_self]
  rfl

/-! ## The `i`-th opening -/

section Opening

variable {α β γ : Type} (game : Rpm.Comp α) (pre : α → Rpm.Comp β) (gate : α → β → Bool)
  (openings : α → List (List UInt8 × List UInt8)) (post : α → β → List Bool → Rpm.Comp γ)

/-- `commitAt` at a claim that decodes. -/
theorem commitAt_eq {i : ℕ} {a : α} {o : List UInt8 × List UInt8} (ho : (openings a)[i]? = some o)
    {shape : LeanPcs.Shape} {commitment : LeanPcs.Commitment} {claim : LeanPcs.PcsClaim shape.n}
    (hd : LeanPcs.decodeClaim Spec.Frame.logInvRate o.1 = some ⟨shape, commitment, claim⟩) :
    commitAt pre gate openings i a =
      ⟨shape.n, commitment, openingPhaseAt pre gate openings i a claim o.2⟩ := by
  unfold commitAt
  rw [ho]
  dsimp only
  rw [hd]

/-- `commitAt` with no `i`-th opening. -/
theorem commitAt_of_none {i : ℕ} {a : α} (ho : (openings a)[i]? = none) :
    commitAt pre gate openings i a = ⟨0, default, pure (⟨#v[], 0⟩, [])⟩ := by
  unfold commitAt
  rw [ho]

/-- `commitAt` at an opening that is no claim. -/
theorem commitAt_of_decode_none {i : ℕ} {a : α} {o : List UInt8 × List UInt8}
    (ho : (openings a)[i]? = some o) (hd : LeanPcs.decodeClaim Spec.Frame.logInvRate o.1 = none) :
    commitAt pre gate openings i a = ⟨0, default, pure (⟨#v[], 0⟩, [])⟩ := by
  unfold commitAt
  rw [ho]
  dsimp only
  rw [hd]

/-- **After the game, the `i`-th opening breaks at most as often as the adversary's opening.** -/
theorem Pr_restOpen_le (extractor : LeanPcs.CommitmentExtractor) (i : ℕ) (a : α)
    (log : Rpm.Log) (E : Edges) :
    Pr{let z ← runFrom (restOpen pre gate openings post a log) E}[BrokenAt openings extractor i z] ≤
      Pr{let z ← runFrom (restExtract pre gate openings i a log) E}[
        LeanPcs.BreaksExtraction extractor z] := by
  rcases ho : (openings a)[i]? with _ | o
  · -- no `i`-th opening
    refine le_of_eq_of_le (Pr_runFrom_bind_eq_zero _ _ _ (fun b E ↦ ?_) E) zero_le
    refine Pr_runFrom_bind_eq_zero _ _ _ (fun vs E ↦ ?_) E
    refine Pr_runFrom_bind_eq_zero _ _ _ (fun c E ↦ ?_) E
    exact Pr_runFrom_pure_of_not E fun ⟨_, _, h, _⟩ ↦ by simp [ho] at h
  rcases hd : LeanPcs.decodeClaim Spec.Frame.logInvRate o.1 with _ | ⟨shape, commitment, claim⟩
  · -- the `i`-th opening is no claim: it is rejected
    refine le_of_eq_of_le (Pr_runFrom_bind_eq_zero _ _ _ (fun b E ↦ ?_) E) zero_le
    by_cases hg : gate a b = true
    · simp only [hg, ite_true, mapM_split verifyOpening ho, bind_assoc]
      refine Pr_runFrom_bind_eq_zero _ _ _ (fun xs E ↦ ?_) E
      rw [show verifyOpening o = pure false from verifyBytesWith_of_decode_none _ hd, pure_bind]
      refine Pr_runFrom_bind_eq_zero _ _ _ (fun ys E ↦ ?_) E
      simp only [pure_bind]
      refine Pr_runFrom_bind_eq_zero _ _ _ (fun c E ↦ ?_) E
      exact Pr_runFrom_pure_of_not E fun ⟨_, h, _⟩ ↦ by
        rw [getElem?_fixLen_append] at h
        cases h
    · simp only [hg, Bool.false_eq_true, ite_false, pure_bind]
      refine Pr_runFrom_bind_eq_zero _ _ _ (fun c E ↦ ?_) E
      exact Pr_runFrom_pure_of_not E fun ⟨_, h, _⟩ ↦ by simp at h
  · -- the `i`-th opening is a claim: the adversary opens it
    have hr := decodeClaim_logInvRate hd
    obtain ⟨n, r⟩ := shape
    dsimp only at hr
    subst hr
    unfold restExtract
    rw [commitAt_eq pre gate openings ho hd]
    simp only [openingPhaseAt, restOpen, bind_assoc, pure_bind]
    refine Pr_runFrom_bind_mono _ _ _ _ _ (fun b E ↦ ?_) E
    by_cases hg : gate a b = true
    · simp only [hg, ite_true, mapM_split verifyOpening ho, bind_assoc, pure_bind]
      refine Pr_runFrom_bind_mono _ _ _ _ _ (fun xs E ↦ ?_) E
      rw [show verifyOpening o = LeanPcs.verifyWith Rpm.queryPermutation ⟨n, Spec.Frame.logInvRate⟩
        commitment claim o.2 from verifyBytesWith_of_decode _ hd]
      refine Pr_runFrom_bind_mono _ _ _ _ _ (fun x E ↦ ?_) E
      by_cases hb : LeanPcs.BreaksExtraction extractor
          ⟨⟨n, Spec.Frame.logInvRate⟩, commitment, log, claim, o.2, x⟩
      · rw [Pr_runFrom_pure_of E hb]
        exact prEvent_le_one _
      · refine le_of_eq_of_le (Pr_runFrom_bind_eq_zero _ _ _ (fun ys E ↦ ?_) E) zero_le
        refine Pr_runFrom_bind_eq_zero _ _ _ (fun c E ↦ ?_) E
        refine Pr_runFrom_pure_of_not E fun ⟨o', h, ho', hno⟩ ↦ hb ⟨?_, fun hw ↦ hno ?_⟩
        · rw [getElem?_fixLen_append] at h
          injection h
        · rw [ho] at ho'
          injection ho' with ho'
          subst ho'
          intro d hd'
          rw [hd] at hd'
          injection hd' with hd'
          subst hd'
          exact hw
    · simp only [hg, Bool.false_eq_true, ite_false, pure_bind]
      refine le_of_eq_of_le (Pr_runFrom_bind_eq_zero _ _ _ (fun c E ↦ ?_) E) zero_le
      exact Pr_runFrom_pure_of_not E fun ⟨_, h, _⟩ ↦ by simp at h

/-! ## The adversary's calls -/

/-- A cost bound read in VCVio. -/
theorem cost_vcv {δ : Type} {c : Rpm.Comp δ} {n : ℕ}
    (h : c.QueryCostAtMost Rpm.permutationCallCost n) :
    Common.QueryCostAtMost (Rpm.toOracleComp c) Common.permutationCallCost n :=
  (Rpm.queryCostAtMost_permutationCallCost_iff c n).1 h

/-- **The adversary of the `i`-th opening makes the game's calls, `pre`'s and those of the
verifications before the `i`-th.** -/
theorem adversaryAt_callsAtMost (i : ℕ) {Q Qpre : ℕ}
    (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpre : ∀ a, (pre a).QueryCostAtMost Rpm.permutationCallCost Qpre) :
    (adversaryAt game pre gate openings i).CallsAtMost
      (Q + (Qpre + i * LeanPcs.verifierCallBound)) := by
  rw [LeanPcs.ExtractionAdversary.CallsAtMost, LeanPcs.queryCostWithin_iff,
    Rpm.queryCostAtMost_permutationCallCost_iff, adversaryAt, Rpm.toOracleComp_bind,
    Rpm.toOracleComp_map, bind_map_left]
  refine LeanPcs.VCalls.cost_bind (cost_vcv hgame) (fun a ↦ ?_) le_rfl
  rw [Rpm.toOracleComp_map, LeanPcs.queryCostAtMost_map_iff]
  rcases ho : (openings a)[i]? with _ | o
  · rw [commitAt_of_none pre gate openings ho]
    exact LeanPcs.VCalls.cost_pure _ _
  rcases hd : LeanPcs.decodeClaim Spec.Frame.logInvRate o.1 with _ | ⟨shape, commitment, claim⟩
  · rw [commitAt_of_decode_none pre gate openings ho hd]
    exact LeanPcs.VCalls.cost_pure _ _
  rw [commitAt_eq pre gate openings ho hd]
  dsimp only
  unfold openingPhaseAt
  rw [Rpm.toOracleComp_bind]
  refine LeanPcs.VCalls.cost_bind (cost_vcv (hpre a)) (fun b ↦ ?_) le_rfl
  rw [Rpm.toOracleComp_bind]
  refine LeanPcs.VCalls.cost_bind (b := 0) ?_ (fun _ ↦ LeanPcs.VCalls.cost_pure _ 0)
    (Nat.add_zero _).le
  split
  · rw [HashSig.OverPermutation.mapM_natural (fun {_} ↦ Rpm.toOracleComp)
      (fun _ ↦ Rpm.toOracleComp_pure _) (fun _ _ ↦ Rpm.toOracleComp_bind _ _)]
    refine (LeanPcs.VCalls.mapM_cost _ LeanPcs.verifierCallBound _ fun o _ ↦
      cost_vcv (verifyBytesWith_cost _ _ _)).mono ?_
    exact Nat.mul_le_mul_right _ (List.length_take_le _ _)
  · exact LeanPcs.VCalls.cost_pure _ _

/-- **The `i`-th opening breaks at most as often as the extraction experiment of
`adversaryAt`.** -/
theorem Pr_brokenAt_le (extractor : LeanPcs.CommitmentExtractor) (i : ℕ) :
    Rpm.Pr (Rpm.run (openingExperiment game pre gate openings post))
        (BrokenAt openings extractor i) ≤
      Rpm.Pr (Rpm.run (LeanPcs.extractionExperiment Spec.Frame.logInvRate
        (adversaryAt game pre gate openings i))) (LeanPcs.BreaksExtraction extractor) := by
  refine Pr_run_le_of_runFrom _ _ _ _ ?_
  rw [openingExperiment_eq, extractionExperiment_adversaryAt]
  exact Pr_runFrom_bind_mono _ _ _ _ _
    (fun p E ↦ Pr_restOpen_le pre gate openings post extractor i p.1 p.2 E) []

end Opening

/-- More calls, a larger bound. -/
theorem extractionBound_mono {Q Q' : ℕ} (h : Q ≤ Q') :
    LeanPcs.extractionBound Q ≤ LeanPcs.extractionBound Q' := by
  unfold LeanPcs.extractionBound
  have h' : (Q : ℚ) ≤ Q' := by exact_mod_cast h
  gcongr

/-! ## Several openings -/

section Openings

variable {α β γ : Type} (game : Rpm.Comp α) (pre : α → Rpm.Comp β) (gate : α → β → Bool)
  (openings : α → List (List UInt8 × List UInt8)) (post : α → β → List Bool → Rpm.Comp γ)

/-- **The first `k` openings, for an extractor with leanPCS's extraction.** A game of at most `Q`
calls and a check of at most `Qpre`: one of the first `k` openings is accepted while its claim does
not hold of the words the extractor reads from the game's log, with probability at most
`k · extractionBound (Q + Qpre + k · verifierCallBound)`. -/
theorem openings_extracted_lt (extractor : LeanPcs.CommitmentExtractor)
    (hext : LeanPcs.Extraction extractor) {Q Qpre : ℕ} (k : ℕ)
    (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpre : ∀ a, (pre a).QueryCostAtMost Rpm.permutationCallCost Qpre) :
    Rpm.Pr (Rpm.run (openingExperiment game pre gate openings post))
        (fun z ↦ ∃ i < k, BrokenAt openings extractor i z) ≤
      k * LeanPcs.extractionBound (Q + (Qpre + k * LeanPcs.verifierCallBound)) := by
  calc _ ≤ ∑ i ∈ Finset.range k, Rpm.Pr (Rpm.run (openingExperiment game pre gate openings post))
          (BrokenAt openings extractor i) := Pr_run_exists_lt_le _ k _
    _ ≤ ∑ _i ∈ Finset.range k,
          LeanPcs.extractionBound (Q + (Qpre + k * LeanPcs.verifierCallBound)) := by
        refine Finset.sum_le_sum fun i hi ↦ (Pr_brokenAt_le game pre gate openings post extractor
          i).trans ((hext _ _ _ (adversaryAt_callsAtMost game pre gate openings i hgame hpre)).trans
            (extractionBound_mono ?_))
        have := Finset.mem_range.mp hi
        have : i * LeanPcs.verifierCallBound ≤ k * LeanPcs.verifierCallBound :=
          Nat.mul_le_mul_right _ this.le
        omega
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Several openings in one game, for an extractor with leanPCS's extraction.** A game of at most
`Q` calls, a check of at most `Qpre` and at most `k` openings: some accepted opening's claim does
not hold of the words the extractor reads from the game's log with probability at most
`k · extractionBound (Q + Qpre + k · verifierCallBound)`. -/
theorem openings_extracted (extractor : LeanPcs.CommitmentExtractor)
    (hext : LeanPcs.Extraction extractor) {Q Qpre k : ℕ}
    (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpre : ∀ a, (pre a).QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hk : ∀ a, (openings a).length ≤ k) :
    Rpm.Pr (Rpm.run (openingExperiment game pre gate openings post))
        (OpeningBroken openings extractor) ≤
      k * LeanPcs.extractionBound (Q + (Qpre + k * LeanPcs.verifierCallBound)) :=
  (Pr_run_mono _ fun _ ⟨i, o, hv, ho, hno⟩ ↦
    ⟨i, lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ho).1 (hk _), o, hv, ho, hno⟩).trans
    (openings_extracted_lt game pre gate openings post extractor hext k hgame hpre)

/-- **Several openings in one game**, for leanPCS's extractor (`LeanPcs.pcsExtractor`). -/
theorem openings_extracted_pcs {Q Qpre k : ℕ}
    (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpre : ∀ a, (pre a).QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hk : ∀ a, (openings a).length ≤ k) :
    Rpm.Pr (Rpm.run (openingExperiment game pre gate openings post))
        (OpeningBroken openings LeanPcs.pcsExtractor) ≤
      k * LeanPcs.extractionBound (Q + (Qpre + k * LeanPcs.verifierCallBound)) :=
  openings_extracted game pre gate openings post _ LeanPcs.extraction_holds hgame hpre hk

end Openings


/-! ## The verdicts' length -/

section Length

variable {α β γ : Type} (game : Rpm.Comp α) (pre : α → Rpm.Comp β) (gate : α → β → Bool)
  (openings : α → List (List UInt8 × List UInt8)) (post : α → β → List Bool → Rpm.Comp γ)

/-- The verdicts, as many as the openings when the gate opens. -/
def fixVerdicts (z : OpeningOutcome α β γ) : OpeningOutcome α β γ :=
  { z with verdicts :=
      if gate z.value z.checked then fixLen (openings z.value).length z.verdicts else z.verdicts }

/-- **A game with openings returns one verdict an opening when the gate opens**, in a form that
shows it. -/
theorem openingExperiment_fixVerdicts :
    openingExperiment game pre gate openings post =
      fixVerdicts gate openings <$> openingExperiment game pre gate openings post := by
  unfold openingExperiment
  simp only [map_bind, map_pure]
  refine bind_congr fun p ↦ bind_congr fun b ↦ ?_
  by_cases hg : gate p.1 b = true
  · simp only [hg, ite_true]
    rw [mapM_fixLen verifyOpening (openings p.1)]
    simp only [bind_map_left, fixVerdicts, hg, ite_true, fixLen_fixLen]
  · simp only [hg, Bool.false_eq_true, ite_false, pure_bind, fixVerdicts]

end Length

end PcsUse

/-- info: 'PcsUse.openings_extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.openings_extracted

/-- info: 'PcsUse.openings_extracted_pcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.openings_extracted_pcs

end
