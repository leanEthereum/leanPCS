module

public import PcsUse.Run

/-!
# Several openings in one game

A protocol's game records a computation (`game`: the setup and the adversary), checks its output
(`pre`: the PIOP's verifier), and, if a gate opens, verifies openings with leanPCS's verifier, one
after another (`openingExperiment`, the shape of `Spec.Frame.blockProvesWith`). Then
(`openings_extracted_lt`): except with probability `k · extractionBound (Q + Qpre + k · 2^15)`, each
of the first `k` accepted openings' claims holds of the words a straight-line extractor reads under its
commitment from the game's log (`ClaimExtracted`).

The extractor is a function of the shape, the commitment and the log: claims on one commitment
read the same words (`ClaimExtracted`), so two claims on one commitment, S32's on `W` among them,
hold of the same words.

The proof is leanPCS's extraction (`Security.LeanPcs.Extraction`), once for each opening: an adversary
commits when the game ends, to the commitment of the claim of the opening at an index read off the
game's value, and opens it after `pre` and the verifications before it (`adversaryAt`); its commit log
is the game's log. So the openings bounded may be any `k` chosen from the game's value
(`openings_extracted_idx`), such as its last ones.
-/

@[expose] public section

open Security

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open Security.Frame (recorded)

/-! ## Claims and their words -/

/-- **A claim's bytes hold of the words extracted from a log**: if the bytes are a claim on a
commitment at leanPCS's rate (`Spec.LeanPcs.decodeClaim`), the extractor reads words under the
commitment from `log`, and the claim holds of them. -/
def ClaimExtracted (extractor : Security.LeanPcs.CommitmentExtractor) (log : Rpm.Log) (claim : List UInt8) :
    Prop :=
  ∀ d ∈ Spec.LeanPcs.decodeClaim Spec.Frame.logInvRate claim,
    ∃ words, extractor d.1 d.2.1 log = some words ∧ d.2.2.Holds words

/-- A decoded claim's shape has the rate it was decoded at. -/
theorem decodeClaim_logInvRate {r : ℕ} {bytes : List UInt8}
    {d : (shape : Spec.LeanPcs.Shape) × Spec.LeanPcs.Commitment × Spec.LeanPcs.PcsClaim shape.n}
    (h : Spec.LeanPcs.decodeClaim r bytes = some d) : d.1.logInvRate = r := by
  unfold Spec.LeanPcs.decodeClaim at h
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
    {d : (shape : Spec.LeanPcs.Shape) × Spec.LeanPcs.Commitment × Spec.LeanPcs.PcsClaim shape.n}
    (h : Spec.LeanPcs.decodeClaim r bytes = some d) :
    Spec.LeanPcs.verifyBytesWith π r bytes proof = Spec.LeanPcs.verifyWith π d.1 d.2.1 d.2.2 proof := by
  unfold Spec.LeanPcs.verifyBytesWith
  rw [h]

/-- The verifier on bytes rejects bytes that are no claim. -/
theorem verifyBytesWith_of_decode_none {m : Type → Type} [Monad m]
    (π : KeccakState → m KeccakState) {r : ℕ} {bytes proof : List UInt8}
    (h : Spec.LeanPcs.decodeClaim r bytes = none) :
    Spec.LeanPcs.verifyBytesWith π r bytes proof = pure false := by
  unfold Spec.LeanPcs.verifyBytesWith
  rw [h]

/-! ## The game -/

/-- An opening verified by leanPCS's verifier over the model's `π`. -/
def verifyOpening (opening : List UInt8 × List UInt8) : Rpm.Comp Bool :=
  Spec.LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate opening.1 opening.2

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

/-- The `i`-th opening accepted, its claim not extracted. -/
def BrokenAt (extractor : Security.LeanPcs.CommitmentExtractor) (i : ℕ) (z : OpeningOutcome α β γ) :
    Prop :=
  ∃ o : List UInt8 × List UInt8, z.verdicts[i]? = some true ∧ (openings z.value)[i]? = some o ∧
    ¬ ClaimExtracted extractor z.log o.1

/-! ## The adversary of an opening -/

/-- Its opening phase: `pre`, and, if the gate opens, the verifications before the `i`-th; then
the claim and the proof. -/
def openingPhaseAt (i : ℕ) (a : α) {n : ℕ} (claim : Spec.LeanPcs.PcsClaim n) (proof : List UInt8) :
    Rpm.Comp (Spec.LeanPcs.PcsClaim n × List UInt8) :=
  pre a >>= fun b ↦
    (if gate a b then ((openings a).take i).mapM verifyOpening else pure []) >>= fun _ ↦
      pure (claim, proof)

/-- What it commits to when the game ends: the commitment of the `i`-th opening's claim, then
`openingPhaseAt`; nothing to open if there is no such claim. -/
def commitAt (i : ℕ) (a : α) : Security.LeanPcs.CommitmentAndOpening :=
  match (openings a)[i]? with
  | some o =>
    match Spec.LeanPcs.decodeClaim Spec.Frame.logInvRate o.1 with
    | some ⟨shape, commitment, claim⟩ =>
      ⟨shape.n, commitment, openingPhaseAt pre gate openings i a claim o.2⟩
    | none => ⟨0, default, pure (⟨#v[], 0⟩, [])⟩
  | none => ⟨0, default, pure (⟨#v[], 0⟩, [])⟩

/-- **The adversary of the opening at `idx`** of the game's value: the game, then `commitAt`. -/
def adversaryAt (idx : α → ℕ) : Security.LeanPcs.ExtractionAdversary :=
  (fun a ↦ commitAt pre gate openings (idx a) a) <$> game

/-! ## An opening against the adversary's -/

/-- What follows the game in `openingExperiment`. -/
def restOpen (a : α) (log : Rpm.Log) : Rpm.Comp (OpeningOutcome α β γ) :=
  pre a >>= fun b ↦
    (if gate a b then (openings a).mapM verifyOpening else pure []) >>= fun verdicts ↦
      post a b verdicts >>= fun c ↦ pure ⟨a, log, b, verdicts, c⟩

/-- What follows the game in the extraction experiment of `adversaryAt`. -/
def restExtract (i : ℕ) (a : α) (log : Rpm.Log) : Rpm.Comp Security.LeanPcs.ExtractionOutcome :=
  (commitAt pre gate openings i a).opening >>= fun r ↦
    Spec.LeanPcs.verifyWith Rpm.queryPermutation ⟨(commitAt pre gate openings i a).n, Spec.Frame.logInvRate⟩
      (commitAt pre gate openings i a).commitment r.1 r.2 >>= fun accepted ↦
        pure ⟨⟨(commitAt pre gate openings i a).n, Spec.Frame.logInvRate⟩,
          (commitAt pre gate openings i a).commitment, log, r.1, r.2, accepted⟩

/-- `openingExperiment` is the recorded game followed by `restOpen`. -/
theorem openingExperiment_eq :
    openingExperiment game pre gate openings post =
      recorded game >>= fun p ↦ restOpen pre gate openings post p.1 p.2 := rfl

/-- **The extraction experiment of `adversaryAt`** is the game, then `restExtract`. -/
theorem extractionExperiment_adversaryAt (idx : α → ℕ) :
    Security.LeanPcs.extractionExperiment Spec.Frame.logInvRate (adversaryAt game pre gate openings idx) =
      recorded game >>= fun p ↦ restExtract pre gate openings (idx p.1) p.1 p.2 := by
  unfold Security.LeanPcs.extractionExperiment adversaryAt
  rw [show (((fun a ↦ commitAt pre gate openings (idx a) a) <$> game).interp Rpm.recordQuery).run [] =
    recorded ((fun a ↦ commitAt pre gate openings (idx a) a) <$> game) from rfl, recorded_map, bind_map_left]
  rfl

end Game

/-! ## Lists of verdicts -/

/-- A list cut, or padded with `default`, to `n` elements. -/
def fixLen {β : Type} [Inhabited β] : ℕ → List β → List β
  | 0, _ => []
  | n + 1, [] => default :: fixLen n []
  | n + 1, x :: xs => x :: fixLen n xs

/-- `fixLen n xs` has `n` elements. -/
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

/-! ## An opening -/

section Opening

variable {α β γ : Type} (game : Rpm.Comp α) (pre : α → Rpm.Comp β) (gate : α → β → Bool)
  (openings : α → List (List UInt8 × List UInt8)) (post : α → β → List Bool → Rpm.Comp γ)

/-- `commitAt` at a claim that decodes. -/
theorem commitAt_eq {i : ℕ} {a : α} {o : List UInt8 × List UInt8} (ho : (openings a)[i]? = some o)
    {shape : Spec.LeanPcs.Shape} {commitment : Spec.LeanPcs.Commitment} {claim : Spec.LeanPcs.PcsClaim shape.n}
    (hd : Spec.LeanPcs.decodeClaim Spec.Frame.logInvRate o.1 = some ⟨shape, commitment, claim⟩) :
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
    (ho : (openings a)[i]? = some o) (hd : Spec.LeanPcs.decodeClaim Spec.Frame.logInvRate o.1 = none) :
    commitAt pre gate openings i a = ⟨0, default, pure (⟨#v[], 0⟩, [])⟩ := by
  unfold commitAt
  rw [ho]
  dsimp only
  rw [hd]

/-- **After the game, the opening at `idx` breaks at most as often as the adversary's opening.** -/
theorem Pr_restOpen_le (extractor : Security.LeanPcs.CommitmentExtractor) (idx : α → ℕ) (a : α)
    (log : Rpm.Log) (E : Edges) :
    Pr{let z ← runFrom (restOpen pre gate openings post a log) E}[BrokenAt openings extractor (idx z.value) z] ≤
      Pr{let z ← runFrom (restExtract pre gate openings (idx a) a log) E}[
        Security.LeanPcs.BreaksExtraction extractor z] := by
  rcases ho : (openings a)[idx a]? with _ | o
  · -- no opening at `idx a`
    refine le_of_eq_of_le (Pr_runFrom_bind_eq_zero _ _ _ (fun b E ↦ ?_) E) zero_le
    refine Pr_runFrom_bind_eq_zero _ _ _ (fun vs E ↦ ?_) E
    refine Pr_runFrom_bind_eq_zero _ _ _ (fun c E ↦ ?_) E
    exact Pr_runFrom_pure_of_not E fun ⟨_, _, h, _⟩ ↦ by simp [ho] at h
  rcases hd : Spec.LeanPcs.decodeClaim Spec.Frame.logInvRate o.1 with _ | ⟨shape, commitment, claim⟩
  · -- the opening at `idx a` is no claim: it is rejected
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
  · -- the opening at `idx a` is a claim: the adversary opens it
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
      rw [show verifyOpening o = Spec.LeanPcs.verifyWith Rpm.queryPermutation ⟨n, Spec.Frame.logInvRate⟩
        commitment claim o.2 from verifyBytesWith_of_decode _ hd]
      refine Pr_runFrom_bind_mono _ _ _ _ _ (fun x E ↦ ?_) E
      by_cases hb : Security.LeanPcs.BreaksExtraction extractor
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

/-- **The adversary of the opening at `idx` makes the game's calls, `pre`'s and those of the
verifications before it**, at most `m` of them. -/
theorem adversaryAt_callsAtMost (idx : α → ℕ) {Q Qpre m : ℕ} (hidx : ∀ a, idx a ≤ m)
    (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpre : ∀ a, (pre a).QueryCostAtMost Rpm.permutationCallCost Qpre) :
    (adversaryAt game pre gate openings idx).CallsAtMost
      (Q + (Qpre + m * LeanPcs.verifierCallBound)) := by
  rw [Security.LeanPcs.ExtractionAdversary.CallsAtMost, LeanPcs.queryCostWithin_iff,
    Rpm.queryCostAtMost_permutationCallCost_iff, adversaryAt, Rpm.toOracleComp_bind,
    Rpm.toOracleComp_map, bind_map_left]
  refine LeanPcs.Sound.Calls.cost_bind (cost_vcv hgame) (fun a ↦ ?_) le_rfl
  rw [Rpm.toOracleComp_map, LeanPcs.queryCostAtMost_map_iff]
  rcases ho : (openings a)[idx a]? with _ | o
  · rw [commitAt_of_none pre gate openings ho]
    exact LeanPcs.Sound.Calls.cost_pure _ _
  rcases hd : Spec.LeanPcs.decodeClaim Spec.Frame.logInvRate o.1 with _ | ⟨shape, commitment, claim⟩
  · rw [commitAt_of_decode_none pre gate openings ho hd]
    exact LeanPcs.Sound.Calls.cost_pure _ _
  rw [commitAt_eq pre gate openings ho hd]
  dsimp only
  unfold openingPhaseAt
  rw [Rpm.toOracleComp_bind]
  refine LeanPcs.Sound.Calls.cost_bind (cost_vcv (hpre a)) (fun b ↦ ?_) le_rfl
  rw [Rpm.toOracleComp_bind]
  refine LeanPcs.Sound.Calls.cost_bind (b := 0) ?_ (fun _ ↦ LeanPcs.Sound.Calls.cost_pure _ 0)
    (Nat.add_zero _).le
  split
  · rw [HashSig.OverPermutation.mapM_natural (fun {_} ↦ Rpm.toOracleComp)
      (fun _ ↦ Rpm.toOracleComp_pure _) (fun _ _ ↦ Rpm.toOracleComp_bind _ _)]
    refine (LeanPcs.Sound.Calls.mapM_cost _ LeanPcs.verifierCallBound _ fun o _ ↦
      cost_vcv (verifyBytesWith_cost _ _ _)).mono ?_
    exact Nat.mul_le_mul_right _ ((List.length_take_le _ _).trans (hidx a))
  · exact LeanPcs.Sound.Calls.cost_pure _ _

/-- **The opening at `idx` of the game's value breaks at most as often as the extraction experiment of
`adversaryAt`.** -/
theorem Pr_brokenAt_le (extractor : Security.LeanPcs.CommitmentExtractor) (idx : α → ℕ) :
    Rpm.Pr (Rpm.run (openingExperiment game pre gate openings post))
        (fun z ↦ BrokenAt openings extractor (idx z.value) z) ≤
      Rpm.Pr (Rpm.run (Security.LeanPcs.extractionExperiment Spec.Frame.logInvRate
        (adversaryAt game pre gate openings idx))) (Security.LeanPcs.BreaksExtraction extractor) := by
  refine Pr_run_le_of_runFrom _ _ _ _ ?_
  rw [openingExperiment_eq, extractionExperiment_adversaryAt]
  exact Pr_runFrom_bind_mono _ _ _ _ _
    (fun p E ↦ Pr_restOpen_le pre gate openings post extractor idx p.1 p.2 E) []

end Opening

/-- More calls, a larger bound. -/
theorem extractionBound_mono {Q Q' : ℕ} (h : Q ≤ Q') :
    Security.LeanPcs.extractionBound Q ≤ Security.LeanPcs.extractionBound Q' := by
  unfold Security.LeanPcs.extractionBound
  have h' : (Q : ℚ) ≤ Q' := by exact_mod_cast h
  gcongr

/-! ## Several openings -/

section Openings

variable {α β γ : Type} (game : Rpm.Comp α) (pre : α → Rpm.Comp β) (gate : α → β → Bool)
  (openings : α → List (List UInt8 × List UInt8)) (post : α → β → List Bool → Rpm.Comp γ)

/-- **`k` openings chosen from the game's value, for an extractor with leanPCS's extraction.** A game
of at most `Q` calls and a check of at most `Qpre`, and `k` indices read off the game's value, each at
most `m`: the opening at one of them is accepted while its claim does not hold of the words the
extractor reads from the game's log, with probability at most
`k · extractionBound (Q + Qpre + m · verifierCallBound)`. -/
theorem openings_extracted_idx (extractor : Security.LeanPcs.CommitmentExtractor)
    (hext : Security.LeanPcs.Extraction extractor) {Q Qpre m : ℕ} (k : ℕ) (idx : ℕ → α → ℕ)
    (hidx : ∀ j < k, ∀ a, idx j a ≤ m)
    (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpre : ∀ a, (pre a).QueryCostAtMost Rpm.permutationCallCost Qpre) :
    Rpm.Pr (Rpm.run (openingExperiment game pre gate openings post))
        (fun z ↦ ∃ j < k, BrokenAt openings extractor (idx j z.value) z) ≤
      k * Security.LeanPcs.extractionBound (Q + (Qpre + m * LeanPcs.verifierCallBound)) := by
  calc _ ≤ ∑ j ∈ Finset.range k, Rpm.Pr (Rpm.run (openingExperiment game pre gate openings post))
          (fun z ↦ BrokenAt openings extractor (idx j z.value) z) := Pr_run_exists_lt_le _ k _
    _ ≤ ∑ _j ∈ Finset.range k,
          Security.LeanPcs.extractionBound (Q + (Qpre + m * LeanPcs.verifierCallBound)) :=
        Finset.sum_le_sum fun j hj ↦ (Pr_brokenAt_le game pre gate openings post extractor
          (idx j)).trans (hext _ _ _ (adversaryAt_callsAtMost game pre gate openings (idx j)
            (hidx j (Finset.mem_range.mp hj)) hgame hpre))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The first `k` openings, for an extractor with leanPCS's extraction**: one of them is accepted
while its claim does not hold of the words the extractor reads from the game's log, with probability
at most `k · extractionBound (Q + Qpre + k · verifierCallBound)` (`openings_extracted_idx`). -/
theorem openings_extracted_lt (extractor : Security.LeanPcs.CommitmentExtractor)
    (hext : Security.LeanPcs.Extraction extractor) {Q Qpre : ℕ} (k : ℕ)
    (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpre : ∀ a, (pre a).QueryCostAtMost Rpm.permutationCallCost Qpre) :
    Rpm.Pr (Rpm.run (openingExperiment game pre gate openings post))
        (fun z ↦ ∃ i < k, BrokenAt openings extractor i z) ≤
      k * Security.LeanPcs.extractionBound (Q + (Qpre + k * LeanPcs.verifierCallBound)) :=
  openings_extracted_idx game pre gate openings post extractor hext k (fun j _ ↦ j)
    (fun _ hj _ ↦ hj.le) hgame hpre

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

end
