module

public import LeanVM.Protocol.EndToEnd.Candidates
public import LeanVM.Protocol.Whir.Sound.Candidates
public import LeanVM.Protocol.Whir.Sound.Queries
import LeanVM.Protocol.ToArkLib.Whir.Interleaved
import LeanVM.Protocol.Whir.Sound.Prob
import LeanVM.Protocol.ToArkLib.Whir.Counting
import LeanVM.Protocol.Field
public import LeanPcs.Protocol.Whir.Sound.FoldRound
public import LeanPcs.Protocol.Whir.Sound.Weights
public import LeanPcs.Protocol.Whir.Sound.Tuple
import LeanVM.ToMathlib.List
public import LeanVM.Protocol.Compile.SpecRules.Leaves
import LeanVM.Protocol.Whir.NovelCode
public import LeanVM.Protocol.Whir.Sound.Novel
public import LeanVM.Protocol.Whir.Sound.Lanes
public import LeanVM.Protocol.Whir.NovelBasis
public import LeanPcs.Protocol.Compile.Prog
public import LeanVM.Protocol.Compile.Spec
public import LeanVM.Protocol.Compile.SpecRules.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeanVM.Protocol.Compile.SpecRules.Bind
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Spec.Verifier.Lib
import LeanVM.Protocol.Whir.SubspaceAt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
public import LeanVM.Protocol.Whir.Sound.Spec

/-!
# The specification of the WHIR opening

The round-by-round analysis of `verify_whir` (Annex B, `thm:rbr`) gives the doom specifications of
the opening's parts, in the order the verifier runs. The level-0 list, the groups of challenges,
the running state, the moves under a commitment invariant and the tail rounds are upstream's, in
`LeanVM.Protocol.Whir.Sound`. This module gives the parts below.

* the lane oracles of committed words (`laneO`);
* the fold rounds (`RoundInv`);
* the level interface's facts;
* a level with a next one (`LevelPre`, `MidOK`, `midTailSpec`);
* the final level (`finalTailSpec`);
* the starting relation (`levelPre_zero`);
* the ladder, the trace and the opening's starting relation (`LadderOK`, `traceGood`,
  `OpeningPre`).
-/

namespace LeanPcs.Protocol.Whir.Sound
open LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

@[expose] public section

/-!
## The running state of `verify_whir`

`LeanVM.Protocol.Verifier.WhirState` (`verify_whir`'s locals, `crates/verifier/src/whir.rs`)
holds the running claim, every fold round's `α`, and the glued claims, whose weights are only
evaluated at the terminal point. Upstream's `LeanVM.Protocol.Whir.Sound.runW` reads it as a
weighted claim, and upstream's `LeanVM.Protocol.Whir.Sound.foldsA` folds an oracle by a level's
rounds.

* `laneO i cs`: the lane oracle of commitment `i`: lane `j` of column `v` is word `j` of the
  leaf (level `0`, `row.map ofK`) or entry `j` of the leaf regrouped into `E`, three limbs
  per lane (deeper levels, `extRow`).
-/

section

open LeanVM.Parameters LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
  LeanPcs.Field Finset
open LeanVM.Protocol.KeccakHash (digestHalves)

/-! ### Lane oracles of committed words -/

/-- The lanes of a leaf: its words at level `0`, regrouped into `E` deeper. -/
def lanesOf (i : ℕ) (row : List K) : List E :=
  if i = 0 then row.map ofK else extRow row

/-- **The lane oracle of commitment `i`**: lane `j` of column `v`. -/
def laneO (i : ℕ) (cs : List (ℕ × ℕ × Word)) (n : ℕ) : ℕ → Fin n → E :=
  fun j v ↦ (lanesOf i (Sound.wordOf cs i v)).getD j 0

/-- The width of commitment `i`'s leaves for `2^ℓ` lanes: one word per lane at level `0`, three
deeper. -/
def wdOf (i ℓ : ℕ) : ℕ := if i = 0 then 2 ^ ℓ else 3 * 2 ^ ℓ

theorem length_extRow (m : ℕ) : ∀ (l : List K), l.length = 3 * m → (extRow l).length = m
  | c0 :: c1 :: c2 :: rest, h => by
    rw [extRow, List.length_cons]
    cases m with
    | zero => simp at h
    | succ m => rw [length_extRow m rest (by simp at h; omega)]
  | [c0, c1], h => by simp at h; omega
  | [c0], h => by simp at h; omega
  | [], h => by simp only [List.length_nil, zero_eq_mul, OfNat.ofNat_ne_zero, false_or] at h; subst h; rfl

/-- Upstream's lanes of a leaf of `wdOf i ℓ` words are `lanesOf`'s: a level-`0` leaf needs no zero lane. -/
theorem lanesOf_upstream {i ℓ : ℕ} {row : List K} (h : row.length = wdOf i ℓ) :
    LeanVM.Protocol.Verifier.lanesOf i ℓ row = lanesOf i row := by
  unfold LeanVM.Protocol.Verifier.lanesOf lanesOf
  unfold wdOf at h
  split_ifs at h ⊢
  · simp [h]
  · rfl

/-- The lanes of a well-shaped leaf: `2^ℓ` of them. -/
theorem length_lanesOf {i ℓ : ℕ} (row : List K) (h : row.length = wdOf i ℓ) :
    (lanesOf i row).length = 2 ^ ℓ := by
  unfold lanesOf
  unfold wdOf at h
  split_ifs at h ⊢ with hi
  · simp [h]
  · exact length_extRow _ row h

theorem laneO_append (cs : List (ℕ × ℕ × Word)) (x : ℕ × ℕ × Word) {i : ℕ} (h : i < cs.length)
    (n : ℕ) : laneO i (cs ++ [x]) n = laneO i cs n := by
  funext j v
  simp [laneO, wordOf_append cs x h]

end

/-!
## The fold rounds

A level's fold rounds are the plain sumcheck `sumcheck s.claim 3 (List.replicate ℓ none)`
(`LeanVM.Protocol.Verifier.whirLevels`, `crates/verifier/src/whir.rs`): each round reads its
quadratic (`sumcheckRoundPoly 3 σ none`) and draws `α`, the claim the quadratic at `α`, and the
`α`s are appended to the state's.

* `RoundInv`: the doom of Annex B's round-by-round argument after the rounds `alphas` of level `i`
  (`thm:rbr`, "after the batching challenge and after each fold message"): the state has
  `pre + j` `α`s, the level's code has `κ = μ − pre − ℓ`, the glued claims are well formed, and
  every tuple of degree at most the level's `d` agreeing with the oracle of commitment `i` folded
  by the level's `j` rounds (`foldsA`, `ℓ − j` lane variables left) on at least `A` columns
  violates the running claim `(runW w ℓ₀ s, s.claim)`, relativised to the level's predicate
  pulled back through the rounds (upstream's `LeanVM.Protocol.Whir.Sound.predFrom`, `roundPred`).
* `roundInv_step`: after a challenge off the escapes, the invariant holds with one more round
  (upstream's `LeanVM.Protocol.Whir.Sound.stepSt`).
-/

section

open LeanVM.Parameters LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
  LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Compile.VerifierProgram Finset

/-! ### The invariant -/

section

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (pre : ℕ)
  (B : List (ℕ × ℕ × Word) → TPred)

/-- The level's predicate after the rounds `alphas`, on the oracle of commitment `i`. -/
def roundPred (alphas : List E) (cs : List (ℕ × ℕ × Word)) : TPred :=
  predFrom P.dom P.deg P.A (laneO i cs P.n) alphas (B cs)

/-- **The fold invariant** after the rounds `alphas` of level `i`, relativised to the level's
predicate `B` pulled back through the rounds. -/
def RoundInv (s : WhirState) (alphas : List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  s.alphas.length = pre + alphas.length ∧ alphas.length ≤ P.ℓ ∧ P.κ + pre + P.ℓ = μ ∧
    GluedOK μ s ∧
    TViol P.κ P.dom (rowsOf (P.ℓ - alphas.length) (foldsA alphas (laneO i cs P.n)))
      (runW w ℓ₀ s) s.claim P.A P.deg (roundPred i P B alphas cs (P.ℓ - alphas.length))

end

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred}

/-- After a challenge off the escapes, the invariant with one more round. -/
theorem roundInv_step (s : WhirState) (alphas : List E) (quad : List E) (α : E)
    (cs : List (ℕ × ℕ × Word)) (hlen : s.alphas.length = pre + alphas.length)
    (hj : alphas.length < P.ℓ) (hκ : P.κ + pre + P.ℓ = μ) (hg : GluedOK μ s)
    (hT : α ∉ foldEsc P.κ P.dom (rowsOf (P.ℓ - (alphas.length + 1) + 1)
      (foldsA alphas (laneO i cs P.n))) (runW w ℓ₀ s) P.A P.deg
      (roundPred i P B alphas cs (P.ℓ - (alphas.length + 1) + 1)) quad) :
    RoundInv μ ℓ₀ w i P pre B (stepSt s α (polyEval quad α)) (alphas ++ [α]) cs := by
  simp only [foldEsc, mem_filter, mem_univ, true_and, not_not] at hT
  refine ⟨by simp [stepSt, hlen]; omega, by simp; omega, hκ, fun g hgm ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hg g hgm
    exact ⟨by simp [stepSt]; omega, h2⟩
  · have hfun : runW w ℓ₀ (stepSt s α (polyEval quad α)) = fun r ↦ runW w ℓ₀ s (α :: r) :=
      funext (runW_fold w ℓ₀ s _ α fun g hgm ↦ (hg g hgm).1)
    rw [hfun, List.length_append, List.length_singleton, rowsOf_foldsA_concat]
    simp only [roundPred, predFrom_concat] at hT ⊢
    exact hT

end

/-!
## The level interface's facts

For a level `i` with code `P` and the next level's code `P'` (`P.κ = P'.ℓ + P'.κ`):

* `ShapeOK i P cs`: commitment `i` has the level's height `κ + R` and leaves of `wdOf i ℓ` words.
* `cOf P i cs alphas q`: the value the verifier derives from the opened row at `q` (`batched` in
  `whirLevels`): the folded oracle at `x_q` (`batchedOf_eq`).
* `nextInv_of`: after `λ`, if no member of the next list satisfies the glued claim, the next
  level's invariant `RoundInv` holds with no round.
-/

section

open LeanVM.Parameters LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
  LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Compile.VerifierProgram Finset Polynomial

/-- Commitment `i` has the level's shape. -/
def ShapeOK (i : ℕ) (P : LevelCode) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∃ W, cs[i]? = some (P.κ + P.R, wdOf i P.ℓ, W) ∧ ∀ v, (W v).length = wdOf i P.ℓ

/-- The value the verifier derives from the opened row at `q`. -/
noncomputable def cOf (P : LevelCode) (i : ℕ) (cs : List (ℕ × ℕ × Word)) (alphas : List E)
    (q : ℕ) : E :=
  if h : q < P.n then foldsA alphas (laneO i cs P.n) 0 ⟨q, h⟩ else 0

/-- The verifier's batch of the opened rows (`batched` in `whirLevels`). -/
def batchedOf (index : ℕ) (alphas queryWeights : List E) (words : List (List K)) : E :=
  sumE (List.zipWith (fun row queryWeight ↦
    queryWeight * foldRow (LeanVM.Protocol.Verifier.lanesOf index alphas.length row) alphas) words queryWeights)

/-- **The verifier's batch** is `Σ_k λ^k c'(q_k)` with `c' = cOf`. -/
theorem batchedOf_eq (P : LevelCode) (i : ℕ) (cs : List (ℕ × ℕ × Word)) (hS : ShapeOK i P cs)
    (alphas : List E) (hr : alphas.length = P.ℓ) (qs : List ℕ) (hq : ∀ q ∈ qs, q < P.n) (lam : E) :
    batchedOf i alphas (powers lam qs.length) (qs.map (Sound.wordOf cs i)) =
      ∑ k : Fin qs.length, lam ^ (k : ℕ) * cOf P i cs alphas qs[k] := by
  rw [← sum_zip_powers]
  unfold batchedOf
  rw [sumE_zipWith_map (fun row ↦ foldRow (LeanVM.Protocol.Verifier.lanesOf i alphas.length row) alphas)
    (Sound.wordOf cs i) qs _ (length_powers _ _)]
  refine congrArg List.sum (List.map_congr_left fun wq hwq ↦ ?_)
  have hlt := hq _ (List.of_mem_zip hwq).2
  obtain ⟨W, hW, hlen⟩ := hS
  have hwd : (Sound.wordOf cs i wq.2).length = wdOf i alphas.length := by
    rw [hr, wordOf_eq hW]; exact hlen _
  have hrow : (lanesOf i (Sound.wordOf cs i wq.2)).length = 2 ^ alphas.length := length_lanesOf _ hwd
  rw [lanesOf_upstream hwd]
  simp only [cOf, hlt, ↓reduceDIte]
  rw [foldRow_eq alphas _ hrow]
  rfl

/-! ### The next level's predicate -/

/-- **The next level's predicate on a tuple `U`**: the polynomial of `U`'s message,
`P*_U = P_(g_U)`, satisfies level `i`'s predicate after its rounds. -/
def nextBn (i : ℕ) (P P' : LevelCode) (hκ : P.κ = P'.ℓ + P'.κ) (B : List (ℕ × ℕ × Word) → TPred)
    (alphas : List E) (cs : List (ℕ × ℕ × Word)) (U : (Fin P'.ℓ → Bool) → E[X]) : Prop :=
  roundPred i P B alphas cs 0 fun _ ↦ msgPoly P.κ (joinMsg hκ (msgT P'.κ U))

/-- `nextBn` as the next level's predicate on tuples of every lane count (only `P'.ℓ` lanes
count). -/
def nextPred (i : ℕ) (P P' : LevelCode) (hκ : P.κ = P'.ℓ + P'.κ)
    (B : List (ℕ × ℕ × Word) → TPred) (alphas : List E) : List (ℕ × ℕ × Word) → TPred :=
  fun cs m U ↦ ∀ h : m = P'.ℓ, nextBn i P P' hκ B alphas cs (h ▸ U)

theorem roundPred_append {i : ℕ} {P : LevelCode} {B : List (ℕ × ℕ × Word) → TPred}
    (hB : PredStable i B) (rounds : List E) (cs : List (ℕ × ℕ × Word))
    (x : ℕ × ℕ × Word) (h : i < cs.length) :
    roundPred i P B rounds (cs ++ [x]) = roundPred i P B rounds cs := by
  rw [roundPred, roundPred, laneO_append _ _ h, hB cs x h]

theorem predStable_nextPred {i : ℕ} {P P' : LevelCode} {hκ : P.κ = P'.ℓ + P'.κ}
    {B : List (ℕ × ℕ × Word) → TPred} (hB : PredStable i B) (rounds : List E) :
    PredStable (i + 1) (nextPred i P P' hκ B rounds) := by
  intro cs x h
  funext m U
  simp only [nextPred, nextBn, roundPred_append hB rounds cs x (by omega)]

/-! ### The next level's invariant -/

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred}

/-- **After `λ`**: if no member of the next list satisfies the glued claim, the next level's
invariant holds with no round. -/
theorem nextInv_of (hκ : P.κ = P'.ℓ + P'.κ) (s : WhirState) (rounds : List E)
    (cs : List (ℕ × ℕ × Word)) (hI : RoundInv μ ℓ₀ w i P pre B s rounds cs)
    (hr : rounds.length = P.ℓ) (z : List E) (hz : z.length = P.κ)
    (y : E) (qs : List ℕ) (c' : ℕ → E) (lam batched : E)
    (hb : batched = ∑ k : Fin qs.length, lam ^ (k : ℕ) * c' qs[k])
    (hlam : ¬ ∃ U ∈ tlist P'.dom (rowsOf P'.ℓ (laneO (i + 1) cs P'.n)) P'.A P'.deg,
      nextBn i P P' hκ B rounds cs U ∧
      ∑ x, gluedW (runW w ℓ₀ s) z P.κ qs lam (bitsL x) * joinMsg hκ (msgT P'.κ U) x =
        gluedV s.claim y qs c' lam) :
    RoundInv μ ℓ₀ w (i + 1) P' (pre + P.ℓ) (nextPred i P P' hκ B rounds)
      (glueLevel s lam P.κ z y qs (powers lam qs.length) batched) [] cs := by
  obtain ⟨hlen, -, hκ₀, hg, -⟩ := hI
  have hgl := glueLevel_eq s lam P.κ z y qs (powers lam qs.length) batched
  refine ⟨by rw [hgl]; simp [hlen, hr], by simp, by omega, ?_, ?_⟩
  · intro c hc
    rw [hgl] at hc ⊢
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with hc | rfl | rfl
    · exact hg c hc
    · refine ⟨le_rfl, ?_⟩
      rw [show μ - s.alphas.length = z.length by omega]
      exact isMultiaffine_eqEval z
    · refine ⟨le_rfl, ?_⟩
      rw [show μ - s.alphas.length = P.κ by omega]
      exact isMultiaffine_inducedWeight P.κ qs _ (length_powers _ _)
  · intro U hU hag hBU heq
    refine hlam ⟨U, (mem_tlist _ _ _ _ _).mpr ⟨hU, by simpa [foldsA_nil] using hag⟩, hBU rfl, ?_⟩
    change claimSum _ (msgT P'.κ U) = _ at heq
    rw [← sum_joinMsg hκ] at heq
    simp only [runW_glueLevel] at heq
    rw [heq, hgl, hb, gluedV]

end

/-!
## A level with a next one

`whirLevels` on `level :: next :: rest` (`crates/verifier/src/whir.rs`): the level's fold
rounds, then `midTailC`: the next commitment, the out-of-domain point (`eOod`), its value, a
`17`-bit grind, then the positions (upstream's `LeanVM.Protocol.Whir.Sound.eQuery`) and `λ`
(`eLam`) in one message after that grind, the openings, the glued claim, and the next level.

`LevelPre μ ℓ₀ w i P pre s cs`: the doom at the start of level `i`: the invariant with no round,
and the level's commitment is the last, of the level's shape. `MidOK P P' t εmax`: the level's
code relations and its groups' escapes within `εmax` after their grinds. `midTailSpec`: from the
invariant after all its rounds, the groups escape within `εmax` after their grinds.
-/

section

open LeanVM.Parameters LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
  LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Compile.VerifierProgram Finset

/-! ### The program -/

/-- The rest of a level with a next one, after its fold rounds `alphas` (in the state `s`), its
continuation `k` given the next level's state. -/
def midTailC {α : Type} (logN : ℕ) (index : ℕ) (level next : LeanVM.Parameters.Whir.Level)
    (k : WhirState → VerifierProgram α) (s : WhirState) (alphas : List E) : VerifierProgram α :=
  readCommitment (levelHeight (logN - s.alphas.length) next) (3 * 2 ^ next.fold) >>= fun _ ↦
  sampleChallenges (logN - s.alphas.length) >>= fun z ↦
  readScalar >>= fun y ↦
  grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits >>= fun _ ↦
  sampleQueries (logN - s.alphas.length + level.logInvRate) level.queries >>= fun qs ↦
  sampleChallenge >>= fun lam ↦
  queryOpenings index qs >>= fun words ↦
  k (glueLevel s lam (logN - s.alphas.length) z y qs (powers lam qs.length)
    (batchedOf index alphas (powers lam qs.length) words))

/-! ### The doom and the hypotheses -/

/-- **The doom at the start of level `i`**: the invariant with no round, and commitment `i` is the
last, of the level's shape. -/
def LevelPre (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (pre : ℕ)
    (B : List (ℕ × ℕ × Word) → TPred) (s : WhirState) (cs : List (ℕ × ℕ × Word)) : Prop :=
  RoundInv μ ℓ₀ w i P pre B s [] cs ∧ ShapeOK i P cs ∧ cs.length = i + 1

/-- The out-of-domain point's escape: `C(L', 2) κ |E|^(κ−1) / |E|^κ`, i.e. `C(L', 2) κ / |E|`. -/
noncomputable def eOod (P P' : LevelCode) : ENNReal :=
  (Fintype.card E : ENNReal)⁻¹ ^ P.κ *
    (((LevelCode.listMax P').choose 2 * (P.κ * Fintype.card E ^ (P.κ - 1)) : ℕ) : ENNReal)

/-- The batching challenge's escape: `(t + 1) L' / |E|`, over the `t + 2` claims it batches
(the running claim, the out-of-domain claim, the `t` queries). -/
noncomputable def eLam (P' : LevelCode) (t : ℕ) : ENNReal :=
  (((t + 1) * LevelCode.listMax P' : ℕ) : ENNReal) / Fintype.card E

/-- **A level with a next one**: the codes' relations and the groups' escapes within `εmax`
after their grinds. -/
structure MidOK (P P' : LevelCode) (t : ℕ) (εmax : ENNReal) : Prop where
  hκ : P.κ = P'.ℓ + P'.κ
  hℓ : 1 ≤ P.ℓ
  hA : 1 ≤ P.A
  gap : P'.n * P'.deg < P'.A * P'.A
  eO : eOod P P' ≤ εmax
  eO1 : eOod P P' < 1
  eQ : (2 : ENNReal)⁻¹ ^ LeanVM.Parameters.Whir.queryGrindingBits * (eQuery P t + eLam P' t) ≤ εmax
  eQ1 : eQuery P t < 1

/-! ### The steps -/

section Steps

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred}

/-- The commitment appends the next level's word, of its shape. -/
theorem mid_commit {logN : ℕ} {next : LeanVM.Parameters.Whir.Level} (hκ : P.κ = P'.ℓ + P'.κ)
    (hnext : next.fold = P'.ℓ ∧ next.logInvRate = P'.R) (s : WhirState)
    (rounds : List E) (cs : List (ℕ × ℕ × Word))
    (hI : RoundInv μ ℓ₀ w i P pre B s rounds cs) (hB : PredStable i B) (hS : ShapeOK i P cs)
    (hlen : cs.length = i + 1)
    (hmu : logN - s.alphas.length = P.κ) (W : Word) (hW : WellShaped (3 * 2 ^ next.fold) W) :
    RoundInv μ ℓ₀ w i P pre B s rounds
        (cs ++ [(levelHeight (logN - s.alphas.length) next, 3 * 2 ^ next.fold, W)]) ∧
      ShapeOK i P (cs ++ [(levelHeight (logN - s.alphas.length) next, 3 * 2 ^ next.fold, W)]) ∧
      ShapeOK (i + 1) P'
        (cs ++ [(levelHeight (logN - s.alphas.length) next, 3 * 2 ^ next.fold, W)]) ∧
      (cs ++ [(levelHeight (logN - s.alphas.length) next, 3 * 2 ^ next.fold, W)]).length =
        i + 2 := by
  have hi : i < cs.length := by omega
  refine ⟨?_, ?_, ?_, by simp [hlen]⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    exact ⟨h1, h2, h3, h4, by rw [laneO_append _ _ hi, roundPred_append hB rounds cs _ hi]; exact h5⟩
  · obtain ⟨W₀, hW₀, hl⟩ := hS
    exact ⟨W₀, by rw [List.getElem?_append_left hi]; exact hW₀, hl⟩
  · refine ⟨W, ?_, fun v ↦ ?_⟩
    · rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
      refine ⟨by rw [levelHeight, hmu, hnext.1, hnext.2, hκ]; omega, by simp [wdOf, hnext.1]⟩
    · rw [hW v]; simp [wdOf, hnext.1]

end Steps

/-! ### The interface's doom -/

section Interface

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P P' : LevelCode) (pre : ℕ)
  (B : List (ℕ × ℕ × Word) → TPred)

/-- After the next commitment. -/
def MidI1 (s : WhirState) (rounds : List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  RoundInv μ ℓ₀ w i P pre B s rounds cs ∧ ShapeOK i P cs ∧ ShapeOK (i + 1) P' cs ∧
    cs.length = i + 2 ∧ rounds.length = P.ℓ

/-- After the out-of-domain point. -/
def MidI2 (s : WhirState) (rounds : List E) (z : List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  MidI1 μ ℓ₀ w i P P' pre B s rounds cs ∧ z.length = P.κ ∧
    OodSep P' (rowsOf P'.ℓ (laneO (i + 1) cs P'.n)) z

/-- After the query positions. -/
def MidI3 (hκ : P.κ = P'.ℓ + P'.κ) (s : WhirState) (rounds : List E) (z : List E) (y : E)
    (qs : List ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  MidI2 μ ℓ₀ w i P P' pre B s rounds z cs ∧ (∀ q ∈ qs, q < P.n) ∧
    QDoom P P' hκ (rowsOf P'.ℓ (laneO (i + 1) cs P'.n)) (runW w ℓ₀ s) s.claim z y
      (cOf P i cs rounds) (nextBn i P P' hκ B rounds cs) qs

end Interface

section Escapes

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred}

open Classical in
/-- **The out-of-domain point's escape** is at most `eOod`. -/
theorem escRet_mid_ood_le (hκ : P.κ = P'.ℓ + P'.κ) (gap : P'.n * P'.deg < P'.A * P'.A)
    (s : WhirState) (rounds : List E) (h₀ : List Ev)
    (hI : MidI1 μ ℓ₀ w i P P' pre B s rounds (commits h₀)) :
    escRet (fun z h ↦ MidI2 μ ℓ₀ w i P P' pre B s rounds z (commits h)) h₀ []
      (sampleChallenges P.κ) ≤ eOod P P' := by
  set Q' := rowsOf P'.ℓ (laneO (i + 1) (commits h₀) P'.n)
  refine (escRet_oodPoint_le _ P.κ h₀ (univ.filter fun f : Fin P.κ → E ↦
    ¬ OodSep P' Q' (List.ofFn f)) fun f hf ↦ ?_).trans ?_
  · simp only [mem_filter, mem_univ, true_and]
    intro hsep
    exact hf ⟨hI, by simp, hsep⟩
  · rw [eOod]
    gcongr
    exact (card_oodSep_bad_le P' hκ Q').trans
      (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (card_tlist_le_listBound _ _ _ _ gap)))

open Classical in
/-- **The query group's escape** is at most `eQuery`. -/
theorem escRet_mid_queries_le (hκ : P.κ = P'.ℓ + P'.κ) (hA : 1 ≤ P.A) (s : WhirState)
    (rounds : List E) (z : List E) (y : E) (t : ℕ) (h₀ : List Ev)
    (hI : MidI2 μ ℓ₀ w i P P' pre B s rounds z (commits h₀)) :
    escRet (fun qs h ↦ MidI3 μ ℓ₀ w i P P' pre B hκ s rounds z y qs (commits h) ∧
      qs.length = t) h₀ [] (sampleQueries (P.κ + P.R) t) ≤ eQuery P t := by
  obtain ⟨⟨hR, hS, hS', hlen, hr⟩, hz, hsep⟩ := hI
  set C : Fin P.n → E := fun v ↦ foldsA rounds (laneO i (commits h₀) P.n) 0 v
  have hviol : TViol P.κ P.dom (fun _ : Fin 0 → Bool ↦ C) (runW w ℓ₀ s) s.claim P.A
      P.deg (roundPred i P B rounds (commits h₀) 0) := by
    have h5 := hR.2.2.2.2
    rw [tviol_rowsOf_congr (B := roundPred i P B rounds (commits h₀))
      (show P.ℓ - rounds.length = 0 by omega)] at h5
    have hrow : rowsOf 0 (foldsA rounds (laneO i (commits h₀) P.n)) =
        fun _ : Fin 0 → Bool ↦ C := by
      funext u v
      simp [rowsOf, C, bitsToNat]
    rwa [hrow] at h5
  obtain ⟨S, hScard, hSq⟩ := exists_agreeSet P P' hκ hA (rowsOf P'.ℓ (laneO (i + 1) (commits h₀) P'.n))
    C (runW w ℓ₀ s) s.claim z y (cOf P i (commits h₀) rounds) (fun q h ↦ by simp [cOf, h, C])
    (Bfin := roundPred i P B rounds (commits h₀) 0) (Bn := nextBn i P P' hκ B rounds (commits h₀))
    (fun _ h ↦ h) hviol hsep
  have hdepth : 1 ≤ P.κ + P.R := by have := P.hR; omega
  refine (escRet_queries_le (fun qs cs ↦ MidI3 μ ℓ₀ w i P P' pre B hκ s rounds z y qs cs ∧
      qs.length = t) (P.κ + P.R) t hdepth (by have := P.h64; omega) h₀
    (fun j ↦ ∃ h : j < P.n, (⟨j, h⟩ : Fin P.n) ∈ S) fun qs hqs hl hQ q hq ↦ ?_).trans ?_
  · refine ⟨hqs q hq, hSq qs (fun hD ↦ hQ ⟨⟨⟨⟨hR, hS, hS', hlen, hr⟩, hz, hsep⟩,
      hqs, hD⟩, hl⟩) q hq (hqs q hq)⟩
  · rw [eQuery, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    have : (univ.filter fun j : Fin (2 ^ (P.κ + P.R)) ↦
        ∃ h : (j : ℕ) < P.n, (⟨j, h⟩ : Fin P.n) ∈ S).card ≤ P.A - 1 := by
      refine le_trans (card_le_card fun j hj ↦ ?_) (by omega : S.card ≤ P.A - 1)
      obtain ⟨-, h, hjS⟩ := mem_filter.mp hj
      exact hjS
    exact_mod_cast this

end Escapes

/-! ### The batching challenge -/

section Lambda

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred}

open Classical in
/-- **The batching challenge's escape**: at most `(t + 1) L'` values of `λ` leave the next
level's doom, the rows being the words' at the positions. -/
theorem card_mid_lambda_le (hκ : P.κ = P'.ℓ + P'.κ) (gap : P'.n * P'.deg < P'.A * P'.A)
    (s : WhirState) (rounds : List E) (z : List E) (y : E) (qs : List ℕ)
    (cs : List (ℕ × ℕ × Word)) (hI : MidI3 μ ℓ₀ w i P P' pre B hκ s rounds z y qs cs) :
    (univ.filter fun lam ↦ ¬ LevelPre μ ℓ₀ w (i + 1) P' (pre + P.ℓ)
      (nextPred i P P' hκ B rounds) (glueLevel s lam P.κ z y qs (powers lam qs.length)
        (batchedOf i rounds (powers lam qs.length) (qs.map (Sound.wordOf cs i)))) cs).card ≤
      (qs.length + 1) * LevelCode.listMax P' := by
  obtain ⟨⟨⟨hR, hS, hS', hlen, hr⟩, hz, hsep⟩, hqs, hQ⟩ := hI
  have hb := fun lam ↦ batchedOf_eq P i cs hS rounds hr qs hqs lam
  refine (card_le_card fun lam hlam ↦ ?_).trans ((card_lambda_bad_le P P' hκ _ (runW w ℓ₀ s)
    s.claim z y (cOf P i cs rounds) (nextBn i P P' hκ B rounds cs) qs
    hqs hQ).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_tlist_le_listBound _ _ _ _ gap)))
  simp only [mem_filter, mem_univ, true_and] at hlam ⊢
  by_contra hno
  refine hlam ⟨?_, hS', hlen⟩
  exact nextInv_of hκ s rounds cs hR hr z hz y qs (cOf P i cs rounds) lam _ (hb lam) hno

end Lambda

/-! ### The specification -/

section Spec

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P P' : LevelCode) (pre : ℕ)
  (B : List (ℕ × ℕ × Word) → TPred)

open Classical in
/-- **The rest of a level with a next one**: from the invariant after all its rounds, the
groups escape within `εmax` after their grinds and the next level starts in its doom. -/
noncomputable def midTailSpec {α : Type} {Post : α → List Ev → Prop} {εmax T : ENNReal}
    (logN : ℕ) (level next : LeanVM.Parameters.Whir.Level) (hlogN : logN = μ)
    (hlev : level.fold = P.ℓ ∧ level.logInvRate = P.R)
    (hnext : next.fold = P'.ℓ ∧ next.logInvRate = P'.R) (M : MidOK P P' level.queries εmax)
    (hB : PredStable i B) (s : WhirState) (rounds : List E)
    (k : WhirState → VerifierProgram α)
    (cont : ∀ s', Compile.Spec (k s')
      (fun h ↦ LevelPre μ ℓ₀ w (i + 1) P' (pre + P.ℓ) (nextPred i P P' M.hκ B rounds) s'
        (commits h)) Post εmax 0 T) :
    Compile.Spec (midTailC logN i level next k s rounds)
      (fun h ↦ (RoundInv μ ℓ₀ w i P pre B s rounds (commits h) ∧
        (ShapeOK i P (commits h) ∧ (commits h).length = i + 1)) ∧ rounds.length = P.ℓ)
      Post εmax 0 T :=
  if hmu : logN - s.alphas.length = P.κ ∧ rounds.length = P.ℓ then
  (commitInv (T := eOod P P' + 0)
      (fun cs ↦ (RoundInv μ ℓ₀ w i P pre B s rounds cs ∧ (ShapeOK i P cs ∧ cs.length = i + 1)) ∧
        rounds.length = P.ℓ)
      (MidI1 μ ℓ₀ w i P P' pre B s rounds) _ _ (fun cs W hI hW ↦ by
        obtain ⟨⟨hR, hshape, hlen⟩, hr⟩ := hI
        obtain ⟨h1, h2, h3, h4⟩ := mid_commit (logN := logN) M.hκ hnext s rounds cs hR hB
          hshape hlen hmu.1 W hW
        exact ⟨h1, h2, h3, h4, hr⟩) (by simpa using M.eO)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ MidI1 μ ℓ₀ w i P P' pre B s rounds (commits h))
    (Post := fun z h ↦ MidI2 μ ℓ₀ w i P P' pre B s rounds z (commits h)) (T := 0)
    (noMoves_sampleN _).noMove M.eO1 fun h₀ hp ↦ by
      rw [hmu.1]
      exact escRet_mid_ood_le M.hκ M.gap s rounds h₀ hp).bind' fun z ↦
  (readInv (MidI2 μ ℓ₀ w i P P' pre B s rounds z) (T := 0) zero_le).bind' fun y ↦
  (grindInv (MidI2 μ ℓ₀ w i P P' pre B s rounds z)
    (b := LeanVM.Parameters.Whir.queryGrindingBits) (by decide)
    (T := eQuery P level.queries + (eLam P' level.queries + 0))
    (by simpa using M.eQ)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ MidI2 μ ℓ₀ w i P P' pre B s rounds z (commits h))
    (Post := fun qs h ↦ MidI3 μ ℓ₀ w i P P' pre B M.hκ s rounds z y qs (commits h) ∧
      qs.length = level.queries) (T := eLam P' level.queries + 0)
    (noMoves_sampleQueriesAux _ _ _).noMove M.eQ1 fun h₀ hp ↦ by
      rw [hmu.1, hlev.2]
      exact escRet_mid_queries_le M.hκ M.hA s rounds z y _ h₀ hp).bind' fun qs ↦
  (Spec.sampleE (Pre := fun h ↦ MidI3 μ ℓ₀ w i P P' pre B M.hκ s rounds z y qs (commits h) ∧
      qs.length = level.queries)
    (Post := fun lam h ↦ (LevelPre μ ℓ₀ w (i + 1) P' (pre + P.ℓ)
      (nextPred i P P' M.hκ B rounds) (glueLevel s lam (logN - s.alphas.length) z y qs
        (powers lam qs.length) (batchedOf i rounds (powers lam qs.length)
          (qs.map (Sound.wordOf (commits h) i)))) (commits h)) ∧
      ShapeOK i P (commits h) ∧ ∀ q ∈ qs, q < P.n) (T := 0) (eLam P' level.queries)
    fun h₀ hp ↦ by
      obtain ⟨hI3, hqlen⟩ := hp
      obtain ⟨⟨⟨-, hshape, -⟩, -⟩, hqs, -⟩ := id hI3
      rw [eLam, ENNReal.div_eq_inv_mul]
      refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun lam hlam ↦ ?_).trans
        ((card_mid_lambda_le M.hκ M.gap s rounds z y qs _ hI3).trans (by rw [hqlen]))))
      simp only [mem_filter, mem_univ, true_and, commits_append_sample, hmu.1, not_and] at hlam ⊢
      exact fun h ↦ hlam h hshape hqs).bind' fun lam ↦
  (Spec.queryP (Pre := fun h ↦ (LevelPre μ ℓ₀ w (i + 1) P' (pre + P.ℓ)
      (nextPred i P P' M.hκ B rounds) (glueLevel s lam (logN - s.alphas.length) z y qs
        (powers lam qs.length) (batchedOf i rounds (powers lam qs.length)
          (qs.map (Sound.wordOf (commits h) i)))) (commits h)) ∧
      ShapeOK i P (commits h) ∧ ∀ q ∈ qs, q < P.n)
    (Post := fun words h ↦ LevelPre μ ℓ₀ w (i + 1) P' (pre + P.ℓ)
      (nextPred i P P' M.hκ B rounds) (glueLevel s lam (logN - s.alphas.length) z y qs
        (powers lam qs.length) (batchedOf i rounds (powers lam qs.length) words))
        (commits h)) (T := 0) i qs fun h₀ rows hp hans ↦ by
      obtain ⟨hpre, ⟨W, hW, -⟩, hq⟩ := hp
      have hrows : rows = qs.map (Sound.wordOf (commits h₀) i) := by
        simp only [answer, hW, Option.map_some, Option.some.injEq] at hans
        rw [← hans, wordOf_eq hW]
        exact List.map_congr_left fun q hqm ↦ by rw [Nat.mod_eq_of_lt (hq q hqm)]
      rw [hrows]
      simpa [commits_append, commits] using hpre).bind' fun words ↦
  cont _
  else Spec.dead.mono (fun h hp ↦ hmu ⟨by
      obtain ⟨⟨⟨hlen, -, hκ, -⟩, -⟩, hr⟩ := hp
      omega, hp.2⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Spec

end

/-!
## The final level

`whirLevels` on `[level]` (`crates/verifier/src/whir.rs`): the level's fold rounds, then
`finalTailG`: the folded lane's `2^μ` coefficients, a `17`-bit grind, the positions (one group,
`eQuery`), their rows and the check that each row folds to the lane's value at its point, the tail
sumcheck on the lane (upstream's `LeanVM.Protocol.Whir.Sound.tailSpec`), and the terminal check,
which fails.

The query group's doom is upstream's `LeanVM.Protocol.Whir.Sound.TailInv` with no tail challenge:
if the lane `P` agrees with the folded word on at least `A` columns it violates the running claim;
otherwise a position off their agreement set fails the check (upstream's
`LeanVM.Protocol.Whir.Sound.finalQueriesSpec`). `finalTailSpec`: the final level after its fold
rounds, the query group and each tail round within `εmax`; `FinGood`: the final polynomial does
not satisfy the level's predicate after its rounds.
-/

section

open LeanVM.Parameters LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
  LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Compile.VerifierProgram Finset Polynomial

/-! ### The program -/

/-- The final level after its fold rounds, returning the final polynomial's coefficients. -/
def finalTailG (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : LeanVM.Parameters.Whir.Level)
    (s : WhirState) (alphas : List E) : VerifierProgram (List E) :=
  readScalars (2 ^ (logN - s.alphas.length)) >>= fun folded ↦
  grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits >>= fun _ ↦
  (sampleQueries (logN - s.alphas.length + level.logInvRate) level.queries >>= fun qs ↦
    queryOpenings index qs >>= fun words ↦
    VerifierProgram.require ((List.zip qs words).all fun (qq, row) ↦
      foldRow (LeanVM.Protocol.Verifier.lanesOf index alphas.length row) alphas =
        novelEval folded (subspaceAt (logN - s.alphas.length) (K.ofBits qq)))) >>= fun _ ↦
  sumcheck s.claim 3 (List.replicate (logN - s.alphas.length) none) >>= fun r ↦
  VerifierProgram.require (s.glued.foldl
      (fun weight glued ↦ weight + glued.scalar * glued.weightAt ((s.alphas ++ r.1).drop glued.foldStart))
      (eb ((s.alphas ++ r.1).drop laneFolds ++ (s.alphas ++ r.1).take laneFolds)) *
    multilinearEval folded r.1 = r.2) >>= fun _ ↦
  VerifierProgram.ret folded

/-! ### The final polynomial's descent -/

/-- **The final level accepts well**: the final polynomial does not satisfy the level's
predicate after its rounds, at the commitments `cs`. With the predicate "the descent is bad", the
descent of the final polynomial is good. -/
def FinGood (i : ℕ) (P : LevelCode) (B : List (ℕ × ℕ × Word) → TPred) (rounds : List E)
    (folded : List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  i < cs.length ∧ rounds.length = P.ℓ ∧ ¬ roundPred i P B rounds cs 0 fun _ ↦ polyOf folded

theorem finGood_append {i : ℕ} {P : LevelCode} {B : List (ℕ × ℕ × Word) → TPred}
    (hB : PredStable i B) (rounds : List E) (folded : List E) :
    ∀ (l cs : List (ℕ × ℕ × Word)), FinGood i P B rounds folded cs →
      FinGood i P B rounds folded (cs ++ l)
  | [], cs, h => by simpa using h
  | x :: l, cs, h => by
    rw [show cs ++ x :: l = (cs ++ [x]) ++ l by simp]
    refine finGood_append hB rounds folded l _ ⟨by simp; have := h.1; omega, h.2.1, ?_⟩
    rw [roundPred_append hB rounds cs x h.1]
    exact h.2.2

section Spec

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (pre : ℕ)
  (B : List (ℕ × ℕ × Word) → TPred)

open Classical in
/-- The final level's queries escape within `eQuery`: a query group that passes the check at the
committed word lands in the final polynomial's agreement set, unless the tail invariant holds or the
final polynomial's descent is good. -/
theorem finalQueries_escRet_le {εmax : ENNReal} (level : LeanVM.Parameters.Whir.Level) (hw : IsMultiaffine μ w)
    (hℓ₀ : ℓ₀ ≤ μ) (hlev : level.fold = P.ℓ ∧ level.logInvRate = P.R)
    (F : FinalOK P level.queries εmax) (s : WhirState) (rounds : List E)
    (hmu : μ - s.alphas.length = P.κ ∧ rounds.length = P.ℓ ∧ GluedOK μ s ∧ s.alphas.length ≤ μ)
    (folded : List E) (h₀ : List Ev)
    (hp : folded.length = 2 ^ (μ - s.alphas.length) ∧
      (RoundInv μ ℓ₀ w i P pre B s rounds (commits h₀) ∧
        ShapeOK i P (commits h₀) ∧ (commits h₀).length = i + 1) ∧ rounds.length = P.ℓ) :
    escRet (fun qs h ↦ checkThen (fun cs ↦
        TailInv (runW w ℓ₀ s) folded [] (μ - s.alphas.length) s.claim ∨
          FinGood i P B rounds folded cs) i
        (fun qs words ↦ ((qs.zip words).all fun (qq, row) ↦
          decide (foldRow (LeanVM.Protocol.Verifier.lanesOf i rounds.length row) rounds =
            novelEval folded (subspaceAt (μ - s.alphas.length) (K.ofBits qq)))) = true) qs (commits h))
      h₀ [] (sampleQueries (μ - s.alphas.length + level.logInvRate) level.queries) ≤
      eQuery P level.queries := by
  obtain ⟨hfl, ⟨⟨-, -, -, -, h5⟩, ⟨W, hW, hWl⟩, hlen⟩, hr⟩ := hp
  obtain ⟨hκ, -, hglued, hle⟩ := hmu
  have hres : folded.length = 2 ^ (([] : List E).length + (μ - s.alphas.length)) := by
    simp only [hfl, List.length_nil, zero_add]
  have hma : IsMultiaffine (([] : List E).length + (μ - s.alphas.length)) (runW w ℓ₀ s) := by
    simpa using isMultiaffine_runW hw hℓ₀ s hle hglued
  set C : Fin P.n → E := fun v ↦ foldsA rounds (laneO i (commits h₀) P.n) 0 v
  have hviol : TViol P.κ P.dom (fun _ : Fin 0 → Bool ↦ C) (runW w ℓ₀ s) s.claim
      P.A P.deg (roundPred i P B rounds (commits h₀) 0) := by
    rw [tviol_rowsOf_congr (B := roundPred i P B rounds (commits h₀))
      (show P.ℓ - rounds.length = 0 by omega)] at h5
    have hrow : rowsOf 0 (foldsA rounds (laneO i (commits h₀) P.n)) =
        fun _ : Fin 0 → Bool ↦ C := by
      funext u v
      simp [rowsOf, C, bitsToNat]
    rwa [hrow] at h5
  obtain ⟨S, hScard, hSq⟩ := final_agree P F.hA C (runW w ℓ₀ s) s.claim folded
    (by rw [hfl, hκ]) hviol
  have hdepth : 1 ≤ P.κ + P.R := by have := P.hR; omega
  have hW' : (commits h₀)[i]? = some (P.κ + P.R, wdOf i P.ℓ, W) := hW
  rw [hκ, hlev.2]
  refine (escRet_firstQueries_le (fun cs ↦ TailInv (runW w ℓ₀ s) folded [] P.κ s.claim ∨
      FinGood i P B rounds folded cs)
    i (P.κ + P.R) level.queries hdepth (by have := P.h64; omega) h₀ hW' _
    (fun j ↦ ∃ h : j < P.n, (⟨j, h⟩ : Fin P.n) ∈ S) fun qs hqs _ hch hT q hq ↦ ?_).trans ?_
  · obtain ⟨hT1, hT2⟩ := not_or.mp hT
    have hbad : roundPred i P B rounds (commits h₀) 0 fun _ ↦ polyOf folded := by
      by_contra hn
      exact hT2 ⟨by omega, hr, hn⟩
    refine ⟨hqs q hq, hSq ?_ hbad ⟨q, hqs q hq⟩ ?_⟩
    · by_contra hne
      refine hT1 ⟨by rw [← hκ]; exact hres, by rw [← hκ]; exact hma, ?_⟩
      rw [claimSum_msg0]
      intro heq
      apply hne
      rw [← heq]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [List.nil_append, tailMsg, foldsN, List.foldl_nil, resO]
    · have hrow := (List.all_eq_true.mp hch) (q, W q) (mem_zip_map_self W hq)
      have hwd : (W q).length = wdOf i rounds.length := by rw [hr]; exact hWl q
      have hlanes : (lanesOf i (W q)).length = 2 ^ rounds.length := length_lanesOf _ hwd
      simp only [decide_eq_true_eq, lanesOf_upstream hwd] at hrow
      rw [foldRow_eq rounds _ hlanes, novelEval_eq P.κ_lt folded (by
        rw [hfl, hκ, pow_succ]; omega)] at hrow
      show (polyOf folded).eval (ofK (K.ofBits q)) = C ⟨q, hqs q hq⟩
      rw [← hrow]
      simp only [C, foldsA, laneO, wordOf_eq hW']
      rfl
  · rw [eQuery, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    have : (univ.filter fun j : Fin (2 ^ (P.κ + P.R)) ↦
        ∃ h : (j : ℕ) < P.n, (⟨j, h⟩ : Fin P.n) ∈ S).card ≤ P.A - 1 := by
      refine le_trans (card_le_card fun j hj ↦ ?_) (by omega : S.card ≤ P.A - 1)
      obtain ⟨-, h, hjS⟩ := mem_filter.mp hj
      exact hjS
    exact_mod_cast this

open Classical in
/-- **The final level after its fold rounds**: the query group escapes within `εmax` after its
grind, each tail round within `εmax`, and the terminal check fails unless the final polynomial's
descent is good (`FinGood`). -/
noncomputable def finalTailSpec {εmax : ENNReal} (level : LeanVM.Parameters.Whir.Level) (hw : IsMultiaffine μ w)
    (hℓ₀ : ℓ₀ ≤ μ) (hlev : level.fold = P.ℓ ∧ level.logInvRate = P.R)
    (F : FinalOK P level.queries εmax) (hB : PredStable i B) (s : WhirState)
    (rounds : List E) :
    Compile.Spec (finalTailG μ ℓ₀ w i level s rounds)
      (fun h ↦ (RoundInv μ ℓ₀ w i P pre B s rounds (commits h) ∧
        (ShapeOK i P (commits h) ∧ (commits h).length = i + 1)) ∧ rounds.length = P.ℓ)
      (fun folded h ↦ FinGood i P B rounds folded (commits h) ∧
        folded.length = 2 ^ P.κ) εmax 0 0 :=
  if hmu : μ - s.alphas.length = P.κ ∧ rounds.length = P.ℓ ∧ GluedOK μ s ∧
      s.alphas.length ≤ μ then
  let I : CInv := fun cs ↦ (RoundInv μ ℓ₀ w i P pre B s rounds cs ∧
    (ShapeOK i P cs ∧ cs.length = i + 1)) ∧ rounds.length = P.ℓ
  let res := fun folded : List E ↦ folded
  let X := fun (folded : List E) (h : List Ev) ↦ FinGood i P B rounds folded (commits h)
  have hX : ∀ folded h l, X folded h → X folded (h ++ l) := fun folded h l hx ↦ by
    simp only [X, commits_append]
    exact finGood_append hB rounds folded _ _ hx
  (readNInv I (T := 0) zero_le (2 ^ (μ - s.alphas.length))).bind' fun folded ↦
  if hfl : folded.length = 2 ^ (μ - s.alphas.length) then
  (grindInv (fun cs ↦ folded.length = 2 ^ (μ - s.alphas.length) ∧ I cs)
    (b := LeanVM.Parameters.Whir.queryGrindingBits) (by decide) (T := eQuery P level.queries + 0)
    (by simpa using F.eQ)).bind' fun _ ↦
  (finalQueriesSpec (Pre := fun h ↦ folded.length = 2 ^ (μ - s.alphas.length) ∧
      I (commits h))
    (fun cs ↦ TailInv (runW w ℓ₀ s) (res folded) [] (μ - s.alphas.length) s.claim ∨
      FinGood i P B rounds folded cs)
    i (μ - s.alphas.length + level.logInvRate) level.queries _ F.eQ1
      (finalQueries_escRet_le μ ℓ₀ w i P pre B level hw hℓ₀ hlev F s rounds hmu folded)).bind' fun _ ↦
  (orInvSpec (tailSpec (runW w ℓ₀ s) (res folded) F.eT (μ - s.alphas.length) [] s.claim)
    (X folded) (hX folded)).bind' fun x ↦
  (Spec.require (Post := fun _ h ↦ X folded h) fun _ hp hc ↦ by
    rcases hp with hp | hp
    · rw [terminal_weight w ℓ₀ s (fun g hg ↦ (hmu.2.2.1 g hg).1)] at hc
      exact absurd (by simpa using hc) (tailDone_ne _ _ hp)
    · exact hp).bind' fun _ ↦
  (Spec.ret (Post := fun f h ↦ FinGood i P B rounds f (commits h) ∧
      f.length = 2 ^ P.κ) folded).mono (fun _ hp ↦ ⟨hp, by rw [hfl, hmu.1]⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hfl hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ by
      obtain ⟨⟨⟨hlen, -, hκ, hglued, -⟩, -⟩, hr⟩ := hp
      exact hmu ⟨by omega, hr, hglued, by omega⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Spec

end

/-!
## The starting relation

The opening's input (`verify_whir(log_n, log_inv_rate, target, root, evaluate_basis)`,
`crates/verifier/src/whir.rs`) is the
level-0 commitment `W₀`, a weight function `w` (the batched `evaluate_basis`, a function of a point
of the stack's cube, bit `0` first) and a target `t`. Its relation, in the terms of
`LeanVM.Protocol.EndToEnd.Candidates`: **every candidate `q` of `W₀` at the Johnson threshold
violates the claim**, `¬ StackClaim.Holds μ (w, t) q`, i.e. `Σ_j w(j) q_j ≠ t`.

The verifier's sumcheck runs in the order (lanes, message bits): the first `ℓ₀ = 6` variables are
the lanes, which are the stack's six high bits, and its weight at a point `p` is
`w(p[6:] ++ p[:6])` (`runW` of the initial state, the terminal check's rotated point).

* `rowsOf_laneO_zero`: the level-0 lane oracle is the candidates' lane word (upstream's
  `LeanVM.Protocol.Whir.Sound.laneWord`) with lanes indexed by their bits.
* upstream's `LeanVM.Protocol.Whir.Sound.claimSum_encStack`: the running claim of the encoding of
  a stack `q` is `Σ_j w(j) q_j`: the rotation exactly undoes the stack/lane relayout
  `f(u, x) = q(x, u)`.
* `exists_candidate_of_tuple`: a member of level 0's list, at its degree `2^κ − 1` and a
  threshold above it, is over `K`, and its lanes are the encodings of the blocks of a candidate;
  `candidates_ncard_le`: conversely each candidate's encoding is a list member, so there are at
  most as many candidates as members.
* `levelPre_zero`: **the starting doom** `LevelPre` of level `0` from the candidates' violation.
-/

section

open LeanVM.Parameters LeanPcs.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Compile (Word)
open Finset Polynomial LeanVM.Protocol.EndToEnd

/-! ### The level-0 oracle -/

theorem getD_map_ofK (l : List K) (j : ℕ) : (l.map ofK).getD j 0 = ofK (l.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp

/-- **The level-0 lane oracle** is the candidates' lane word. -/
theorem rowsOf_laneO_zero (μ R : ℕ) (cs : List (ℕ × ℕ × Word)) :
    rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R))) =
      fun u ↦ laneWord μ R (Sound.wordOf cs 0) (bitsEquiv laneBits u) := by
  funext u v
  simp only [rowsOf, laneO, lanesOf, ↓reduceIte]
  rw [getD_map_ofK]
  simp [laneWord, laneOf, bitsEquiv_val]

/-! ### Tuples and candidates -/

/-- The level-0 lanes as polynomials over `E` at a column: the committed word's value. -/
theorem eval_of_mem_agreeT {μ R : ℕ} (h : μ - laneBits + R ≤ 64) (cs : List (ℕ × ℕ × Word))
    {U : (Fin laneBits → Bool) → E[X]} {v : Fin (2 ^ (μ - laneBits + R))}
    (hv : v ∈ agreeT (domain (μ - laneBits) R h) U
      (rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R))))) (u : Fin laneBits → Bool) :
    (U u).eval (ofK (K.ofBits v)) = laneOf (Sound.wordOf cs 0) (bitsEquiv laneBits u) v := by
  rw [mem_agreeT] at hv
  have := hv u
  rw [rowsOf_laneO_zero] at this
  exact this

/-- **The candidate of a close tuple.** A tuple of degree at most `2^κ − 1` agreeing with the
level-0 word on at least `A` columns, `A` above the degree, is over `K` and its lanes' messages are
the blocks of a candidate. -/
theorem exists_candidate_of_tuple {μ R A : ℕ} (hμ : laneBits ≤ μ) (h : μ - laneBits + R ≤ 64)
    (hA : 2 ^ (μ - laneBits) - 1 < A) (cs : List (ℕ × ℕ × Word))
    (U : (Fin laneBits → Bool) → E[X]) (hU : DegLE (2 ^ (μ - laneBits) - 1) U)
    (hag : A ≤ (agreeT (domain (μ - laneBits) R h) U
      (rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R))))).card) :
    ∃ q ∈ Candidates μ R A (Sound.wordOf cs 0), ∀ u, lowMsg (μ - laneBits) (U u) =
      blockOf q (bitsEquiv laneBits u) := by
  classical
  set κ := μ - laneBits with hκdef
  have hκ : κ ≤ 64 := by omega
  have hφ : ∀ a : K, algebraMap K E a = ofK a := fun _ ↦ rfl
  set S := agreeT (domain κ R h) U (rowsOf laneBits (laneO 0 cs (2 ^ (κ + R))))
  -- Each lane is over `K`.
  have hK : ∀ u, ∃ P₀ : K[X], U u = P₀.map (algebraMap K E) := fun u ↦ by
    refine exists_map_of_isInK (hU u) (S.image fun v : Fin (2 ^ (κ + R)) ↦ K.ofBits v) ?_ fun x hx ↦ ?_
    · rw [Finset.card_image_of_injOn fun a _ b _ hab ↦
        (domain κ R h).injective (congrArg ofK hab)]
      omega
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      rw [eval_of_mem_agreeT h cs hv u, laneOf, isInK_iff]
      exact ⟨_, rfl⟩
  choose P₀ hP₀ using hK
  have hdeg₀ : ∀ u, (P₀ u).natDegree ≤ 2 ^ κ - 1 := fun u ↦ by
    have := hU u
    rwa [hP₀, natDegree_map_eq_of_injective (algebraMap K E).injective] at this
  -- The low parts are `K`-messages.
  have hlow : ∀ u, msgPoly κ (lowMsg κ (U u)) = (P₀ u %ₘ vanishing κ).map (algebraMap K E) := by
    intro u
    rw [msgPoly_lowMsg hκ, hP₀, Polynomial.map_modByMonic _ (vanishing_monic κ)]
    rfl
  have hinK : ∀ u x, IsInK (lowMsg κ (U u) x) := fun u ↦
    isInK_of_agree h (lowMsg κ (U u)) Finset.univ
      (by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos (by omega))
      fun v _ ↦ by
        rw [enc_eq_evalOnPoints h, ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk, hlow,
          isInK_iff]
        refine ⟨(P₀ u %ₘ vanishing κ).eval (K.ofBits v), ?_⟩
        simp only [domain, Function.Embedding.coeFn_mk]
        exact eval_map_ofK _ _
  let a : Fin (2 ^ laneBits) → (Fin κ → Bool) → K :=
    fun u x ↦ (lowMsg κ (U ((bitsEquiv laneBits).symm u)) x).limb 0
  have hga : ∀ u, lowMsg κ (U u) = fun x ↦ ofK (a (bitsEquiv laneBits u) x) := fun u ↦
    funext fun x ↦ by
      obtain ⟨c, hc⟩ := (isInK_iff _).mp (hinK u x)
      simp [a, hc]
  have hblock : ∀ u, blockOf (stackOf hμ a) (bitsEquiv laneBits u) = lowMsg κ (U u) := fun u ↦ by
    rw [blockOf_stackOf, hga]
  refine ⟨stackOf hμ a, ⟨S, hag, fun v hv u ↦ ?_⟩, fun u ↦ (hblock u).symm⟩
  set u' := (bitsEquiv laneBits).symm u with hu'
  have hv' := eval_of_mem_agreeT h cs hv u'
  rw [Equiv.apply_symm_apply] at hv'
  have hb : blockOf (stackOf hμ a) u = lowMsg κ (U u') := by
    rw [← hblock u', Equiv.apply_symm_apply]
  have hmod : P₀ u' %ₘ vanishing κ = P₀ u' := (modByMonic_eq_self_iff (vanishing_monic κ)).mpr (by
    rw [degree_eq_natDegree (vanishing_monic κ).ne_zero, natDegree_vanishing]
    have := hdeg₀ u'
    have h1 := Nat.one_le_two_pow (n := κ)
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast (show (P₀ u').natDegree < 2 ^ κ by omega)))
  rw [hb, ← hv', enc_eq_evalOnPoints h]
  simp only [ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk, domain,
    Function.Embedding.coeFn_mk]
  rw [hlow, hP₀ u', hmod]

/-- The tuple of a candidate lies in the level-0 list at degree `2^κ − 1`. -/
theorem stackTuple_mem {μ R A : ℕ} (h : μ - laneBits + R ≤ 64)
    (cs : List (ℕ × ℕ × Word)) {q : Column μ} {S : Finset (Fin (2 ^ (μ - laneBits + R)))}
    (hS : A ≤ S.card) (hagree : Agrees μ R (Sound.wordOf cs 0) q S) :
    stackTuple q ∈ tlist (domain (μ - laneBits) R h)
      (rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R)))) A (2 ^ (μ - laneBits) - 1) := by
  have hκ : μ - laneBits ≤ 64 := by omega
  rw [mem_tlist]
  refine ⟨fun u ↦ ?_, hS.trans (card_le_card fun v hv ↦ ?_)⟩
  · have h1 := Nat.one_le_two_pow (n := μ - laneBits)
    have := natDegree_msgPoly_lt hκ (blockOf q (bitsEquiv laneBits u))
    by_cases h0 : msgPoly (μ - laneBits) (blockOf q (bitsEquiv laneBits u)) = 0
    · show (msgPoly _ _).natDegree ≤ _
      rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := (natDegree_lt_iff_degree_lt h0).mpr (by exact_mod_cast this)
      show (msgPoly _ _).natDegree ≤ _
      omega
  · rw [mem_agreeT]
    intro u
    rw [rowsOf_laneO_zero]
    show _ = laneOf (Sound.wordOf cs 0) (bitsEquiv laneBits u) v
    rw [hagree v hv, stackTuple, enc_eq_evalOnPoints h]
    rfl

/-- **The candidates are finite**, at most as many as the level-0 list at degree
`2^κ − 1 + 6`. -/
theorem candidates_ncard_le {μ R A : ℕ} (hμ : laneBits ≤ μ) (h : μ - laneBits + R ≤ 64)
    (cs : List (ℕ × ℕ × Word)) :
    (Candidates μ R A (Sound.wordOf cs 0)).Finite ∧ (Candidates μ R A (Sound.wordOf cs 0)).ncard ≤
      (tlist (domain (μ - laneBits) R h) (rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R))))
        A (2 ^ (μ - laneBits) - 1)).card := by
  classical
  have hκ : μ - laneBits ≤ 64 := by omega
  set L := tlist (domain (μ - laneBits) R h) (rowsOf laneBits (laneO 0 cs (2 ^ (μ - laneBits + R))))
    A (2 ^ (μ - laneBits) - 1)
  let f : Column μ → (Fin laneBits → Bool) → E[X] := stackTuple
  have hf : ∀ q ∈ Candidates μ R A (Sound.wordOf cs 0), f q ∈ L ∧
      ∀ u, lowMsg (μ - laneBits) (f q u) = blockOf q (bitsEquiv laneBits u) := by
    intro q hq
    obtain ⟨S, hS, hag⟩ := hq
    exact ⟨stackTuple_mem h cs hS hag, lowMsg_stackTuple hκ q⟩
  have hinj : Set.InjOn f (Candidates μ R A (Sound.wordOf cs 0)) := by
    intro q hq q' hq' hqq
    refine eq_of_blockOf_eq hμ fun u ↦ ?_
    have := congrArg (fun U ↦ lowMsg (μ - laneBits) (U ((bitsEquiv laneBits).symm u))) hqq
    simp only [(hf q hq).2, (hf q' hq').2, Equiv.apply_symm_apply] at this
    exact this
  have hsub : f '' Candidates μ R A (Sound.wordOf cs 0) ⊆ ↑L := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hf q hq).1
  have hfin : (Candidates μ R A (Sound.wordOf cs 0)).Finite :=
    Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj
  refine ⟨hfin, ?_⟩
  rw [← hinj.ncard_image, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)

/-! ### The starting doom -/

/-- **The starting doom**: from the bad candidates' violation, `LevelPre` of level `0` for the
initial state with level 0's predicate. -/
theorem levelPre_zero {μ R : ℕ} (P₀ : LevelCode) (hκ : P₀.κ = μ - laneBits) (hR : P₀.R = R)
    (hℓ : P₀.ℓ = laneBits) (hμ : laneBits ≤ μ) (hthr : P₀.deg < P₀.A) (w : List E → E)
    (t : E) (Bad : Column μ → Prop) (cs : List (ℕ × ℕ × Word)) (hS : ShapeOK 0 P₀ cs)
    (hlen : cs.length = 1)
    (hcand : ∀ q ∈ Candidates μ R P₀.A (Sound.wordOf cs 0), Bad q →
      ¬ StackClaim.Holds μ (w, t) q) :
    LevelPre μ laneBits w 0 P₀ 0 (lvl0Pred μ Bad) ⟨t, [], []⟩ cs := by
  refine ⟨⟨rfl, Nat.zero_le _, by omega, fun _ hc ↦ by simp at hc, ?_⟩, hS, hlen⟩
  obtain ⟨κ, R', ℓ, A, h64, hR1⟩ := P₀
  dsimp only at hκ hR hℓ hthr hcand ⊢
  subst hκ hR hℓ
  simp only [List.length_nil, Nat.sub_zero, foldsA_nil]
  intro U hU hag hB heq
  obtain ⟨q, hq, hUq⟩ := exists_candidate_of_tuple hμ h64 hthr cs U hU hag
  apply hcand q hq (hB rfl q hUq)
  have hrun : runW w laneBits ⟨t, [], []⟩ = fun r ↦ w (rotL laneBits r) := by
    funext r
    rw [runW_eq]
    simp
  have hU' : (fun u ↦ lowMsg (μ - laneBits) (U u)) = fun u ↦ blockOf q (bitsEquiv laneBits u) :=
    funext hUq
  rw [tclaim, hrun, hU'] at heq
  rw [StackClaim.Holds, ← claimSum_encStack hμ w q]
  exact heq

end

/-!
## The ladder, the trace and the opening

For the ladder of levels `config = derive_config(μ, R)` (`LeanVM.Parameters.Whir.ladder`) and a
code per level (`codes i`: message variables `κ_i` after its folds, rate, folds, threshold):

* `LadderOK codes εmax i levels`: the levels match the codes, and each level's groups escape
  within `εmax` after their grinds (`MidOK`, upstream's `LeanVM.Protocol.Whir.Sound.FinalOK`).
* `traceGood`: a trace (upstream's `LeanVM.Protocol.Whir.Sound.WhirTrace`, each level's fold
  rounds' challenges, then the final polynomial's coefficients) is good when the final
  polynomial's descent is (`FinGood`).
* `ShapeOK₀`, `OpeningPre`: the opening's starting relation: the level-0 commitment is the history's
  only one, of `2^(μ−6+R)` leaves of `2^6` words, and every bad candidate of its word at the
  threshold `A₀` violates the claim.
-/

section

open LeanVM.Parameters LeanPcs.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Compile (Word)
open Finset LeanVM.Protocol.EndToEnd

/-! ### The ladder -/

/-- **The ladder's hypotheses** from level `i`. -/
def LadderOK (codes : ℕ → LevelCode) (εmax : ENNReal) : ℕ → List LeanVM.Parameters.Whir.Level → Prop
  | _, [] => True
  | i, [level] => level.fold = (codes i).ℓ ∧ level.logInvRate = (codes i).R ∧
      FinalOK (codes i) level.queries εmax
  | i, level :: next :: rest => level.fold = (codes i).ℓ ∧ level.logInvRate = (codes i).R ∧
      MidOK (codes i) (codes (i + 1)) level.queries εmax ∧ LadderOK codes εmax (i + 1) (next :: rest)

theorem LadderOK.head {codes : ℕ → LevelCode} {εmax : ENNReal} {i : ℕ} {level : LeanVM.Parameters.Whir.Level} {rest :
                                                                                                                List
                                                                                                                    LeanVM.Parameters.Whir.Level} (h : LadderOK codes εmax i (level :: rest)) :
    level.fold = (codes i).ℓ ∧ level.logInvRate = (codes i).R := by
  cases rest with
  | nil => exact ⟨h.1, h.2.1⟩
  | cons next rest => exact ⟨h.1, h.2.1⟩

variable {μ ℓ₀ : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}

/-! ### The ghost levels -/

/-- **A trace is good** from level `i` with predicate `B`: through each level's rounds, the final
polynomial's descent is good (`FinGood`); the final polynomial has its level's length. -/
def traceGood (codes : ℕ → LevelCode) :
    ℕ → (List (ℕ × ℕ × Word) → TPred) → WhirTrace → List (ℕ × ℕ × Word) → Prop
  | i, B, .final rounds folded, cs => FinGood i (codes i) B rounds folded cs ∧
      folded.length = 2 ^ (codes i).κ
  | i, B, .mid rounds rest, cs => ∃ h : (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ,
      rounds.length = (codes i).ℓ ∧
        traceGood codes (i + 1) (nextPred i (codes i) (codes (i + 1)) h B rounds) rest cs

/-! ### The opening in the lanes' form -/

/-- The level-0 commitment is the history's only one: `2^(μ−6+R)` leaves of `2^6` words. -/
def ShapeOK₀ (μ R : ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  cs.length = 1 ∧ ∃ W, cs[0]? = some (μ - laneBits + R, 2 ^ laneBits, W) ∧
    LeanVM.Protocol.Compile.WellShaped (2 ^ laneBits) W

/-- **The opening's starting relation**, relativised to the bad stacks `Bad`: the level-0
commitment has the shape of `2^(μ−6+R)` leaves of `2^6` words, and every bad candidate at the
threshold `A₀` violates the claim. -/
def OpeningPre (μ R A₀ : ℕ) (claim : StackClaim) (Bad : Column μ → Prop)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  ShapeOK₀ μ R cs ∧ ∀ q ∈ Candidates μ R A₀ (Sound.wordOf cs 0), Bad q → ¬ StackClaim.Holds μ claim q

/-- `ShapeOK₀` is level 0's shape. -/
theorem shapeOK_of_shapeOK₀ {μ R : ℕ} {P₀ : LevelCode} (hκ₀ : P₀.κ = μ - laneBits)
    (hR₀ : P₀.R = R) (hℓ : P₀.ℓ = laneBits) {cs : List (ℕ × ℕ × Word)} (h : ShapeOK₀ μ R cs) :
    ShapeOK 0 P₀ cs := by
  obtain ⟨-, W, hW, hWs⟩ := h
  refine ⟨W, by rw [hW, hκ₀, hR₀, wdOf, hℓ]; rfl, fun v ↦ ?_⟩
  rw [hWs v, wdOf, hℓ]
  rfl

end

end

end LeanPcs.Protocol.Whir.Sound
