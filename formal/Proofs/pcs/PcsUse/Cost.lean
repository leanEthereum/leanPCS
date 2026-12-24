-- New here: leanPCS's prover's calls level by level, at the deployed shapes.
module

public import PcsUse.Zk.Calls
public import PcsUse.Zk.Instance
public import PcsUse.Basic

/-!
# leanPCS's prover's calls, level by level

`PcsUse.Zk.Calls` bounds every level of an opening alike (`levelCost`: six fold rounds, a tree of `2^54` leaves,
`2^32` scalars on the last level, seven levels). Here the budget follows the ladder (`LeanPcs.ladder`) level by
level (`levelsCost`): a level's fold rounds, each with a grind unless its bits are `0` (`grindCost`), the next
level's tree at its height, its out-of-domain point, its query grind and queries, and on the last level its `2^μ`
scalars and `μ` sumcheck rounds. A grind of the prover is its whole search, `2 · fuel + 2` calls.

* `whirLevels_cost'`, `verifyWhir_cost'`: the verifier's program within `levelsCost`, `programCost` at a shape;
* `commitH_cost'`, `proveH_cost'`, `proveStopH_cost'`, `verifyFoldsH_cost'`, `zkCommitH_cost'`,
  `zkProveStopH_cost''`: the commitment (the first level's tree, `5` calls a leaf of `64` words), the opening, the
  stopped opening, the verifier's run and their forms in a layout, within `commitCost`, `openCost` and `foldsCost`;
* `PcsUse.commit_cost'`, `PcsUse.prove_cost'`: the commitment and the opening in the model, at SHAKE256-320 over `π`;
* the numbers at leanPCS's shapes of `2^24`, `2^26` and `2^28` words at rate `1/2` (`openCost_24`, …), by kernel
  evaluation of the ladders.
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked.Calls

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceBelow grindTries)
open OracleComp OracleSpec

/-! ## The levels' budget -/

/-- **A grind's cost**: none at `0` bits, which `grindProofOfWork` skips. -/
def grindCost (c : Costs) (bits : Nat) : Nat := if bits = 0 then 0 else c.grind

/-- **The moves of the levels** of `whirLevels` on `2^logN` words, `a` fold challenges drawn before them: each
level's fold rounds (two reads, a grind of its bits, a sample each); before the last level, the next level's tree,
its out-of-domain point of `μ` samples and its answer, the query grind, the query positions (one sample each at
most), `λ` and the opening; on the last, `2^μ` scalars, the query grind, the positions, the opening and `μ` sumcheck
rounds; `μ` the variables left after the level's folds. -/
def levelsCost (c : Costs) (logN : Nat) : Nat → List Level → Nat
  | _, [] => 0
  | a, [l] =>
    l.whir.fold * (2 * c.read + grindCost c l.foldGrindingBits + c.sample) +
      (2 ^ (logN - (a + l.whir.fold)) * c.read + grindCost c Whir.queryGrindingBits + l.whir.queries * c.sample +
        c.query l.whir.queries + (logN - (a + l.whir.fold)) * (2 * c.read + c.sample))
  | a, l :: next :: rest =>
    l.whir.fold * (2 * c.read + grindCost c l.foldGrindingBits + c.sample) +
      (c.commit (levelHeight (logN - (a + l.whir.fold)) next.whir) + (logN - (a + l.whir.fold)) * c.sample +
        c.read + grindCost c Whir.queryGrindingBits + l.whir.queries * c.sample + c.sample +
        c.query l.whir.queries + levelsCost c logN (a + l.whir.fold) (next :: rest))

section Pieces

variable {c : Costs}

omit [ZkLayout] in
/-- A grind, or nothing at `0` bits. -/
theorem grindProofOfWork_cost' (bits : Nat) :
    PCost c (fun _ ↦ True) (VerifierProgram.grindProofOfWork bits) (grindCost c bits) := by
  unfold VerifierProgram.grindProofOfWork grindCost
  by_cases h : bits = 0
  · simp only [h, ↓reduceIte]
    trivial
  · simp only [h, ↓reduceIte]
    exact ⟨le_rfl, trivial⟩

/-- The fold rounds of a level: two reads, a grind of its bits and a sample a round; `k` challenges. -/
theorem foldRounds_cost' (bits : Nat) : ∀ (k : Nat) (claim : E),
    PCost c (fun r : List E × E ↦ r.1.length = k) (foldRounds bits k claim)
      (k * (2 * c.read + grindCost c bits + c.sample))
  | 0, _ => rfl
  | k + 1, claim => by
    rw [foldRounds]
    refine PCost.bind (Q := fun _ ↦ True) (a := 2 * c.read) (sumcheckRoundPoly_cost _)
      (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ ?_
    refine PCost.bind (grindProofOfWork_cost' bits) (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ ?_
    refine PCost.bind sampleChallenge_cost (by rw [Nat.succ_mul k]; omega) fun _ _ ↦ ?_
    refine PCost.bind (foldRounds_cost' bits k _) (by rw [Nat.succ_mul k]; omega) fun r hr ↦ ?_
    obtain ⟨point, final⟩ := r
    show (_ :: point).length = k + 1
    simp only [List.length_cons]
    exact congrArg (· + 1) hr

end Pieces

/-! ## The verifier's program -/

section Program

variable {c : Costs}

/-- **The verifier's program of the WHIR levels** within `levelsCost`, on levels whose trees fit the costs'
heights and widths. -/
theorem whirLevels_cost' (hmQ : ∀ a b, a ≤ b → c.query a ≤ c.query b) (logN laneFolds : Nat)
    (evaluateBasis : List E → E) :
    ∀ (levels : List Level) (index : Nat) (s : WhirState),
      (∀ l ∈ levels, 3 * 2 ^ l.whir.fold ≤ c.width ∧ logN + l.whir.logInvRate ≤ c.height) →
      PCost c (fun _ ↦ True) (LeanPcs.whirLevels logN laneFolds evaluateBasis index levels s)
        (levelsCost c logN s.alphas.length levels)
  | [], _, _, _ => trivial
  | ⟨level, g⟩ :: rest, index, s, hl => by
    rcases rest with _ | ⟨⟨next, g'⟩, rest'⟩
    · -- the final level
      unfold LeanPcs.whirLevels
      simp only [levelsCost]
      refine PCost.bind (foldRounds_cost' g level.fold _) (Nat.le_add_right _ _) fun r hr ↦ ?_
      obtain ⟨alphas, claim⟩ := r
      dsimp only at hr ⊢
      have hlen : (s.alphas ++ alphas).length = s.alphas.length + level.fold := by
        rw [List.length_append, hr]
      rw [hlen, Nat.add_sub_cancel_left]
      generalize logN - (s.alphas.length + level.fold) = mu
      refine PCost.bind (Q := fun _ ↦ True) (a := 2 ^ mu * c.read) (readScalars_cost _) (by omega)
        fun _ _ ↦ ?_
      refine PCost.bind (grindProofOfWork_cost' _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind (sampleQueries_cost _ _) (a := level.queries * c.sample) (by omega) fun queries hq ↦ ?_
      refine PCost.bind ((queryOpenings_cost _ _).mono (fun _ h ↦ h) (hmQ _ _ hq)) (a := c.query level.queries)
        (by omega) fun _ _ ↦ ?_
      refine PCost.bind (require_cost _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind (sumcheck_cost _ _) (a := mu * (2 * c.read + c.sample)) (by omega) fun ⟨_, _⟩ _ ↦ ?_
      refine PCost.bind (require_cost _) (by omega) fun _ _ ↦ ?_
      trivial
    · -- a level before the last
      have hnl := hl ⟨next, g'⟩ (by simp)
      dsimp only at hnl
      unfold LeanPcs.whirLevels
      simp only [levelsCost]
      refine PCost.bind (foldRounds_cost' g level.fold _) (Nat.le_add_right _ _) fun r hr ↦ ?_
      obtain ⟨alphas, claim⟩ := r
      dsimp only at hr ⊢
      have hlen : (s.alphas ++ alphas).length = s.alphas.length + level.fold := by
        rw [List.length_append, hr]
      rw [hlen, Nat.add_sub_cancel_left]
      have hh : levelHeight (logN - (s.alphas.length + level.fold)) next ≤ c.height := by
        unfold levelHeight; omega
      refine PCost.bind (Q := fun _ ↦ True)
        (a := c.commit (levelHeight (logN - (s.alphas.length + level.fold)) next)) ?_ (by omega) fun _ _ ↦ ?_
      · exact ⟨hh, le_rfl, hnl.1, le_rfl, trivial⟩
      generalize hmu : logN - (s.alphas.length + level.fold) = mu
      refine PCost.bind (sampleChallenges_cost _) (a := mu * c.sample) (by omega) fun _ _ ↦ ?_
      refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
      refine PCost.bind (grindProofOfWork_cost' _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind (sampleQueries_cost _ _) (a := level.queries * c.sample) (by omega) fun queries hq ↦ ?_
      refine PCost.bind sampleChallenge_cost (by omega) fun _ _ ↦ ?_
      refine PCost.bind ((queryOpenings_cost _ _).mono (fun _ h ↦ h) (hmQ _ _ hq)) (a := c.query level.queries)
        (by omega) fun _ _ ↦ ?_
      refine (whirLevels_cost' hmQ logN laneFolds evaluateBasis (⟨next, g'⟩ :: rest') _ _
        (fun l hm ↦ hl l (List.mem_cons_of_mem _ hm))).mono (fun _ h ↦ h) ?_
      show levelsCost c logN (s.alphas ++ alphas).length _ ≤ _
      rw [hlen]
      omega

/-- **The verifier's program of an opening** within `sample + levelsCost`. -/
theorem verifyWhir_cost' (hmQ : ∀ a b, a ≤ b → c.query a ≤ c.query b) (levels : List Level)
    (n : Nat) (point : List E) (value : E) (oodPoint : List E) (oodValue : E)
    (hl : ∀ l ∈ levels, 3 * 2 ^ l.whir.fold ≤ c.width ∧ n + l.whir.logInvRate ≤ c.height) :
    PCost c (fun _ ↦ True) (verifyWhir levels n point value oodPoint oodValue)
      (c.sample + levelsCost c n 0 levels) := by
  unfold verifyWhir
  refine PCost.bind (Q := fun _ ↦ True) sampleChallenge_cost (Nat.le_add_right _ _) fun _ _ ↦ ?_
  exact (whirLevels_cost' hmQ _ _ _ levels 0 _ hl).mono (fun _ h ↦ h) (by simp)

end Program

/-! ## The budgets at a shape -/

/-- **The verifier's program's budget at a shape**: its first sample and its levels, `0` outside the valid
shapes. -/
def programCost (c : Costs) (shape : Shape) : Nat :=
  match ladder shape.n shape.logInvRate with
  | some levels => c.sample + levelsCost c shape.n 0 levels
  | none => 0

/-- **The levels fit**: at most `6` folds a level and rate exponents at most `22`, so trees of heights at most `54`
and leaves of at most `192` words. -/
def Fits (levels : List Level) : Prop :=
  ∀ l ∈ levels, l.whir.fold ≤ 6 ∧ l.whir.logInvRate ≤ 22

omit [ZkLayout] in
theorem fits_of_crude {levels : List Level} (h : Crude levels) : Fits levels :=
  fun l hm ↦ ⟨(h.2 l hm).1, (h.2 l hm).2.2⟩

/-- **The ladder of a valid shape**: a first level and the others, which fit. -/
theorem ladder_fits {shape : Shape} (h : shape.Valid) :
    ∃ (first : Level) (rest : List Level), ladder shape.n shape.logInvRate = some (first :: rest) ∧
      Fits (first :: rest) := by
  obtain ⟨first, rest, hl, hcr⟩ := ladder_crude h
  exact ⟨first, rest, hl, fits_of_crude hcr⟩

omit [ZkLayout] in
/-- Levels that fit fit the costs of heights `54` and widths `192`. -/
theorem fits_costs {levels : List Level} (hf : Fits levels) {n : Nat} (hn : n ≤ 32) {c : Costs}
    (hh : 54 ≤ c.height) (hw : 192 ≤ c.width) :
    ∀ l ∈ levels, 3 * 2 ^ l.whir.fold ≤ c.width ∧ n + l.whir.logInvRate ≤ c.height := fun l hm ↦ by
  obtain ⟨h1, h2⟩ := hf l hm
  have : 2 ^ l.whir.fold ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) h1
  exact ⟨by omega, by omega⟩

/-- **The commitment's budget**: the first level's tree, `5` calls a leaf of `64` words and one a node, and the
out-of-domain point, `0` outside the valid shapes. -/
def commitCost (shape : Shape) : Nat :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => 2 ^ levelHeight shape.n first.whir * 5 + shape.n
  | _ => 0

/-- **The opening's budget** for `fuel` nonces a grind: the out-of-domain point, the claim's seed and the prover's
run of the verifier's program. -/
def openCost (fuel : Nat) (shape : Shape) : Nat :=
  shape.n + 8 + programCost (proverCosts fuel 192 54 192) shape

/-- **The verifier's run's budget**: the out-of-domain point, the claim's seed and the run. -/
def foldsCost (shape : Shape) : Nat :=
  shape.n + 8 + programCost (verifierCosts 54 192) shape

/-! ## The commitment and the opening -/

/-- The claim's seed: at most `8` calls. -/
theorem claimSeed_le {shape : Shape} (hv : shape.Valid) : blocks (90 + 24 * shape.n) + 1 ≤ 8 := by
  have hn := hv.2.1
  unfold LeanPcs.maxVariables at hn
  have : blocks (90 + 24 * shape.n) ≤ blocks (90 + 24 * 32) := blocks_mono (by omega)
  have h7 : blocks (90 + 24 * 32) = 7 := by decide
  omega

section Counts

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

/-- **The commitment** within `commitCost`. -/
theorem commitH_cost' (shape : Shape) (words : Vector K (2 ^ shape.n)) :
    Common.QueryCostAtMost (Prover.commitH H F shape words) w (commitCost shape) := by
  unfold Prover.commitH commitCost
  rcases hl : ladder shape.n shape.logInvRate with _ | _ | ⟨first, rest⟩
  · exact cost_pure _ _
  · exact cost_pure _ _
  · dsimp only
    refine cost_bind (a := 2 ^ levelHeight shape.n first.whir * 5) (b := shape.n) ((buildTreeH_cost hc _ 64 _
      (fun x ↦ (stackWordFast_length _ _ _ _).le)).mono (by
        have h5 : blocks (8 * 64) + 1 = 5 := by decide
        rw [h5])) (fun _ ↦ cost_bind (oodPointWith_cost hc _ _) (fun _ ↦ cost_pure _ 0) le_rfl) le_rfl

/-- **The opening** within `openCost`. -/
theorem proveH_cost' {shape : Shape} (hv : shape.Valid) (committed : Prover.Committed shape)
    (point : Vector E shape.n) (fuel : Nat) :
    Common.QueryCostAtMost (Prover.proveH H F committed point fuel) w (openCost fuel shape) := by
  obtain ⟨first, rest, hl, hf⟩ := ladder_fits hv
  simp only [Prover.proveH, hl, openCost, programCost]
  have hn := hv.2.1
  unfold LeanPcs.maxVariables at hn
  refine cost_bind (a := shape.n)
    (b := 8 + ((proverCosts fuel 192 54 192).sample +
      levelsCost (proverCosts fuel 192 54 192) shape.n 0 (first :: rest)))
    (oodPointWith_cost hc _ _) (fun _ ↦ ?_) (by omega)
  refine cost_bind (a := 8) ((claimSeedWith_cost hc _ _ _).mono (claimSeed_le hv)) (fun _ ↦ ?_) le_rfl
  refine (runFromH_cost hc fuel 192 54 192 (post := fun _ ↦ True) _ _ _ _ _
    (verifyWhir_cost' (fun _ _ _ ↦ le_rfl) (first :: rest) _ _ _ _ _ (fits_costs hf hn le_rfl le_rfl))
    (wordsLe_proveWhir _ _ _ _ _ fun l hm ↦ ?_)).mono (by omega)
  have := (hf l (List.mem_of_mem_tail hm)).1
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
  omega

/-- **The stopped opening** within `openCost`. -/
theorem proveStopH_cost' {shape : Shape} (hv : shape.Valid) (committed : Prover.Committed shape)
    (point : Vector E shape.n) (fuel : Nat) :
    Common.QueryCostAtMost (proveStopH H F committed point fuel) w (openCost fuel shape) := by
  obtain ⟨first, rest, hl, hf⟩ := ladder_fits hv
  simp only [proveStopH, hl, openCost, programCost]
  have hn := hv.2.1
  unfold LeanPcs.maxVariables at hn
  refine cost_bind (a := shape.n)
    (b := 8 + ((proverCosts fuel 192 54 192).sample +
      levelsCost (proverCosts fuel 192 54 192) shape.n 0 (first :: rest)))
    (oodPointWith_cost hc _ _) (fun _ ↦ ?_) (by omega)
  refine cost_bind (a := 8) ((claimSeedWith_cost hc _ _ _).mono (claimSeed_le hv)) (fun _ ↦ ?_) le_rfl
  refine (runFromH_cost hc fuel 192 54 192 (post := fun _ ↦ True) _ _ _ _ _
    (pCost_stopInK _ _ _ _
      (verifyWhir_cost' (fun _ _ _ ↦ le_rfl) (first :: rest) _ _ _ _ _ (fits_costs hf hn le_rfl le_rfl)))
    (wordsLe_stopScript _ _ _ (wordsLe_proveWhir _ _ _ _ _ fun l hm ↦ ?_))).mono (by omega)
  have := (hf l (List.mem_of_mem_tail hm)).1
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
  omega

/-- **The verifier's run of an opening** within `foldsCost`. -/
theorem verifyFoldsH_cost' {shape : Shape} (hv : shape.Valid) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    Common.QueryCostAtMost (verifyFoldsH H F shape commitment claim proof) w (foldsCost shape) := by
  obtain ⟨first, rest, hl, hf⟩ := ladder_fits hv
  simp only [verifyFoldsH, hl, foldsCost, programCost]
  have hn := hv.2.1
  unfold LeanPcs.maxVariables at hn
  refine cost_bind (a := shape.n)
    (b := 8 + ((verifierCosts 54 192).sample +
      levelsCost (verifierCosts 54 192) shape.n 0 (first :: rest)))
    (oodPointWith_cost hc _ _) (fun _ ↦ ?_) (by omega)
  refine cost_bind (a := 8) ((claimSeedWith_cost hc _ _ _).mono (claimSeed_le hv)) (fun _ ↦ ?_) le_rfl
  refine cost_bind (b := 0)
    (runH_cost hc 54 192 (post := fun _ ↦ True) _ _ _
      (verifyWhir_cost' (fun a b hab ↦ Nat.mul_le_mul_right _ hab) (first :: rest) _ _ _ _ _
        (fits_costs hf hn le_rfl le_rfl)) ?_) (fun r ↦ ?_) (by omega)
  · intro r hr
    obtain rfl := List.mem_singleton.1 hr
    have h1 := (hf first (by simp)).2
    refine ⟨?_, le_rfl, ?_⟩
    · show shape.n - first.whir.fold + first.whir.logInvRate ≤ 54
      omega
    · unfold Shape.lanes Whir.initialFold
      norm_num
  · split
    · exact cost_pure _ _
    · exact cost_pure _ _

/-- **The commitment in a layout** on `k` masks within `k (commitCost + n + 2)`. -/
theorem zkCommitH_cost' {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) :
    ∀ masks : List (Vector K (2 ^ (n + 2))),
      Common.QueryCostAtMost (maskedCommitH H F logInvRate data masks) w
        (masks.length * (commitCost ⟨n + 2, logInvRate⟩ + (n + 2)))
  | [] => cost_pure _ _
  | masks :: rest => by
    unfold maskedCommitH
    rw [List.length_cons, Nat.succ_mul]
    split
    · exact cost_pure _ _
    · refine cost_bind (a := commitCost ⟨n + 2, logInvRate⟩)
        (b := (n + 2) + rest.length * (commitCost ⟨n + 2, logInvRate⟩ + (n + 2)))
        (commitH_cost' hc _ _) (fun r ↦ ?_) (by omega)
      rcases r with _ | committed
      · exact cost_pure _ _
      · refine cost_bind (a := n + 2) (b := rest.length * (commitCost ⟨n + 2, logInvRate⟩ + (n + 2)))
          (oodPointWith_cost hc _ _) (fun _ ↦ ?_) (by omega)
        split
        · exact cost_pure _ _
        · exact (zkCommitH_cost' logInvRate data rest).mono (by omega)

/-- **The stopped opening in a layout** within the opening's and the verifier's run's budgets. -/
theorem zkProveStopH_cost'' {n logInvRate : Nat} (hv : ZkValid n logInvRate)
    (committed : Prover.Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) (fuel : Nat) :
    Common.QueryCostAtMost (zkProveStopH H F committed p fuel) w
      (openCost fuel ⟨n + 2, logInvRate⟩ + foldsCost ⟨n + 2, logInvRate⟩) := by
  unfold zkProveStopH
  split
  · exact cost_pure _ _
  · refine cost_bind (proveStopH_cost' hc hv.1 _ _ _) (fun r ↦ ?_) le_rfl
    rcases r with _ | proof
    · exact cost_pure _ _
    · refine cost_bind (verifyFoldsH_cost' hc hv.1 _ _ _) (fun r ↦ ?_) (b := 0) (by omega)
      rcases r with _ | folds
      · exact cost_pure _ _
      · exact cost_pure _ _

end Counts

/-! ## The numbers at leanPCS's shapes of `2^24`, `2^26` and `2^28` words at rate `1/2` -/

omit [ZkLayout] in
/-- `2^24` words: `21` fold grinds, `4` query grinds. -/
theorem openCost_24 : openCost grindTries ⟨24, 1⟩ ≤ 25 * 2 ^ 26 + 2 ^ 23 := by decide +kernel

omit [ZkLayout] in
/-- `2^26` words: `21` fold grinds, `4` query grinds. -/
theorem openCost_26 : openCost grindTries ⟨26, 1⟩ ≤ 25 * 2 ^ 26 + 2 ^ 23 := by decide +kernel

omit [ZkLayout] in
/-- `2^28` words: `26` fold grinds, `5` query grinds. -/
theorem openCost_28 : openCost grindTries ⟨28, 1⟩ ≤ 31 * 2 ^ 26 + 2 ^ 25 := by decide +kernel

omit [ZkLayout] in
/-- The verifier's run at `⟨26, 1⟩` makes at most `2^15` calls. -/
theorem foldsCost_26 : foldsCost ⟨26, 1⟩ ≤ 2 ^ 15 := by decide +kernel

omit [ZkLayout] in
/-- The verifier's run at `⟨28, 1⟩` makes at most `2^15` calls. -/
theorem foldsCost_28 : foldsCost ⟨28, 1⟩ ≤ 2 ^ 15 := by decide +kernel

omit [ZkLayout] in
/-- A commitment at `⟨24, 1⟩` makes at most `5 · 2^19 + 24` calls. -/
theorem commitCost_24 : commitCost ⟨24, 1⟩ ≤ 5 * 2 ^ 19 + 24 := by decide +kernel

omit [ZkLayout] in
/-- A commitment at `⟨26, 1⟩` makes at most `5 · 2^21 + 26` calls. -/
theorem commitCost_26 : commitCost ⟨26, 1⟩ ≤ 5 * 2 ^ 21 + 26 := by decide +kernel

omit [ZkLayout] in
/-- A commitment at `⟨28, 1⟩` makes at most `5 · 2^23 + 28` calls. -/
theorem commitCost_28 : commitCost ⟨28, 1⟩ ≤ 5 * 2 ^ 23 + 28 := by decide +kernel

end LeanPcs.Zk.Masked.Calls

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs.Zk.Masked LeanPcs.Zk.Masked.Calls

section Rpm

-- `PcsUse.Zk.Calls`' counts are stated under a layout; any serves.
attribute [local instance] leanPcsLayout

/-- **SHAKE256-320 and `π` of the model, read in VCVio**, cost the blocks of the message and one call. -/
theorem hashCost_toOracleComp :
    HashCost Common.permutationCallCost (fun x ↦ Rpm.toOracleComp (LeanPcs.shake256_320With Rpm.queryPermutation x))
      (fun x ↦ Rpm.toOracleComp (Rpm.queryPermutation x)) where
  hash data := by
    rw [LeanPcs.Natural.shake256_320With_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
      (fun x f ↦ Rpm.toOracleComp_bind x f)]
    simp only [Rpm.toOracleComp_queryPermutation]
    exact hashCost.1 data
  perm x := by
    rw [Rpm.toOracleComp_queryPermutation]
    exact queryPermutation_cost x

/-- **The honest commitment** makes at most `commitCost` calls of `π` (`5 · 2^23 + 28` at `2^28` words). -/
theorem commit_cost' (shape : LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) :
    (LeanPcs.Prover.commit Rpm.queryPermutation shape w).QueryCostAtMost Rpm.permutationCallCost
      (commitCost shape) := by
  rw [LeanPcs.Prover.commit_eq_commitH, Rpm.queryCostAtMost_permutationCallCost_iff,
    LeanPcs.Prover.commitH_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
      (fun x f ↦ Rpm.toOracleComp_bind x f)]
  exact commitH_cost' hashCost_toOracleComp shape w

/-- **The honest opening** at a valid shape makes at most `openCost` calls of `π` (about `2^31` at `2^28` words, its
grinds' searches nearly all of them). -/
theorem prove_cost' {shape : LeanPcs.Shape} (hv : shape.Valid) (c : LeanPcs.Prover.Committed shape)
    (z : Vector E shape.n) :
    (LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost
      (openCost LeanVM.Prover.grindTries shape) := by
  rw [LeanPcs.Prover.prove_eq_proveH, Rpm.queryCostAtMost_permutationCallCost_iff,
    LeanPcs.Prover.proveH_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
      (fun x f ↦ Rpm.toOracleComp_bind x f)]
  exact proveH_cost' hashCost_toOracleComp hv c z _

end Rpm

end PcsUse

/-- info: 'LeanPcs.Zk.Masked.Calls.whirLevels_cost'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.Zk.Masked.Calls.whirLevels_cost'

/-- info: 'LeanPcs.Zk.Masked.Calls.verifyWhir_cost'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.Zk.Masked.Calls.verifyWhir_cost'

/-- info: 'LeanPcs.Zk.Masked.Calls.commitH_cost'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.Zk.Masked.Calls.commitH_cost'

/-- info: 'LeanPcs.Zk.Masked.Calls.proveH_cost'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.Zk.Masked.Calls.proveH_cost'

/-- info: 'LeanPcs.Zk.Masked.Calls.proveStopH_cost'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.Zk.Masked.Calls.proveStopH_cost'

/-- info: 'LeanPcs.Zk.Masked.Calls.verifyFoldsH_cost'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.Zk.Masked.Calls.verifyFoldsH_cost'

/-- info: 'LeanPcs.Zk.Masked.Calls.zkCommitH_cost'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.Zk.Masked.Calls.zkCommitH_cost'

/-- info: 'PcsUse.commit_cost'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.commit_cost'

/-- info: 'LeanPcs.Zk.Masked.Calls.zkProveStopH_cost''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.Zk.Masked.Calls.zkProveStopH_cost''

/-- info: 'PcsUse.prove_cost'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.prove_cost'

/-- info: 'LeanPcs.Zk.Masked.Calls.openCost_28' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanPcs.Zk.Masked.Calls.openCost_28

end
