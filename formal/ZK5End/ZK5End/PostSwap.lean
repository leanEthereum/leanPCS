-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3): `PostSwap` (`ZK5End.AdaptCutLeaf`) from the prover's output
-- classes (`PostClasses`), by `LeafProgOpen.avg_open` on each class (`PostSwapAvg.avg_post_le`).
import ZK5End.AdaptCutLeaf
import ZK5End.PostSwapAvg
import ZK5End.ProverSwap

/-!
# `PostSwap` from the prover's output classes: `postSwap_of_classes`

`PostSwap L good rev post ε₂` compares `midRun` (mumbai's prover on the table `L.table D' m`, then every leaf's
chain programmed, then `post`) with `openRun` (the prover, then the opened leaves `rev levels (c, claim) o` only, then
`post`), averaged over the masks `m` of the fibre `fib L D' z o` and the chain answers with digests `d`.

* **The runs** (`midP_eq`, `openP_eq`): both are the prover's run from `s` (`proverRun`, an output `x = (o, E, V)`)
  followed by `post st o` under `LeafProgOpen.pImpl` with the programmed edges `allChains … ++ V`, resp.
  `openChains … (rev levels (c, claim) o) ++ V`, from `E` (`ProverSwap.run_progOracle_pImpl`); the chain answers as
  `Ys` (`ProverSwap.yOf`), the leaves'
  rows the table's stack word (`rowW`).
* **The chain answers' law** (`ProverSwap.tsum_ysW`): uniform on the answers with digests `d` (weight `wY N d`).
* **`PostClasses L good rev p δ`**: at every data, commitment rest with `Surj`, answer and good short claim, a set
  `B` of the prover's outputs of mass at most `δ` over the fibre, off which each class of masks (weights
  `μm m · Pr[prover(m) = x]`) has the opened rows constant (`rows`: the proof shows them) and each unopened leaf's
  first block unpredictable to `p` (`unpred`: at most `p` of the class's weight starts its chain at a given state).
* **`postSwap_of_classes`**: `PostClasses L good rev p δ` and `post` of at most `Q` calls of `π`, `π⁻¹` give
  **`PostSwap L good rev post (Q · hybBeta KeccakState (nLeaves L) 3 p 2^1344 + δ)`**
  (`hybBeta … = N (p + 3 · 2^-1600) + N (3 · 2^-1600 + 2^-1344)`, `N = nLeaves L`).
* **At the deployed layouts** (`postSwap_W`, `postSwap_T`, `p = pBlock = 2^-1088`): `ε₂ = Q · εPostW + δ`,
  `εPostW = 2^21 (2^-1088 + 6 · 2^-1600 + 2^-1344)`, `εPostT = 2^23 (…)`.

What is left is `PostClasses` itself: the honest prover's output determines a view of the table at its coins
(PlainZkTable's `ProverFacts`: `full`, `reveal`), under which a fibre's masks with (V5) at the unopened leaves split
evenly over the first blocks (`PlainZkTable.sum_class_start_le`), the bad coins (`BadStar`) their mass `δ`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

open MerkleHide MerkleHide.KeccakLeaf

variable (L : V5zCore.Layout) {σ : Type}

/-! ### The runs -/

/-- **Level 0 has `2 ^ height n` leaves.** -/
theorem nLeaves_eq (h : 6 ≤ L.n) : PlainZkTable.nLeaves L = 2 ^ height L.n := by
  unfold PlainZkTable.nLeaves height
  congr 1
  rw [PcsQuotient.laneFold, PcsQuotient.logInvRate]
  omega

/-- **The prover's run** on the table of the mask `m` (data `D'`), with the committed levels `lv`, from `s`. -/
def proverRun (D' : Fin L.dataDim → K) (lv : List (Array Digest)) (c : Commitment) (claim : Claim) (s : SimState)
    (m : Fin L.maskDim → K) : ProbComp (Option Compile.Proof × SimState) :=
  (proveClaimWith simPerm nonceFuel
    ⟨height L.n, stackWordFast L.n logInvRate (L.table D' m).toArray, lv.toArray⟩ (L.table D' m).toArray c
    claim).run s

/-- **The leaves' rows** of a table: its stack word's entries. -/
def rowW (t : Array K) : Fin (PlainZkTable.nLeaves L) → List K := fun i ↦ stackWordFast L.n logInvRate t i.val

theorem range_eq_map_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- `programLeaves`' edges are `allChains`. -/
theorem programLeaves_edges (t : Array K) (ys : Array (Array KeccakState)) :
    (List.range (PlainZkTable.nLeaves L)).flatMap
        (fun i ↦ keccakChain.edges (stackWordFast L.n logInvRate t i) (ysAt ys i)) =
      LeafProg.allChains keccakChain (rowW L t) (ProverSwap.yOf (PlainZkTable.nLeaves L) ys) := by
  rw [range_eq_map_finRange, List.flatMap_map]
  rfl

/-- `programOpened`'s edges on `revList` are `openChains`. -/
theorem programOpened_edges (t : Array K) (ys : Array (Array KeccakState))
    (R : Finset (Fin (PlainZkTable.nLeaves L))) :
    (revList L R).flatMap (fun i ↦ keccakChain.edges (stackWordFast L.n logInvRate t i) (ysAt ys i)) =
      LeafProg.openChains keccakChain (rowW L t) (ProverSwap.yOf (PlainZkTable.nLeaves L) ys) R := by
  unfold revList
  rw [List.flatMap_map]
  rfl

/-- **A run's last step**: `post` from `(E, V)` is `accP V`. -/
theorem prob_liftSim (X : OracleComp RandomPermutationOracles Bool) (E : Edges) (V : PermutationEdges KeccakState) :
    Pr{let b ← (liftSim X).run' (E, V)}[b = true] = LeafProg.accP V X E := by
  rw [StateT.run'_eq, liftSim, ProverSwap.run_progOracle_pImpl, Functor.map_map, prEvent_map]
  rfl

/-- **The prover, the programming, `post`.** -/
theorem prob_prog {α : Type} (A : StateT SimState ProbComp α) (h : α → SimState → SimState)
    (X : α → OracleComp RandomPermutationOracles Bool) (s : SimState) :
    Pr{let b ← (A >>= fun o ↦ (modify (h o) : StateT SimState ProbComp Unit) >>= fun _ ↦ liftSim (X o)).run' s}[
        b = true] =
      ∑' x, Pr{let y ← A.run s}[y = x] * Pr{let b ← (liftSim (X x.1)).run' (h x.1 x.2)}[b = true] := by
  rw [run'_bind_eq, prEvent_bind_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  congr 2

/-- **`midRun`'s probability**: the prover, then `post` with every chain programmed. -/
theorem midP_eq (hN : 2 ^ height L.n = PlainZkTable.nLeaves L)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (w : SimPre) (st : σ)
    (c : Commitment) (claim : Claim) (s : SimState) (t : Array K) :
    midP L post w st c claim s t =
      ∑' x, Pr{let y ← (proveClaimWith simPerm nonceFuel ⟨height L.n, stackWordFast L.n logInvRate t,
          w.levels.toArray⟩ t c claim).run s}[y = x] *
        LeafProg.accP
          (LeafProg.allChains keccakChain (rowW L t) (ProverSwap.yOf (PlainZkTable.nLeaves L) w.ys) ++ x.2.2)
          (post st x.1) x.2.1 := by
  unfold midP midRun programLeaves
  rw [prob_prog]
  refine tsum_congr fun x ↦ ?_
  rw [prob_liftSim, hN, programLeaves_edges]

/-- **`openRun`'s probability**: the prover, then `post` with the opened chains programmed. -/
theorem openP_eq (rev : RevF L) (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (s : SimState) (t : Array K) :
    openP L rev post w st c claim s t =
      ∑' x, Pr{let y ← (proveClaimWith simPerm nonceFuel ⟨height L.n, stackWordFast L.n logInvRate t,
          w.levels.toArray⟩ t c claim).run s}[y = x] *
        LeafProg.accP (LeafProg.openChains keccakChain (rowW L t) (ProverSwap.yOf (PlainZkTable.nLeaves L) w.ys)
          (rev w.levels.toArray (c, claim) x.1) ++ x.2.2) (post st x.1) x.2.1 := by
  unfold openP openRun programOpened
  rw [prob_prog]
  refine tsum_congr fun x ↦ ?_
  rw [prob_liftSim, programOpened_edges]

/-! ### The classes -/

open Classical in
/-- **The prover's output classes**: at every data `D'`, commitment rest `q` with `Surj`, answer `o`, good claim
of at most `L.n` coordinates and state `s`, a set `B` of the prover's outputs of mass at most `δ` over the fibre
`fib L D' z o`, off which each class (the masks weighted by `μm m · Pr[prover(m) = x]`) has the opened rows constant
and each unopened leaf's first input unpredictable to `p`. -/
def PostClasses (good : List E → Prop) (rev : RevF L) (p δ : ℝ≥0∞) : Prop :=
  ∀ (D' : Fin L.dataDim → K) (q : List (Array Digest) × Digest × List E) (o : E) (claim : Claim) (s : SimState),
    Surj L q.2.2 → good claim.point → claim.point.length ≤ L.n →
    ∃ B : Option Compile.Proof × SimState → Prop,
      (∑ m ∈ fib L D' q.2.2 o, μm L m * Pr{let x ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m}[B x] ≤
        δ * ∑ m ∈ fib L D' q.2.2 o, μm L m) ∧
      (∀ x, ¬ B x → ∀ i ∈ rev q.1.toArray (⟨q.2.1, o⟩, claim) x.1, ∀ m ∈ fib L D' q.2.2 o, ∀ m' ∈ fib L D' q.2.2 o,
        Pr{let y ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m}[y = x] ≠ 0 →
        Pr{let y ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m'}[y = x] ≠ 0 →
        rowW L (L.table D' m).toArray i = rowW L (L.table D' m').toArray i) ∧
      (∀ x, ¬ B x → ∀ i ∉ rev q.1.toArray (⟨q.2.1, o⟩, claim) x.1, ∀ y : KeccakState,
        ∑ m ∈ fib L D' q.2.2 o with keccakChain.start (rowW L (L.table D' m).toArray i) = y,
            μm L m * Pr{let z ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m}[z = x] ≤
          p * ∑ m ∈ fib L D' q.2.2 o, μm L m * Pr{let z ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m}[z = x])

/-! ### `PostSwap` -/

/-- **`PostSwap` from the prover's output classes** and `post`'s query bound. -/
theorem postSwap_of_classes (hN : 2 ^ height L.n = PlainZkTable.nLeaves L)
    (good : List E → Prop) (rev : RevF L) (p δ : ℝ≥0∞) (hcl : PostClasses L good rev p δ)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Q : ℕ)
    (hQ : ∀ st o, QueryCostAtMost (post st o) permutationCallCost Q) :
    PostSwap L good rev post (Q * hybBeta KeccakState (PlainZkTable.nLeaves L) 3 p (2 ^ 1344) + δ) := by
  classical
  intro D' d q o st claim s hs hg hl
  obtain ⟨B, hB, hrows, hunpred⟩ := hcl D' q o claim s hs hg hl
  set NL := PlainZkTable.nLeaves L
  set c : Commitment := ⟨q.2.1, o⟩
  have hQ' : ∀ o', QueryCostAtMost (post st o') LeafProg.pCost Q := fun o' ↦ by
    rw [ProverSwap.pCost_eq]; exact hQ st o'
  have main := LeafProg.avg_post_le keccakChain next_injective (2 ^ 1344) (by positivity) card_out_fibre
    (fun m ↦ rowW L (L.table D' m).toArray) (fib L D' q.2.2 o) (μm L)
    (proverRun L D' q.1 c claim s) (fun x ↦ rev q.1.toArray (c, claim) x) B p δ hB hrows hunpred (fun x ↦ post st x) Q hQ'
    (ProverSwap.dgOf NL d) (ProverSwap.wY NL d)
  have hset : ysSet keccakChain (ProverSwap.dgOf NL d) ∅ (fun _ _ ↦ default) =
      Finset.univ.filter (fun y : Ys NL 3 KeccakState ↦ keccakChain.digests y = ProverSwap.dgOf NL d) := by
    ext y
    simp [ysSet]
  -- the two sides as sums over the answers with digests `d`
  have hmid : avgFib L D' d q o (fun w t ↦ midP L post w st c claim s t) =
      ∑ y ∈ Finset.univ.filter (fun y : Ys NL 3 KeccakState ↦ keccakChain.digests y = ProverSwap.dgOf NL d),
        ProverSwap.wY NL d * ∑ m ∈ fib L D' q.2.2 o, μm L m * ∑' x,
          Pr{let z ← proverRun L D' q.1 c claim s m}[z = x] *
            LeafProg.accP (LeafProg.allChains keccakChain (rowW L (L.table D' m).toArray) y ++ x.2.2)
              (post st x.1) x.2.1 := by
    unfold avgFib
    simp_rw [midP_eq L hN]
    rw [hN, ← hset]
    exact ProverSwap.tsum_ysW NL d fun y ↦ ∑ m ∈ fib L D' q.2.2 o, μm L m * ∑' x,
      Pr{let z ← proverRun L D' q.1 c claim s m}[z = x] *
        LeafProg.accP (LeafProg.allChains keccakChain (rowW L (L.table D' m).toArray) y ++ x.2.2)
          (post st x.1) x.2.1
  have hopen : avgFib L D' d q o (fun w t ↦ openP L rev post w st c claim s t) =
      ∑ y ∈ Finset.univ.filter (fun y : Ys NL 3 KeccakState ↦ keccakChain.digests y = ProverSwap.dgOf NL d),
        ProverSwap.wY NL d * ∑ m ∈ fib L D' q.2.2 o, μm L m * ∑' x,
          Pr{let z ← proverRun L D' q.1 c claim s m}[z = x] *
            LeafProg.accP (LeafProg.openChains keccakChain (rowW L (L.table D' m).toArray) y
              (rev q.1.toArray (c, claim) x.1) ++ x.2.2) (post st x.1) x.2.1 := by
    unfold avgFib
    simp_rw [openP_eq L rev]
    rw [hN, ← hset]
    exact ProverSwap.tsum_ysW NL d fun y ↦ ∑ m ∈ fib L D' q.2.2 o, μm L m * ∑' x,
      Pr{let z ← proverRun L D' q.1 c claim s m}[z = x] *
        LeafProg.accP (LeafProg.openChains keccakChain (rowW L (L.table D' m).toArray) y
          (rev q.1.toArray (c, claim) x.1) ++ x.2.2) (post st x.1) x.2.1
  have hmass : massFib L D' d q o =
      (∑ y ∈ Finset.univ.filter (fun y : Ys NL 3 KeccakState ↦ keccakChain.digests y = ProverSwap.dgOf NL d),
        ProverSwap.wY NL d) * ∑ m ∈ fib L D' q.2.2 o, μm L m := by
    unfold massFib
    congr 1
    have := ProverSwap.tsum_ysW NL d fun _ ↦ 1
    simp only [mul_one] at this
    rw [hN, this, hset]
  rw [hmid, hopen, hmass]
  exact ⟨main.2, main.1⟩

/-! ### At the deployed layouts -/

/-- The bound a call at `W`'s layout: `2^21 (2^-1088 + 6 · 2^-1600 + 2^-1344)`. -/
def εPostW : ℝ≥0∞ :=
  2 ^ 21 * (PlainZkTable.pBlock + 3 * (2 ^ 1600 : ℝ≥0∞)⁻¹) + 2 ^ 21 * (3 * (2 ^ 1600 : ℝ≥0∞)⁻¹ + (2 ^ 1344 : ℝ≥0∞)⁻¹)

/-- The bound a call at `T`'s layout: `2^23 (2^-1088 + 6 · 2^-1600 + 2^-1344)`. -/
def εPostT : ℝ≥0∞ :=
  2 ^ 23 * (PlainZkTable.pBlock + 3 * (2 ^ 1600 : ℝ≥0∞)⁻¹) + 2 ^ 23 * (3 * (2 ^ 1600 : ℝ≥0∞)⁻¹ + (2 ^ 1344 : ℝ≥0∞)⁻¹)

theorem nLeaves_W : PlainZkTable.nLeaves wLayout = 2 ^ 21 := by
  unfold PlainZkTable.nLeaves; rw [V5zCore.wLayout_n]

theorem nLeaves_T : PlainZkTable.nLeaves tLayout = 2 ^ 23 := by
  unfold PlainZkTable.nLeaves; rw [V5zCore.tLayout_n]

theorem pow_height_W : 2 ^ height wLayout.n = PlainZkTable.nLeaves wLayout :=
  (nLeaves_eq wLayout (by rw [V5zCore.wLayout_n]; norm_num)).symm

theorem pow_height_T : 2 ^ height tLayout.n = PlainZkTable.nLeaves tLayout :=
  (nLeaves_eq tLayout (by rw [V5zCore.tLayout_n]; norm_num)).symm

/-- **`PostSwap` at `W`** (`goodW`): `ε₂ = Q · εPostW + δ`. -/
theorem postSwap_W (rev : RevF wLayout) (δ : ℝ≥0∞)
    (hcl : PostClasses wLayout goodW rev PlainZkTable.pBlock δ)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Q : ℕ)
    (hQ : ∀ st o, QueryCostAtMost (post st o) permutationCallCost Q) :
    PostSwap wLayout goodW rev post (Q * εPostW + δ) := by
  have h := postSwap_of_classes wLayout pow_height_W goodW rev PlainZkTable.pBlock δ hcl post Q hQ
  have e : hybBeta KeccakState (PlainZkTable.nLeaves wLayout) 3 PlainZkTable.pBlock (2 ^ 1344) = εPostW := by
    simp only [hybBeta, card_keccakState, nLeaves_W, εPostW, Nat.cast_pow, Nat.cast_ofNat]
  rwa [e] at h

/-- **`PostSwap` at `T`** (`goodT`): `ε₂ = Q · εPostT + δ`. -/
theorem postSwap_T (rev : RevF tLayout) (δ : ℝ≥0∞)
    (hcl : PostClasses tLayout goodT rev PlainZkTable.pBlock δ)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Q : ℕ)
    (hQ : ∀ st o, QueryCostAtMost (post st o) permutationCallCost Q) :
    PostSwap tLayout goodT rev post (Q * εPostT + δ) := by
  have h := postSwap_of_classes tLayout pow_height_T goodT rev PlainZkTable.pBlock δ hcl post Q hQ
  have e : hybBeta KeccakState (PlainZkTable.nLeaves tLayout) 3 PlainZkTable.pBlock (2 ^ 1344) = εPostT := by
    simp only [hybBeta, card_keccakState, nLeaves_T, εPostT, Nat.cast_pow, Nat.cast_ofNat]
  rwa [e] at h

end

end V5z.StepWT

/-- info: 'V5z.StepWT.postSwap_of_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.postSwap_of_classes

/-- info: 'V5z.StepWT.postSwap_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.postSwap_W

/-- info: 'V5z.StepWT.postSwap_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.postSwap_T
