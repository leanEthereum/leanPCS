-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P, `PhaseGood5`). The programs with tracked queries are
-- `formal/EndToEnd/ZK`'s (`PcsFresh`'s `FProg`, `PcsPhaseF`'s `keccakF`, `oodF`, `squeezeF`); Merkle trees over a
-- permutation are leanerVM's (`mumbai`, 6175f1a0, MIT OR Apache-2.0: `Statement/Prover/Run.lean`'s `parentsM`,
-- `levelsM`); the commutation lemmas follow `ZK/ProverBridgeParam.lean`'s and `ZK/PcsIdeal.lean`'s, the run of the
-- programmed permutation with no programmed edge `MerkleHide/Keccak.lean`'s (`run_liftComp_worldImpl`).
import ZK5End.StepRevealMass
import Zk5FS
import MerkleHide

/-!
# `PhaseGood5`, the bridge: the simulator's phase as a program with tracked queries

The simulator's challenge phase (`phaseProg5` answered by uniform draws) runs in the simulator's model
(`progOracle`: the lazily sampled permutation with programmed edges behind its own), but no edge is programmed
before the openings. So it is the same run over the model's permutation on the edges (`edgeOracle`,
`prog_run_eq_edge`), and there it is a program with tracked queries (`FProg`, **`phaseSimF`**), whose real run
(`interpR`) it is (**`phase_run_eq`**).

* **The Merkle tree as a program** (`treeF`): each level's parents but the last computed as they are (a black-box
  step, `parentsM`), **the last one a tracked query** (`pairX`): the tree's right spine is tracked, so that the
  root is a tracked query's answer, a fresh permutation output.
* **A simulated commitment as a program** (`simPreF`): the level-0 chain answers drawn as coins (all leaves but the
  last, then the last: `sampleYs_succ`), the tree (`treeF`), the out-of-domain point (`oodF`, tracked).
* **The phase** (`phaseSimF`): the index's commitment (a step), `W`'s simulated commitment, its answer drawn, the
  chain's seed (a step), `α` (tracked), the stop at `denom5 α = 0`, `T`'s simulated commitment, its answer, `s`
  (tracked), `X, C, Y, V` drawn.
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd
open PcsQuotient.EndToEnd.FProg (interpWith interpWith_bind)
open scoped ENNReal

noncomputable section

/-! ### `simulateQ` through the transcript's functions -/

section SimQ

variable {σ : Type} (impl : QueryImpl RandomPermutationOracles (StateT σ ProbComp))

theorem simQ_absorbWith : ∀ (b : ℕ) (st : KeccakState) (d : List UInt8),
    simulateQ impl (absorbWith queryPermutation b st d) =
      absorbWith (fun x ↦ simulateQ impl (queryPermutation x)) b st d
  | 0, st, d => rfl
  | b + 1, st, d => by
    simp only [absorbWith, absorbBlockWith, simulateQ_bind]
    exact congrArg _ (funext fun st' ↦ simQ_absorbWith b st' _)

theorem simQ_keccak256With (data : List UInt8) :
    simulateQ impl (keccak256With queryPermutation data) =
      keccak256With (fun x ↦ simulateQ impl (queryPermutation x)) data := by
  simp only [KeccakHash.keccak256With, simulateQ_bind, simulateQ_pure, simQ_absorbWith]

theorem simQ_arrayMapM {α β : Type} (f : α → OracleComp RandomPermutationOracles β) (a : Array α) :
    simulateQ impl (a.mapM f) = a.mapM fun x ↦ simulateQ impl (f x) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, simulateQ_map, simulateQ_list_mapM]

theorem simQ_parentsM (level : Array Digest) (n : ℕ) :
    simulateQ impl (parentsM queryPermutation level n) =
      parentsM (fun x ↦ simulateQ impl (queryPermutation x)) level n := by
  simp only [parentsM, simQ_arrayMapM, simQ_keccak256With]

theorem simQ_levelsM : ∀ (k : ℕ) (level : Array Digest),
    simulateQ impl (levelsM queryPermutation k level) =
      levelsM (fun x ↦ simulateQ impl (queryPermutation x)) k level
  | 0, level => by simp only [levelsM, simulateQ_pure]
  | k + 1, level => by
    simp only [levelsM, simulateQ_bind, simulateQ_pure, simQ_parentsM, simQ_levelsM k]

theorem simQ_oodPointWith (n : ℕ) (root : Digest) :
    simulateQ impl (oodPointWith queryPermutation n root) =
      oodPointWith (fun x ↦ simulateQ impl (queryPermutation x)) n root := by
  simp only [oodPointWith, simulateQ_list_mapM, simulateQ_bind, simulateQ_pure, simQ_keccak256With]

theorem simQ_commitmentWith (μ : ℕ) (table : Array K) :
    simulateQ impl (commitmentWith queryPermutation μ table) =
      commitmentWith (fun x ↦ simulateQ impl (queryPermutation x)) μ table := by
  simp only [commitmentWith, commitWith, buildTreeM, leafDigestsM, simulateQ_bind, simulateQ_pure,
    simQ_arrayMapM, simQ_keccak256With, simQ_levelsM, simQ_oodPointWith]

theorem simQ_startWith (label : List UInt8) :
    simulateQ impl (Chain.startWith queryPermutation label) =
      Chain.startWith (fun x ↦ simulateQ impl (queryPermutation x)) label := by
  simp only [Chain.startWith, simulateQ_bind, simulateQ_pure, simQ_keccak256With]

theorem simQ_squeezeWith (c : Chain) :
    simulateQ impl (c.squeezeWith queryPermutation) = c.squeezeWith fun x ↦ simulateQ impl (queryPermutation x) := by
  simp only [Chain.squeezeWith, simulateQ_bind, simulateQ_pure, simQ_keccak256With]

end SimQ

/-! ### No programmed edge: the simulator's model is the model -/

theorem progOracle_run_nil (t : RandomPermutationOracles.Domain) (E : Edges) :
    (progOracle t).run (E, []) = (fun p ↦ (p.1, (p.2, ([] : PermutationEdges KeccakState)))) <$>
      (lazyRandomPermutationOracles t).run E := by
  rcases t with n | q
  · rw [PcsQuotient.EndToEnd.lazy_coin n E, Functor.map_map]
    rfl
  · show (fun p ↦ (p.1, (p.2, ([] : PermutationEdges KeccakState)))) <$> (MerkleHide.permWith [] q).run E = _
    exact congrArg (fun f ↦ (fun p ↦ (p.1, (p.2, ([] : PermutationEdges KeccakState)))) <$> (f q).run E)
      MerkleHide.KeccakLeaf.permWith_nil

/-- **A computation of the model run by the simulator's oracle with no programmed edge** is its run by the lazily
sampled permutation. -/
theorem simulateQ_progOracle_nil {α : Type} (oa : OracleComp RandomPermutationOracles α) (E : Edges) :
    (simulateQ progOracle oa).run (E, []) = (fun p ↦ (p.1, (p.2, ([] : PermutationEdges KeccakState)))) <$>
      (simulateQ lazyRandomPermutationOracles oa).run E := by
  induction oa using OracleComp.inductionOn generalizing E with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, progOracle_run_nil, bind_map_left,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    exact bind_congr fun p ↦ ih p.1 p.2

/-- The model's oracle on a state with an extra component runs the lazily sampled permutation on the edges. -/
theorem simulateQ_edgeOracle_run {A α : Type} (oa : OracleComp RandomPermutationOracles α) (E : Edges) (a : A) :
    (simulateQ edgeOracle oa).run (E, a) = (fun p ↦ (p.1, (p.2, a))) <$>
      (simulateQ lazyRandomPermutationOracles oa).run E := by
  induction oa using OracleComp.inductionOn generalizing E with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      show (edgeOracle (A := A) t).run (E, a) = (fun p ↦ (p.1, (p.2, a))) <$>
        (lazyRandomPermutationOracles t).run E from rfl,
      bind_map_left, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    exact bind_congr fun p ↦ ih p.1 p.2

theorem prog_run_eq_edge {α : Type} (oa : OracleComp RandomPermutationOracles α) (E : Edges) :
    (simulateQ progOracle oa).run (E, []) =
      (simulateQ (edgeOracle (A := PermutationEdges KeccakState)) oa).run (E, []) := by
  rw [simulateQ_progOracle_nil, simulateQ_edgeOracle_run]

/-! ### The Merkle tree with its right spine tracked -/

/-- The bytes of parent `j`'s input: nodes `2j` and `2j + 1` (`parentsM`). -/
def pairBytes (level : Array Digest) (j : ℕ) : List UInt8 :=
  digestBytes (level.getD (2 * j) default) ++ digestBytes (level.getD (2 * j + 1) default)

/-- **Parent `j`'s permutation input**: its 64 bytes, padded, in the zero state (one block). -/
def pairX (level : Array Digest) (j : ℕ) : KeccakState := blockIn zeroSt (padBlock (pairBytes level j))

theorem pairBytes_length (level : Array Digest) (j : ℕ) : (pairBytes level j).length = 64 := by
  simp [pairBytes, digestBytes_len]

theorem parentsM_eq {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) (level : Array Digest)
    (n : ℕ) : parentsM F level n = (Array.range n).mapM fun j ↦ keccak256With F (pairBytes level j) := rfl

/-- **The parents, the last one apart.** -/
theorem parentsM_succ {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)
    (level : Array Digest) (n : ℕ) :
    parentsM F level (n + 1) = parentsM F level n >>= fun up ↦
      keccak256With F (pairBytes level n) >>= fun d ↦ pure (up.push d) := by
  rw [parentsM_eq, parentsM_eq, ← Nat.succ_eq_add_one, Array.range_succ, Array.mapM_append]
  simp only [Array.push_eq_append]
  refine congrArg _ (funext fun up ↦ ?_)
  rw [show (#[n] : Array ℕ) = (#[] : Array ℕ).push n from rfl, Array.push_eq_append, Array.mapM_append]
  simp [Array.mapM_eq_mapM_toList]

variable {A : Type}

/-- A parent's Keccak-256 over the model's permutation is one forward call. -/
theorem keccak_pair_edge (level : Array Digest) (j : ℕ) :
    keccak256With (edgePerm (A := A)) (pairBytes level j) = edgePerm (pairX level j) >>= fun y ↦ pure (digestOf y) := by
  rw [← interpR_keccakF, ← Zk5FS.FProg.bind_ret' (keccakF (pairBytes level j)),
    keccakF_bind_one _ (by rw [pairBytes_length]; rfl)]
  rfl

/-- **The levels of a tree** from a level of `2^k` nodes, each level's last parent a tracked query. -/
def treeF : ℕ → Array Digest → FProg A (List (Array Digest))
  | 0, level => .ret [level]
  | k + 1, level =>
    .step (parentsM edgePerm level (2 ^ k - 1)) fun up ↦
    .q (pairX level (2 ^ k - 1)) fun y ↦
    (treeF k (up.push (digestOf y))).bind fun rest ↦ .ret (level :: rest)

theorem interpR_treeF : ∀ (k : ℕ) (level : Array Digest),
    interpR (treeF (A := A) k level) = levelsM edgePerm k level
  | 0, level => rfl
  | k + 1, level => by
    have h2 : parentsM (edgePerm (A := A)) level (2 ^ k) = parentsM edgePerm level (2 ^ k - 1 + 1) := by
      rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    rw [levelsM, h2, parentsM_succ]
    simp only [treeF, interpWith, interpWith_bind, LawfulMonad.bind_assoc, pure_bind, keccak_pair_edge, interpR_treeF k]

/-! ### A simulated commitment as a program -/

/-- A leaf's four chain answers, uniform states from the model's coins. -/
def leafStates : OracleComp RandomPermutationOracles (List KeccakState) := (List.range 4).mapM fun _ ↦ coinState

/-- `n` leaves' chain answers. -/
def leafList (n : ℕ) : OracleComp RandomPermutationOracles (List (List KeccakState)) :=
  (List.range n).mapM fun _ ↦ leafStates

/-- **`sampleYs`, the last leaf apart.** -/
theorem sampleYs_succ (n : ℕ) : sampleYs (n + 1) = do
    let pre ← leafList n
    let u ← leafStates
    return ((pre ++ [u]).map List.toArray).toArray := by
  unfold sampleYs leafList
  rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.mapM_append]
  simp only [List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind, leafStates, List.map_append]

/-- The level-0 digests of chain answers (`simCommit`'s). -/
def digestsOf (ys : Array (Array KeccakState)) : Array Digest :=
  ys.map fun y ↦ MerkleHide.KeccakLeaf.keccakChain.out (y.getD 3 default)

/-- The root of a tree's levels (`simCommit`'s). -/
def rootOf (μ : ℕ) (levels : List (Array Digest)) : Digest := (levels.toArray.getD (height μ) #[]).getD 0 default

/-- **`simCommitPre` as a program**: all leaves' chain answers but the last, the last's, the tree with its right
spine tracked, the out-of-domain point tracked. -/
def simPreF (μ : ℕ) : FProg A SimPre :=
  .step (simulateQ edgeOracle (leafList (2 ^ height μ - 1))) fun pre ↦
  .step (simulateQ edgeOracle leafStates) fun u ↦
  (treeF (height μ) (digestsOf ((pre ++ [u]).map List.toArray).toArray)).bind fun levels ↦
  (oodF μ (rootOf μ levels)).bind fun z ↦
  .ret ⟨((pre ++ [u]).map List.toArray).toArray, levels, rootOf μ levels, z⟩

/-- **The simulator's challenge phase as a program with tracked queries** (`phaseProg5` with uniform answers, over
the model's permutation). -/
def phaseSimF (c : HalfCircuit) (stmt : Statement) : FProg A PhaseOut5 :=
  .step (commitmentWith edgePerm c.cellVars c.wiringTable5) fun ix ↦
  (simPreF (c.cellVars + 2)).bind fun pW ↦
  .r fun oW ↦
  .step (Chain.startWith edgePerm (label5 ix.2 stmt)) fun ch ↦
  (squeezeF (ch.absorbCommitment (CommitmentScalars.of ⟨pW.root, oW⟩))).bind fun pα ↦
  if denom5 c stmt pα.1 = 0 then .ret ⟨ix.1, ix.2, pW, oW, pα.1, none⟩ else
  (simPreF (c.cellVars + 4)).bind fun pT ↦
  .r fun oT ↦
  (squeezeF (pα.2.absorbCommitment (CommitmentScalars.of ⟨pT.root, oT⟩))).bind fun ps ↦
  .r fun x ↦ .r fun cc ↦ .r fun y ↦ .r fun v ↦
  .ret ⟨ix.1, ix.2, pW, oW, pα.1, some (pT, oT, ps.1, ![x, cc, y, v])⟩

/-! ### The phase as an oracle computation -/

/-- `simCommitPre` as an oracle computation. -/
def simPreOC (μ : ℕ) : OracleComp RandomPermutationOracles SimPre := do
  let ys ← sampleYs (2 ^ height μ)
  let levels ← levelsM queryPermutation (height μ) (digestsOf ys)
  let z ← oodPointWith queryPermutation μ (rootOf μ levels)
  return ⟨ys, levels, rootOf μ levels, z⟩

/-- The simulator's phase as an oracle computation. -/
def phaseOC (c : HalfCircuit) (stmt : Statement) : OracleComp RandomPermutationOracles PhaseOut5 := do
  let ix ← commitmentWith queryPermutation c.cellVars c.wiringTable5
  let pW ← simPreOC (c.cellVars + 2)
  let oW ← coinE
  let ch ← Chain.startWith queryPermutation (label5 ix.2 stmt)
  let pα ← (ch.absorbCommitment (CommitmentScalars.of ⟨pW.root, oW⟩)).squeezeWith queryPermutation
  if denom5 c stmt pα.1 = 0 then return ⟨ix.1, ix.2, pW, oW, pα.1, none⟩ else
  let pT ← simPreOC (c.cellVars + 4)
  let oT ← coinE
  let ps ← (pα.2.absorbCommitment (CommitmentScalars.of ⟨pT.root, oT⟩)).squeezeWith queryPermutation
  let x ← coinE
  let cc ← coinE
  let y ← coinE
  let v ← coinE
  return ⟨ix.1, ix.2, pW, oW, pα.1, some (pT, oT, ps.1, ![x, cc, y, v])⟩

theorem simQ_simPreOC_prog (μ : ℕ) : simulateQ progOracle (simPreOC μ) = simCommitPre μ := by
  simp only [simPreOC, simCommitPre, simulateQ_bind, simulateQ_pure, simQ_levelsM, simQ_oodPointWith]
  rfl

theorem interp_phaseProg5_eq (c : HalfCircuit) (stmt : Statement) :
    RProg.interp uniAns5 (phaseProg5 c stmt) = simulateQ progOracle (phaseOC c stmt) := by
  simp only [phaseProg5, RProg.interp, phaseOC, simulateQ_bind, simulateQ_pure, simulateQ_ite, interp_ite,
    simQ_commitmentWith, simQ_simPreOC_prog, simQ_startWith, simQ_squeezeWith, uniAns5, simCoinE, liftSim]
  rfl

theorem rDraw_eq_coinE : (rDraw : StateT (Edges × A) ProbComp E) = simulateQ edgeOracle coinE := by
  funext s
  exact (PcsQuotient.EndToEnd.indep_coinE _ PcsQuotient.EndToEnd.edge_coin s).symm

theorem interpWith_ite {α : Type} (P : KeccakState → StateT (Edges × A) ProbComp KeccakState) (p : Prop)
    [Decidable p] (x y : FProg A α) :
    interpWith P (if p then x else y) = if p then interpWith P x else interpWith P y := by
  split_ifs <;> rfl

theorem interpR_simPreF (μ : ℕ) : interpR (simPreF (A := A) μ) = simulateQ edgeOracle (simPreOC μ) := by
  have h2 : sampleYs (2 ^ height μ) = sampleYs (2 ^ height μ - 1 + 1) := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]
  rw [simPreOC, h2, sampleYs_succ]
  simp only [simPreF, interpWith, interpWith_bind, interpR_treeF, interpR_oodF, simulateQ_bind, simulateQ_pure,
    LawfulMonad.bind_assoc, pure_bind, simQ_levelsM, simQ_oodPointWith]
  rfl

theorem interpR_phaseSimF (c : HalfCircuit) (stmt : Statement) :
    interpR (phaseSimF (A := A) c stmt) = simulateQ edgeOracle (phaseOC c stmt) := by
  simp only [phaseSimF, phaseOC, interpWith, interpWith_bind, interpWith_ite, interpR_simPreF, interpR_squeezeF,
    rDraw_eq_coinE, simulateQ_bind, simulateQ_pure, simulateQ_ite, simQ_commitmentWith, simQ_startWith,
    simQ_squeezeWith]
  rfl

/-- **The bridge**: the simulator's challenge phase is the real run of `phaseSimF` from no edge. -/
theorem phase_run_eq (c : HalfCircuit) (stmt : Statement) :
    (RProg.interp uniAns5 (phaseProg5 c stmt)).run' simS₀ =
      (interpR (phaseSimF (A := PermutationEdges KeccakState) c stmt)).run' ([], []) := by
  rw [interp_phaseProg5_eq, interpR_phaseSimF]
  show Prod.fst <$> (simulateQ progOracle (phaseOC c stmt)).run ([], []) =
    Prod.fst <$> (simulateQ edgeOracle (phaseOC c stmt)).run ([], [])
  rw [prog_run_eq_edge]

end

end V5z
