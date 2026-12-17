-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`): the reduction of `StepW` to the single-table statement for `W`'s layout.
import ZK5End.StepWT

/-!
# `StepW`: the reduction to one table

The environment of `W` (`envW`): `pre₀` the padding rows' coins; `W`'s mask the experiment's; `pre₁` `T`'s mask,
the index's commitment, the columns (`W`'s data); `mid` (`midW`) `α`, `T`'s commitment (WHIR's), `s`, the values,
the reduction (`W`'s claim); `post` (`postW`) the index's and `T`'s openings, then the distinguisher. Everything
but `W` is run by the reduction with the witness, over the model's oracles.

* `hyb5_eq_adaptW`: `hyb5 simW false` **is** the adaptive experiment of `W`'s layout for that environment, in the
  world `simW, false`;
* `realExperiment5_eq_hyb5`: the real experiment is `hyb5 false false` (no programmed edge: the simulator's oracle
  is the lazily sampled permutation);
* `stepW_of_adaptive`: `StepW` from the single-table statement `AdaptiveSim wLayout good (false, false)
  (true, false)` at the environment's calls (`CostW`: the reduction's own calls, `QrW`, counted as the
  distinguisher's) and the bad opening's probability (`FlagW`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### An environment of the model's computations -/

/-- **The adaptive experiment of an environment of the model's computations**, in the simulator's world: no call
of the other table's PCS, so the handle is never read. -/
def adaptBody₁ (L : V5zCore.Layout) (simW simT : Bool) {σ₀ σ₁ σ₂ : Type}
    (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin L.dataDim → K))))
    (mid : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Commitment × Claim)))
    (post : σ₂ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    StateT SimState ProbComp Bool := do
  let st₀ ← liftSim pre₀
  let r ← liftSim (sampleWords L.maskDim)
  let e ← liftSim (pre₁ st₀)
  match e with
  | .inl b => pure b
  | .inr (st₁, D) => do
    let p ← (hybPcs simW simT).commit L.n (L.table D r).toArray
    let e' ← liftSim (mid st₁ p.2)
    match e' with
    | .inl b => pure b
    | .inr (st₂, c, claim) => do
      let o ← simOpen p.1 c claim
      liftSim (post st₂ o)

theorem adaptBody_liftE (L : V5zCore.Layout) (simW simT : Bool) {σ₀ σ₁ σ₂ : Type}
    (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin L.dataDim → K))))
    (mid : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Commitment × Claim)))
    (post : σ₂ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    adaptBody L simW simT (liftE pre₀) (fun s ↦ liftE (pre₁ s)) (fun s c ↦ liftE (mid s c))
        (fun s o ↦ liftE (post s o)) =
      liftS (adaptBody₁ L simW simT pre₀ pre₁ mid post) := by
  unfold adaptBody adaptBody₁
  simp only [runE_liftE, liftS_bind]
  congr 1; funext st₀
  congr 1; funext r
  congr 1; funext e
  rcases e with b | ⟨st₁, D⟩
  · simp only [liftS_pure]
  · simp only [liftS_bind]
    congr 1; funext p
    congr 1; funext e'
    rcases e' with b | ⟨st₂, c, claim⟩
    · simp only [liftS_pure]
    · simp only [liftS_bind]

theorem adaptExp_liftE (L : V5zCore.Layout) (simW simT : Bool) {σ₀ σ₁ σ₂ : Type}
    (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin L.dataDim → K))))
    (mid : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Commitment × Claim)))
    (post : σ₂ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    adaptExp L simW simT (liftE pre₀) (fun s ↦ liftE (pre₁ s)) (fun s c ↦ liftE (mid s c))
        (fun s o ↦ liftE (post s o)) =
      (adaptBody₁ L simW simT pre₀ pre₁ mid post).run' simS₀ := by
  rw [adaptExp, adaptBody_liftE, liftS_run']

/-! ### The environment of `W` -/

/-- What `pre₁` hands on: the coins (`W`'s mask zero: the reduction does not know it), the index, the columns. -/
structure StW where
  coins : RunCoins
  indexTree : Tree
  index : Commitment
  cells : Array K
  uC : Array K
  vC : Array K

/-- **`pre₀`**: the padding rows' coins (`sampleCoins5`'s first three draws). -/
def preW₀ : OracleComp RandomPermutationOracles (Fin padRows → K × K × K) := do
  let x ← sampleWords padRows
  let y ← sampleWords padRows
  let c ← sampleWords padRows
  return fun k ↦ (x k, y k, c k)

/-- `W`'s data: the columns' coefficients, `ũ`'s then `ṽ`'s. -/
def dataW (uC vC : Array K) : Fin wLayout.dataDim → K := fun j ↦ (uC ++ vC).getD j.val 0

/-- **`pre₁`**: `T`'s mask, the index's commitment, the cells and columns; `W`'s data. -/
def preW₁ (w : Secret) (pad : Fin padRows → K × K × K) :
    OracleComp RandomPermutationOracles (Bool ⊕ (StW × (Fin wLayout.dataDim → K))) := do
  let mT ← sampleWords tLayout.maskDim
  let coins := RunCoins.ofCoins5 ⟨pad, 0, mT⟩
  let (indexTree, index) ← commitmentWith queryPermutation circuit5.cellVars circuit5.wiringTable5
  let cells := padCells circuit5 (cells5 w) coins
  let (uC, vC) := columnCoeffs circuit5 cells
  return .inr (⟨coins, indexTree, index, cells, uC, vC⟩, dataW uC vC)

/-- `T`'s PCS in the reduction: WHIR's. -/
abbrev tPcs : PcsOps (OracleComp RandomPermutationOracles) (Tree × Array K) := realPcs queryPermutation nonceFuel

/-- **`mid`**: from `W`'s commitment to `W`'s claim (`midW`); the distinguisher on `none` if the prover stops. -/
def midWE (stmt : Statement) (D : Distinguisher5) (st : StW) (wCom : Commitment) :
    OracleComp RandomPermutationOracles (Bool ⊕ ((StW × MidW (Tree × Array K)) × Commitment × Claim)) := do
  let e ← midW queryPermutation (tPcs.commit (circuit5.cellVars + 4)) circuit5 stmt st.coins st.index st.cells
    st.uC st.vC wCom
  match e with
  | none => do
    let b ← D none
    return .inl b
  | some ms => return .inr ((st, ms), ms.red.commitments.witness, ms.red.claims.witness)

/-- **`post`**: the index's and `T`'s openings (`postW`), then the distinguisher. -/
def postWE (D : Distinguisher5) (p : StW × MidW (Tree × Array K)) (oW : Option Compile.Proof) :
    OracleComp RandomPermutationOracles Bool := do
  let proof ← postW queryPermutation nonceFuel tPcs.openClaim p.1.indexTree circuit5.wiringTable5 p.1.index p.2 oW
  D proof

-- The padding rows' draws are `2^22 − usedRows` words: never let the unifier unfold them.
attribute [irreducible] preW₀ preW₁

/-! ### The pieces' lemmas -/

theorem sampleCoins5_eq : sampleCoins5 = (do
    let pad ← preW₀
    let mW ← sampleWords wLayout.maskDim
    let mT ← sampleWords tLayout.maskDim
    return (⟨pad, mW, mT⟩ : Coins5)) := by
  simp only [sampleCoins5, preW₀, bind_assoc, pure_bind]

theorem size_coefficients {M : Type} [PcsQuotient.Domain.Scalable M] (m : ℕ) (offset : K) (vals : Array M) :
    (PcsQuotient.Domain.coefficients m offset vals).size = vals.size := by
  unfold PcsQuotient.Domain.coefficients
  generalize List.range m = l
  induction l generalizing vals with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldl_cons, ih]
    simp [PcsQuotient.Domain.stage]

theorem circuit5_cellVars : circuit5.cellVars = 24 := rfl

theorem size_columnCoeffs (cells : Array K) :
    ((columnCoeffs circuit5 cells).1 ++ (columnCoeffs circuit5 cells).2).size = 2 ^ 24 := by
  simp only [columnCoeffs, Array.size_append, size_coefficients, Array.size_ofFn, circuit5_cellVars]
  norm_num

/-- `MaskHA.embed` is the `h, a` layout's table, as arrays. -/
theorem embed_eq_toArray (n : ℕ) (hn : 8 ≤ n) (data : Array K) (hsize : data.size = 2 ^ (n - 2))
    (r : Fin (3 * 2 ^ (n - 2)) → K) :
    MaskHA.embed data (haMaskWord n r) = ((haLayout n).table (fun j ↦ data.getD j.val 0) r).toArray := by
  have hs : (MaskHA.embed data (haMaskWord n r)).size = 2 ^ n := by
    simp only [MaskHA.embed, Array.size_ofFn, hsize]
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
    congr 1
    omega
  apply Array.ext
  · rw [hs]; simp [Table.toArray, haLayout]
  · intro i h1 h2
    have e := MaskHA.embed_eq_table n hn data hsize r ⟨i, hs ▸ h1⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at e
    rw [e]
    simp only [Table.toArray, Array.getElem_ofFn]
    rfl

/-- **`W`'s table is the layout's**: `witnessTable5` with the mask `mW` is `wLayout.table (dataW …) mW`. -/
theorem witnessTable5_eq (uC vC : Array K) (h : (uC ++ vC).size = 2 ^ 24) (pad : Fin padRows → K × K × K)
    (mW : Fin wLayout.maskDim → K) (mT : Fin tLayout.maskDim → K) :
    witnessTable5 uC vC (RunCoins.ofCoins5 ⟨pad, mW, mT⟩) = (wLayout.table (dataW uC vC) mW).toArray :=
  embed_eq_toArray 26 (by norm_num) (uC ++ vC) h mW

theorem padCells_coins (pad : Fin padRows → K × K × K) (a b : Fin wLayout.maskDim → K)
    (t : Fin tLayout.maskDim → K) (c : HalfCircuit) (cells : Array K) :
    padCells c cells (RunCoins.ofCoins5 ⟨pad, a, t⟩) = padCells c cells (RunCoins.ofCoins5 ⟨pad, b, t⟩) := rfl

theorem midW_coins (pad : Fin padRows → K × K × K) (a b : Fin wLayout.maskDim → K)
    (t : Fin tLayout.maskDim → K) {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) {Hd : Type}
    (tC : Array K → m (Hd × Commitment)) (c : HalfCircuit) (stmt : Statement) (index : Commitment)
    (cells uC vC : Array K) (wCom : Commitment) :
    midW F tC c stmt (RunCoins.ofCoins5 ⟨pad, a, t⟩) index cells uC vC wCom =
      midW F tC c stmt (RunCoins.ofCoins5 ⟨pad, b, t⟩) index cells uC vC wCom := rfl

/-- `T`'s real handle. -/
def realH (p : Tree × Array K) : Hd5 := Hd5.real p.1 p.2

/-- `T`'s commitment in the world `simW, false` is WHIR's, its handle the real one. -/
theorem hybPcs_commit_T (simW : Bool) (t : Array K) :
    (hybPcs simW false).commit (circuit5.cellVars + 4) t =
      (fun p ↦ (realH p.1, p.2)) <$> liftSim (tPcs.commit (circuit5.cellVars + 4) t) := by
  have hc : ¬ ((circuit5.cellVars + 4 = wLayout.n ∧ simW = true) ∨ (circuit5.cellVars + 4 = tLayout.n ∧ false = true)) := by
    simp [circuit5_cellVars, wLayout, haLayout]
  simp only [hybPcs, hc, if_false, tPcs, realPcs, liftSim, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  rw [show simulateQ progOracle (commitmentWith queryPermutation (circuit5.cellVars + 4) t) =
    commitmentWith simPerm (circuit5.cellVars + 4) t from commitmentWith_hom (simHom progOracle) _ _ _]
  rfl

/-- `T`'s opening of a real handle in the simulator's world is WHIR's. -/
theorem simOpen_realH (x : Tree × Array K) (c : Commitment) (cl : Claim) :
    simOpen (realH x) c cl = liftSim (tPcs.openClaim x c cl) := by
  simp only [simOpen, realH, tPcs, realPcs, liftSim]
  exact (proveClaimWith_hom (simHom progOracle) queryPermutation nonceFuel x.1 x.2 c cl).symm

theorem liftSim_midWE (stmt : Statement) (D : Distinguisher5) (st : StW) (wCom : Commitment) :
    simulateQ progOracle (midWE stmt D st wCom) = (do
      let e ← midW simPerm (fun t ↦ liftSim (tPcs.commit (circuit5.cellVars + 4) t)) circuit5 stmt st.coins
        st.index st.cells st.uC st.vC wCom
      match e with
      | none => do
        let b ← simulateQ progOracle (D none)
        return .inl b
      | some ms => return .inr ((st, ms), ms.red.commitments.witness, ms.red.claims.witness)) := by
  unfold midWE
  simp only [simulateQ_bind]
  rw [show simulateQ progOracle (midW queryPermutation (tPcs.commit (circuit5.cellVars + 4)) circuit5 stmt st.coins
      st.index st.cells st.uC st.vC wCom) = _ from midW_hom (simHom progOracle) queryPermutation _ _ _ _ _ _ _ _ _]
  congr 1; funext e
  rcases e with _ | ms <;> simp [simulateQ_bind, simulateQ_pure]

theorem liftSim_postWE (D : Distinguisher5) (p : StW × MidW (Tree × Array K)) (oW : Option Compile.Proof) :
    simulateQ progOracle (postWE D p oW) = (do
      let proof ← postW simPerm nonceFuel (fun h c cl ↦ liftSim (tPcs.openClaim h c cl)) p.1.indexTree
        circuit5.wiringTable5 p.1.index p.2 oW
      simulateQ progOracle (D proof)) := by
  unfold postWE
  simp only [simulateQ_bind]
  rw [show simulateQ progOracle (postW queryPermutation nonceFuel tPcs.openClaim p.1.indexTree circuit5.wiringTable5
      p.1.index p.2 oW) = _ from postW_hom (simHom progOracle) queryPermutation _ _ _ _ _ _ _]
  rfl

/-- **`hyb5 simW false` is the adaptive experiment of `W`'s environment** (the simulator's world, before the run
from the empty state). -/
theorem hyb5_body_eq (simW : Bool) (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    (do
      let coins ← liftSim sampleCoins5
      let proof ← proveWithPcs5 simPerm (hybPcs simW false) nonceFuel circuit5 stmt (cells5 w)
        (RunCoins.ofCoins5 coins)
      simulateQ progOracle (D proof)) =
    adaptBody₁ wLayout simW false preW₀ (preW₁ w) (midWE stmt D) (postWE D) := by
  rw [sampleCoins5_eq]
  unfold adaptBody₁ preW₁
  simp only [liftSim, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  refine bind_congr fun pad ↦ ?_
  refine bind_congr fun mW ↦ ?_
  refine bind_congr fun mT ↦ ?_
  rw [proveWithPcs5_splitW,
    show simulateQ progOracle (commitmentWith queryPermutation circuit5.cellVars circuit5.wiringTable5) = _ from
      commitmentWith_hom (simHom progOracle) queryPermutation _ _]
  simp only [bind_assoc]
  refine bind_congr fun ⟨indexTree, index⟩ ↦ ?_
  simp only [pure_bind]
  rw [padCells_coins pad mW 0 mT, witnessTable5_eq _ _ (size_columnCoeffs _) pad mW mT,
    show circuit5.cellVars + 2 = wLayout.n from rfl]
  simp only [midW_coins pad mW 0 mT]
  refine bind_congr fun ⟨wTree, wCom⟩ ↦ ?_
  dsimp only
  rw [liftSim_midWE]
  dsimp only
  erw [midW_mapH simPerm realH (fun t ↦ liftSim (tPcs.commit (circuit5.cellVars + 4) t))
    ((hybPcs simW false).commit (circuit5.cellVars + 4)) (hybPcs_commit_T simW)]
  rw [bind_map_left]
  simp only [bind_assoc]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | ms
  · simp
  · simp only [Option.map_some, pure_bind, bind_assoc]
    refine bind_congr fun oW ↦ ?_
    rw [liftSim_postWE]
    show postW simPerm nonceFuel simOpen indexTree _ index (ms.mapH realH) oW >>= _ = _
    erw [postW_mapH simPerm realH nonceFuel (fun h c cl ↦ liftSim (tPcs.openClaim h c cl)) simOpen simOpen_realH]

/-- **`hyb5 simW false` is the adaptive experiment of `W`'s layout** for `W`'s environment, in the world
`simW, false`. -/
theorem hyb5_eq_adaptW (simW : Bool) (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    hyb5 simW false stmt w D =
      adaptExp wLayout simW false (liftE preW₀) (fun s ↦ liftE (preW₁ w s)) (fun s c ↦ liftE (midWE stmt D s c))
        (fun s o ↦ liftE (postWE D s o)) := by
  rw [adaptExp_liftE, ← hyb5_body_eq]
  rfl

/-! ### The real experiment is `hyb5 false false` -/

theorem permWith_nil : MerkleHide.permWith ([] : PermutationEdges KeccakState) = lazyRandomPermutation := by
  funext q
  cases q <;> simp [MerkleHide.permWith, lazyRandomPermutation] <;> rfl

/-- With no programmed edge, the simulator's oracle runs a computation as the lazily sampled permutation. -/
theorem run_simulateQ_progOracle {α : Type} (X : OracleComp RandomPermutationOracles α) (E : Edges) :
    (simulateQ progOracle X).run (E, []) =
      (fun p ↦ (p.1, (p.2, ([] : PermutationEdges KeccakState)))) <$>
        (simulateQ lazyRandomPermutationOracles X).run E := by
  induction X using OracleComp.inductionOn generalizing E with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    have ht : (progOracle t).run (E, []) =
        (fun p ↦ (p.1, (p.2, ([] : PermutationEdges KeccakState)))) <$> (lazyRandomPermutationOracles t).run E := by
      rcases t with n | q
      · simp [progOracle, lazyRandomPermutationOracles, StateT.run]
        rfl
      · simp only [progOracle, lazyRandomPermutationOracles]
        show (fun p ↦ (p.1, (p.2, ([] : PermutationEdges KeccakState)))) <$> (MerkleHide.permWith [] q).run E = _
        rw [permWith_nil]
        rfl
    rw [ht, bind_map_left]
    refine bind_congr fun p ↦ ?_
    exact ih p.1 p.2

theorem runWithRandomPermutation_eq {α : Type} (X : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation X = (simulateQ progOracle X).run' simS₀ := by
  show _ = Prod.fst <$> (simulateQ progOracle X).run ([], [])
  rw [run_simulateQ_progOracle, Functor.map_map]
  rfl

/-- **The prover through a monad morphism**, the PCS read through it. -/
theorem proveWithPcs5_hom {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (φ : MH m n)
    (F : KeccakState → m KeccakState) {Hd : Type} (pcs : PcsOps m Hd) (fuel : ℕ) (c : HalfCircuit)
    (stmt : Statement) (cells₀ : Array K) (coins : RunCoins) :
    φ.app (proveWithPcs5 F pcs fuel c stmt cells₀ coins) =
      proveWithPcs5 (fun x ↦ φ.app (F x)) (mapPcs pcs φ) fuel c stmt cells₀ coins := by
  rw [proveWithPcs5_splitW, proveWithPcs5_splitW]
  simp only [φ.app_bind, commitmentWith_hom]
  refine bind_congr fun ⟨it, ix⟩ ↦ ?_
  dsimp only
  try simp only [φ.app_bind]
  refine bind_congr fun ⟨wT, wC⟩ ↦ ?_
  dsimp only
  simp only [φ.app_bind, midW_hom]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | st
  · simp [φ.app_pure]
  · simp only [φ.app_bind, postW_hom]
    rfl

/-- **The prover with its PCS's handles changed by a map.** -/
theorem proveWithPcs5_mapH {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)
    {Hd Hd' : Type} (f : Hd → Hd') (pcs : PcsOps m Hd) (pcs' : PcsOps m Hd')
    (hc : ∀ μ t, pcs'.commit μ t = (fun p ↦ (f p.1, p.2)) <$> pcs.commit μ t)
    (ho : ∀ h c cl, pcs'.openClaim (f h) c cl = pcs.openClaim h c cl) (fuel : ℕ) (c : HalfCircuit)
    (stmt : Statement) (cells₀ : Array K) (coins : RunCoins) :
    proveWithPcs5 F pcs' fuel c stmt cells₀ coins = proveWithPcs5 F pcs fuel c stmt cells₀ coins := by
  rw [proveWithPcs5_splitW, proveWithPcs5_splitW]
  refine bind_congr fun ⟨it, ix⟩ ↦ ?_
  dsimp only
  rw [hc, bind_map_left]
  refine bind_congr fun ⟨wT, wC⟩ ↦ ?_
  dsimp only
  erw [midW_mapH F f (pcs.commit (c.cellVars + 4)) (pcs'.commit (c.cellVars + 4)) (hc _)]
  rw [bind_map_left]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | st
  · rfl
  · simp only [Option.map_some]
    show (pcs'.openClaim (f wT) _ _ >>= fun oW ↦ postW F fuel pcs'.openClaim it c.wiringTable5 ix (st.mapH f) oW) = _
    rw [ho]
    refine bind_congr fun oW ↦ ?_
    exact postW_mapH F f fuel pcs.openClaim pcs'.openClaim ho it c.wiringTable5 ix st oW

/-- **The real experiment is the hybrid with no table simulated.** -/
theorem realExperiment5_eq (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    realExperiment5 stmt w D = hyb5 false false stmt w D := by
  unfold realExperiment5 pcsExperiment5 hyb5
  rw [runWithRandomPermutation_eq]
  simp only [simulateQ_bind]
  refine congrArg (fun x ↦ StateT.run' x simS₀) (bind_congr fun coins ↦ ?_)
  rw [show simulateQ progOracle (proveWithPcs5 queryPermutation (realPcs queryPermutation nonceFuel) nonceFuel
      circuit5 stmt (cells5 w) (RunCoins.ofCoins5 coins)) = _ from
    proveWithPcs5_hom (simHom progOracle) queryPermutation _ _ _ _ _ _]
  have hc : ∀ μ t, (hybPcs false false).commit μ t = (fun p ↦ (realH p.1, p.2)) <$>
      (mapPcs (realPcs queryPermutation nonceFuel) (simHom progOracle)).commit μ t := by
    intro μ t
    simp only [hybPcs, Bool.false_eq_true, and_false, or_self, if_false, mapPcs, realPcs, simHom, simulateQ_bind,
      simulateQ_pure, map_bind, map_pure]
    rw [show simulateQ progOracle (commitmentWith queryPermutation μ t) = commitmentWith simPerm μ t from
      commitmentWith_hom (simHom progOracle) _ _ _]
    rfl
  have ho : ∀ h c cl, (hybPcs false false).openClaim (realH h) c cl =
      (mapPcs (realPcs queryPermutation nonceFuel) (simHom progOracle)).openClaim h c cl := fun h c cl ↦
    simOpen_realH h c cl
  rw [← proveWithPcs5_mapH _ realH _ (hybPcs false false) hc ho]
  rfl

/-! ### `StepW` from the single-table statement -/

theorem Within.mono {A B : ProbComp Bool} {ε ε' : ℝ≥0∞} (h : Within A B ε) (hε : ε ≤ ε') : Within A B ε' :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

/-- An environment of the model's computations commits no other table. -/
theorem sameSize_liftE (L : V5zCore.Layout) {α : Type} (X : OracleComp RandomPermutationOracles α) :
    QueryCostAtMost (liftE X) (sameSizeCost L) 0 := by
  induction X using OracleComp.inductionOn with
  | pure a => simp [liftE, QueryCostAtMost]
  | query_bind t k ih =>
    simp only [liftE, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      embedImpl] at ih ⊢
    unfold QueryCostAtMost at ih ⊢
    rw [isQueryBound_query_bind_iff]
    exact ⟨by simp [sameSizeCost], fun u ↦ by simpa [sameSizeCost] using ih u⟩

/-- **The reduction's calls** (`W`'s environment): when the distinguisher makes at most `Q` calls, the
environment's four parts make at most `Q + QrW` (the index's commitment and opening, `T`'s commitment and opening,
the transcript's calls: the reduction's own calls, counted as the distinguisher's in the single-table statement). -/
def CostW (qo QrW : ℕ) : Prop :=
  ∀ (stmt : Statement) (w : Secret) (D : Distinguisher5) (Q : ℕ),
    (∀ proof, QueryCostAtMost (D proof) permutationCallCost Q) →
    ∃ Q₀ Q₁ Q₂ Q₃ : ℕ, Q₀ + Q₁ + Q₂ + Q₃ ≤ Q + QrW ∧ QueryCostAtMost (liftE preW₀) (eCost qo) Q₀ ∧
      (∀ s, QueryCostAtMost (liftE (preW₁ w s)) (eCost qo) Q₁) ∧
      (∀ s c, QueryCostAtMost (liftE (midWE stmt D s c)) (eCost qo) Q₂) ∧
      (∀ s o, QueryCostAtMost (liftE (postWE D s o)) (eCost qo) Q₃)

/-- `W`'s bad opening in the real world. -/
def flagW (good : List E → Prop) (stmt : Statement) (w : Secret) (D : Distinguisher5) : ProbComp Bool :=
  flagExp wLayout good false false (liftE preW₀) (fun s ↦ liftE (preW₁ w s)) (fun s c ↦ liftE (midWE stmt D s c))

/-- **`W`'s opening is bad with probability at most `δ`** in the real world: the claim's commitment not `W`'s,
its value not `W`'s, or its point not `good` (for (N2): only when `s ∈ K`, `formal/N2Claims`). -/
def FlagW (good : List E → Prop) (δ : ℝ≥0∞) : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w → ∀ D : Distinguisher5,
    Pr{let b ← flagW good stmt w D}[b = true] ≤ δ

set_option maxRecDepth 8000 in
/-- **`StepW` from the single-table statement for `W`** (Theorem 1 with the claim point chosen after the
commitment, `AdaptiveSim wLayout good (false, false) (true, false) qo εA`), the reduction's calls (`CostW`) and the
bad opening's probability (`FlagW`): within `εA (Q + QrW) + δ`. This is the `W`-first chain's step
(`realExperiment5 ≈ hyb5 true false`); the deployed chain (`End.lean`) simulates `T` first. -/
theorem stepWFirst_of_adaptive {good : List E → Prop} {qo QrW : ℕ} {εA : ℕ → ℝ≥0∞} {δ : ℝ≥0∞}
    (hA : AdaptiveSim wLayout good (false, false) (true, false) qo εA) (hcost : CostW qo QrW)
    (hflag : FlagW good δ) : Step realExperiment5 (hyb5 true false) fun Q ↦ εA (Q + QrW) + δ := by
  intro stmt w hrel D Q hD
  obtain ⟨Q₀, Q₁, Q₂, Q₃, hsum, h₀, h₁, h₂, h₃⟩ := hcost stmt w D Q hD
  refine (fun h ↦ ?_) (hA (σ₀ := Fin padRows → K × K × K) (σ₁ := StW) (σ₂ := StW × MidW (Tree × Array K))
    (liftE preW₀) (fun s ↦ liftE (preW₁ w s)) (fun s c ↦ liftE (midWE stmt D s c))
    (fun s o ↦ liftE (postWE D s o)) Q₀ Q₁ Q₂ Q₃ (Q + QrW) hsum ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [realExperiment5_eq, hyb5_eq_adaptW, hyb5_eq_adaptW]
    exact Within.mono h (add_le_add_right (hflag stmt w hrel D) _)
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact sameSize_liftE _ _
  · exact fun _ ↦ sameSize_liftE _ _
  · exact fun _ _ ↦ sameSize_liftE _ _
  · exact fun _ _ ↦ sameSize_liftE _ _

end

end V5z.StepWT
