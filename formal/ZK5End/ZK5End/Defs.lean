-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P). The experiments and the simulator's model mirror `formal/Statement`'s
-- (`Security.lean`'s `pcsExperiment`, `idealExperimentWith`, `ZeroKnowledgeWith`; `Zk.lean`'s `edgeOracle`), in
-- leanerVM `mumbai`'s random-permutation model (6175f1a0, MIT OR Apache-2.0); the programmed permutation is WP-H's
-- (`MerkleHide.permWith`, `MerkleHide.KeccakLeaf.keccakChain`).
import PcsQuotient5
import MerkleHide
import PcsQuotient.Zk
import ZK5End.Solve
import ZK5End.RevOpen

/-!
# v5z over plain WHIR: the experiments and the simulator

* **The real experiment** (`pcsExperiment5 pcs`, `realExperiment5 = pcsExperiment5 realPcs`): uniform `Coins5`
  (`sampleCoins5`: the padding rows' `X, Y, C`, `W`'s and `T`'s mask coordinates), the v5z prover
  (`PcsQuotient5.proveWithPcs5`) on the deployed half circuit (`circuit5`), then the distinguisher, against the
  lazily sampled permutation.
* **Zero knowledge** (`ZeroKnowledgeWith5`): `Security.lean`'s `ZeroKnowledgeWith` for v5z's proofs (`Proof5`).
* **The simulator's model** (`progOracle`): coins forwarded, `π` the lazily sampled permutation with the
  **programmed edges** of the state's second component behind its own (`MerkleHide.permWith`).
* **The plain PCS simulator** (`simCommit`, `simOpen`), in the Merkle hybrid of WP-H: a commitment's level-0 leaf
  chains are fresh uniform states (`sampleYs`), its root the tree over their digests (`levelsM` over `π`), its
  out-of-domain point from the root as the verifier draws it, its answer given; an opening fixes a table of the
  layout (`fakeTable`: data with the claim's value, a uniform mask moved onto the answer's fibre, `fixMask`), runs
  mumbai's honest WHIR prover (`proveClaimWith`) on that table with the committed levels, then programs **only the
  opened leaves'** chains of that table onto the committed answers (`programOpened` on `revOpen`'s leaves: those the
  proof's Merkle paths open against the committed levels), WP-H's hybrid order.
* **The hybrids** (`hyb5 simW simT`): the honest prover with the witness, `W` (`simW`) and `T` (`simT`) committed and
  opened by the plain simulator with the tables' own out-of-domain answers, the index and its opening real.
* **The simulator** (`simulator5`), in v5z's transcript order (`V5zCore.transcript5`): the index (public, real);
  `W`'s root (Merkle hybrid) and a uniform answer; `α` (stopping where the prover does, `denom5 α = 0`, `T`'s
  correction's denominator, public); `T`'s likewise; `s`; `X, C, Y, V` uniform, `next_u`, `next_v`
  the public index's; `c₀, c₂₃, r`; the claims (`reduceWith5`, as the verifier); `W`'s opening, the index's (real),
  `T`'s.

The simulator reads no witness and makes no choice: the fake data and the mask shifts are explicit linear solves
(`ZK5End.Solve`: a greedy basis of at most three coordinates, the unique solution on it), and `simulator5` is the
simulator template `simulator5With` at those two solves (`ZK5End.Explicit`, `simulator5_eq_with`).
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open scoped ENNReal

noncomputable section

/-! ### The real experiment -/

/-- The deployed half circuit (`2^22` rows, the padded wiring). -/
def circuit5 : HalfCircuit := HalfCircuit.of (membership logRows)

/-- The circuit's cells of a secret (the padding rows overwritten by the prover). -/
def cells5 (w : Secret) : Array K := (membership logRows).cells (membershipInputs w)

/-- `n` uniform words of `K` from the model's coins. -/
def sampleWords (n : ℕ) : OracleComp RandomPermutationOracles (Fin n → K) := do
  let w ← (List.range n).mapM fun _ ↦ coinWord
  return fun j ↦ K.ofLane (w.getD j.val 0)

/-- **Uniform v5z randomness** (`Coins5`): the padding rows' `X, Y, C`, `W`'s and `T`'s mask coordinates. -/
def sampleCoins5 : OracleComp RandomPermutationOracles Coins5 := do
  let x ← sampleWords padRows
  let y ← sampleWords padRows
  let c ← sampleWords padRows
  let mW ← sampleWords wLayout.maskDim
  let mT ← sampleWords tLayout.maskDim
  return ⟨fun k ↦ (x k, y k, c k), mW, mT⟩

/-- A distinguisher of a v5z proof (`none` if the prover made none), with oracle access to `π` and `π⁻¹`. -/
abbrev Distinguisher5 : Type := Option Proof5 → OracleComp RandomPermutationOracles Bool

/-- **The experiment of v5z over the PCS `pcs`**: uniform `Coins5`, the honest prover's proof of `stmt` from `w`
(its two secret tables committed and opened by `pcs`), then the distinguisher, against the lazily sampled
permutation. -/
def pcsExperiment5 {Hd : Type} (pcs : PcsOps (OracleComp RandomPermutationOracles) Hd) (stmt : Statement)
    (w : Secret) (D : Distinguisher5) : ProbComp Bool :=
  runWithRandomPermutation do
    let coins ← sampleCoins5
    D (← proveWithPcs5 queryPermutation pcs nonceFuel circuit5 stmt (cells5 w) (RunCoins.ofCoins5 coins))

/-- **The deployed v5z prover's experiment**: plain WHIR (`realPcs`, mumbai's prover) on the masked layouts. -/
def realExperiment5 (stmt : Statement) (w : Secret) (D : Distinguisher5) : ProbComp Bool :=
  pcsExperiment5 (realPcs queryPermutation nonceFuel) stmt w D

/-- **The ideal experiment of a simulator** (`idealExperimentWith` for `Proof5`). -/
def idealExperiment5 {S : Type} (s₀ : S) (sim : Statement → StateT S ProbComp (Option Proof5))
    (simOracle : QueryImpl RandomPermutationOracles (StateT S ProbComp)) (stmt : Statement)
    (D : Distinguisher5) : ProbComp Bool :=
  (do
    let proof ← sim stmt
    simulateQ simOracle (D proof)).run' s₀

/-- **Statistical zero knowledge of v5z over the PCS `pcs`** in the programmable random-permutation model
(`ZeroKnowledgeWith` for v5z): for every statement and witness of the relation and every distinguisher of at most
`Q` calls of `π`, `π⁻¹`, the real and the ideal verdicts differ by at most `ζ Q`. One proof, from an empty `π`, the
distinguisher after it. -/
def ZeroKnowledgeWith5 {Hd : Type} (pcs : PcsOps (OracleComp RandomPermutationOracles) Hd) {S : Type} (s₀ : S)
    (sim : Statement → StateT S ProbComp (Option Proof5))
    (simOracle : QueryImpl RandomPermutationOracles (StateT S ProbComp)) (ζ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w →
  ∀ (D : Distinguisher5) (Q : ℕ), (∀ proof, QueryCostAtMost (D proof) permutationCallCost Q) →
    Pr{let b ← pcsExperiment5 pcs stmt w D}[b = true] ≤
        Pr{let b ← idealExperiment5 s₀ sim simOracle stmt D}[b = true] + ζ Q ∧
      Pr{let b ← idealExperiment5 s₀ sim simOracle stmt D}[b = true] ≤
        Pr{let b ← pcsExperiment5 pcs stmt w D}[b = true] + ζ Q

/-! ### The simulator's model: a lazily sampled permutation with programmed edges -/

/-- The simulator's state: the permutation's own edges, and the programmed edges behind them. -/
abbrev SimState : Type := Edges × PermutationEdges KeccakState

/-- The empty state. -/
def simS₀ : SimState := ([], [])

/-- **The simulator's oracle**: coins forwarded, `π` and `π⁻¹` the lazily sampled permutation with the programmed
edges behind its own (`MerkleHide.permWith`). With no programmed edge it is the model's. -/
def progOracle : QueryImpl RandomPermutationOracles (StateT SimState ProbComp)
  | .inl n => StateT.mk fun s ↦ (fun u ↦ (u, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inr q => StateT.mk fun s ↦ (fun p ↦ (p.1, (p.2, s.2))) <$> (MerkleHide.permWith s.2 q).run s.1

/-- The simulator's `π`. -/
def simPerm (x : KeccakState) : StateT SimState ProbComp KeccakState := simulateQ progOracle (queryPermutation x)

/-- A model computation run in the simulator's model. -/
def liftSim {α : Type} (oa : OracleComp RandomPermutationOracles α) : StateT SimState ProbComp α :=
  simulateQ progOracle oa

/-! ### The plain PCS simulator -/

/-- A uniform Keccak state from the model's coins (25 words). -/
def coinState : OracleComp RandomPermutationOracles KeccakState := do
  let w ← (List.range 25).mapM fun _ ↦ coinWord
  return Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0

/-- **Fresh chain answers** for `N` leaves: four uniform states a leaf (the answers of its Keccak-256 chain of four
calls, `keccakChain`). -/
def sampleYs (N : ℕ) : OracleComp RandomPermutationOracles (Array (Array KeccakState)) := do
  let ys ← (List.range N).mapM fun _ ↦ (List.range 4).mapM fun _ ↦ coinState
  return (ys.map List.toArray).toArray

/-- Leaf `i`'s chain answers as `keccakChain` takes them. -/
def ysAt (ys : Array (Array KeccakState)) (i : ℕ) : Fin 4 → KeccakState :=
  fun k ↦ (ys.getD i #[]).getD k.val default

/-- The level-0 height of a table of `2^μ` words at rate `1/2` (`commitWith`). -/
def height (μ : ℕ) : ℕ := μ - PcsQuotient.laneFold + logInvRate

/-- **The layout of a committed size**: `W`'s (`2^26`) or `T`'s (`2^28`). -/
def layoutOf (μ : ℕ) : V5zCore.Layout := if μ = wLayout.n then wLayout else tLayout

/-- **The handle of a commitment**: the real one (tree and table), or the simulated one (its size, its chain
answers, its levels, its out-of-domain point). -/
inductive Hd5 where
  | real (tree : Tree) (table : Array K)
  | sim (μ : ℕ) (ys : Array (Array KeccakState)) (levels : List (Array Digest)) (z : List E)

/-- **A simulated commitment** of `2^μ` words (WP-H's hybrid): fresh chain answers for every level-0 leaf, the
tree's levels over their digests (`levelsM` over `π`), the root, its out-of-domain point (`oodPointWith`, as the
verifier draws it) and the answer `ans z`. -/
def simCommit (μ : ℕ) (ans : List E → StateT SimState ProbComp E) : StateT SimState ProbComp (Hd5 × Commitment) := do
  let ys ← liftSim (sampleYs (2 ^ height μ))
  let digests : Array Digest := ys.map fun y ↦ MerkleHide.KeccakLeaf.keccakChain.out (y.getD 3 default)
  let levels ← levelsM simPerm (height μ) digests
  let root : Digest := (levels.toArray.getD (height μ) #[]).getD 0 default
  let z ← oodPointWith simPerm μ root
  let o ← ans z
  return (.sim μ ys levels z, ⟨root, o⟩)

/-- **The fake data**: data of the layout whose table has the value `v` at the point `pt` with the zero mask (the
masks are invisible at the claim's point, `MasksInvisible`); zero if none. **Explicit** (`ZK5End.Solve`): the
solve of the `K`-linear map `D ↦ tableEval (dataOf D) pt` on its greedy basis (at most three data coordinates,
`v`'s coordinates there, zero elsewhere), the unique such solution (`Solve.solveLin_unique`); no choice. Its
specification: `fakeData_spec`, `fakeData_of_not` (`ZK5End.Explicit`). -/
def fakeData (L : V5zCore.Layout) (pt : List E) (v : E) : Fin L.dataDim → K :=
  Solve.solveLin ((Solve.tabEvalLin L.n pt).comp L.dataOf) v

/-- **A mask with the answer `t` at `z`**, zero if none. **Explicit**: the solve of `ρ ↦ tableEval (maskOf ρ) z`
on its greedy basis (`ZK5End.Solve`), no choice. Its specification: `maskShift_spec`, `maskShift_of_not`
(`ZK5End.Explicit`). -/
def maskShift (L : V5zCore.Layout) (z : List E) (t : E) : Fin L.maskDim → K :=
  Solve.solveLin ((Solve.tabEvalLin L.n z).comp L.maskOf) t

/-- **The mask moved onto the answer's fibre**: `r + ρ`, `ρ` the shift that makes the table's answer at `z` equal
to `o`. For uniform `r` it is uniform on the fibre where the fibres are equal (the map onto the answer is onto). -/
def fixMask (L : V5zCore.Layout) (D : Fin L.dataDim → K) (z : List E) (o : E) (r : Fin L.maskDim → K) :
    Fin L.maskDim → K :=
  r + maskShift L z (o - tableEval (L.table D r).toArray z)

/-- **The simulated opening's table**: the fake data with the claim's value, the mask uniform moved onto the
answer `o` at `z`. -/
def fakeTable (L : V5zCore.Layout) (claim : Claim) (z : List E) (o : E) :
    OracleComp RandomPermutationOracles (Array K) := do
  let r ← sampleWords L.maskDim
  let D := fakeData L claim.point claim.value
  return (L.table D (fixMask L D z o r)).toArray

/-- **Program every level-0 leaf's chain** of the word `word` onto the chain answers `ys` (WP-H's ideal game). No
longer `simOpen`'s (which programs the opened leaves only, `programOpened`); kept for the superseded `LeafSwap`
files. -/
def programLeaves (N : ℕ) (word : Word) (ys : Array (Array KeccakState)) : StateT SimState ProbComp Unit :=
  modify fun s ↦ (s.1, (List.range N).flatMap
    (fun i ↦ MerkleHide.KeccakLeaf.keccakChain.edges (word i) (ysAt ys i)) ++ s.2)

/-- **Program the chains of the leaves `R`** of the word `word` onto the chain answers `ys` (the first of `R`
first). -/
def programOpened (word : Compile.Word) (ys : Array (Array KeccakState)) (R : List ℕ) : StateT SimState ProbComp Unit :=
  modify fun s ↦ (s.1, R.flatMap
    (fun i ↦ MerkleHide.KeccakLeaf.keccakChain.edges (word i) (ysAt ys i)) ++ s.2)

/-- **The leaves of a set**, in increasing order, as indices. -/
def revList (L : V5zCore.Layout) (R : Finset (Fin (V5zCore.PlainZkTable.nLeaves L))) : List ℕ :=
  ((List.finRange (V5zCore.PlainZkTable.nLeaves L)).filter (· ∈ R)).map Fin.val

/-- **A simulated opening**: the table of the layout with the claim's value and the committed answer, mumbai's
honest WHIR prover on that table with the committed levels, then **only the opened leaves'** chains programmed onto
the committed answers (`revOpen`: the leaves the proof's Merkle paths open against the committed levels; WP-H's
hybrid order: the opening first, its revealed leaves after). A real handle is opened by the real prover. -/
def simOpen (h : Hd5) (c : Commitment) (claim : Claim) : StateT SimState ProbComp (Option Compile.Proof) :=
  match h with
  | .real tree table => proveClaimWith simPerm nonceFuel tree table c claim
  | .sim μ ys levels z => do
    let table ← liftSim (fakeTable (layoutOf μ) claim z c.ood)
    let word := stackWordFast μ logInvRate table
    let o ← proveClaimWith simPerm nonceFuel ⟨height μ, word, levels.toArray⟩ table c claim
    programOpened word ys (revList (layoutOf μ) (revOpen (layoutOf μ) levels.toArray (c, claim) o))
    return o

/-- **The PCS of the hybrids**: `W` (size `2^26`) simulated if `simW`, `T` (`2^28`) if `simT`, each with its table's
own out-of-domain answer; otherwise WHIR's commitment, all over the simulator's `π`. -/
def hybPcs (simW simT : Bool) : PcsOps (StateT SimState ProbComp) Hd5 where
  commit μ table :=
    if (μ = wLayout.n ∧ simW = true) ∨ (μ = tLayout.n ∧ simT = true) then
      simCommit μ fun z ↦ pure (tableEval table z)
    else do
      let (tree, c) ← commitmentWith simPerm μ table
      return (.real tree table, c)
  openClaim h c claim := simOpen h c claim

/-! ### The hybrids and the simulator -/

/-- **The hybrid experiments**: the honest prover's proof from the witness, `W` and `T` committed and opened by the
plain simulator where `simW`, `simT`, then the distinguisher, every query answered by the simulator's oracle. -/
def hyb5 (simW simT : Bool) (stmt : Statement) (w : Secret) (D : Distinguisher5) : ProbComp Bool :=
  (do
    let coins ← liftSim sampleCoins5
    let proof ← proveWithPcs5 simPerm (hybPcs simW simT) nonceFuel circuit5 stmt (cells5 w)
      (RunCoins.ofCoins5 coins)
    simulateQ progOracle (D proof)).run' simS₀

/-- A uniform element of `E` in the simulator's model. -/
def simCoinE : StateT SimState ProbComp E := liftSim coinE

/-- `c_u c_v`: the public wiring columns' top coefficients' product (`T`'s correction `b`). -/
def bTop (c : HalfCircuit) : K :=
  c.sigmaCoeffs.1.getD (2 ^ (c.cellVars - 1) - 1) 0 * c.sigmaCoeffs.2.getD (2 ^ (c.cellVars - 1) - 1) 0

/-- **The `b` correction's denominator** `(D_u D_v)_{n'} + c_u c_v` (`tableData`): a function of `α` and the public
wiring (`D_u D_v`'s coefficients read no witness, `StepRevealProg.quotientRaw_snd`). The prover stops where it
vanishes, so the simulator does. -/
def denom5 (c : HalfCircuit) (stmt : Statement) (α : E) : E :=
  (quotientRaw c stmt #[] #[] #[] #[] α).2.getD (2 ^ (c.cellVars - 1)) 0 + ofK (bTop c)

/-- **The simulator** (`docs/membership/V5Z.md` §4), in v5z's transcript order: the index (public, real); `W`'s root
by the Merkle hybrid and a uniform answer; `α`; `T`'s likewise; `s`; `X, C, Y, V` uniform, `next_u, next_v` the
public index's at `s`; `c₀, c₂₃, r` and the claims (`reduceWith5`, as the verifier); the openings: `W`'s and `T`'s
simulated (`simOpen`), the index's real. It stops (`none`) where the prover does before `T` (`denom5 α = 0`: `T`'s
correction `b` has a vanishing denominator, a public function of `α`). It reads the statement only. -/
def simulator5Of (c : HalfCircuit) (stmt : Statement) : StateT SimState ProbComp (Option Proof5) := do
  let mv := c.cellVars
  let sigmaHat := c.wiringTable5
  let (indexTree, index) ← commitmentWith simPerm mv sigmaHat
  let (hW, wCom) ← simCommit (mv + 2) fun _ ↦ simCoinE
  let ch ← Chain.startWith simPerm (label5 index stmt)
  let wS := CommitmentScalars.of wCom
  let ch := ch.absorbCommitment wS
  let (α, ch) ← ch.squeezeWith simPerm
  if denom5 c stmt α = 0 then return none
  let (hT, tCom) ← simCommit (mv + 4) fun _ ↦ simCoinE
  let tS := CommitmentScalars.of tCom
  let ch := ch.absorbCommitment tS
  let (s, _) ← ch.squeezeWith simPerm
  let x ← simCoinE
  let cc ← simCoinE
  let y ← simCoinE
  let v ← simCoinE
  let (_, nextU, nextV) := valuesAt5 c #[] #[] s
  let proof : ReductionProof5 := ⟨wS, tS, ![x, cc, y, v], nextU, nextV⟩
  let some r ← reduceWith5 simPerm c.logRows index stmt proof | return none
  let some oW ← simOpen hW r.commitments.witness r.claims.witness | return none
  let some oσ ← proveClaimWith simPerm nonceFuel indexTree sigmaHat index r.claims.wiring | return none
  let some oT ← simOpen hT r.commitments.table r.claims.copy | return none
  return some ⟨proof, ⟨oW, oσ, oT⟩⟩

/-- **The simulator** of the deployed circuit. -/
def simulator5 (stmt : Statement) : StateT SimState ProbComp (Option Proof5) := simulator5Of circuit5 stmt

end

end V5z
