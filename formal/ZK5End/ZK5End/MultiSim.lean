-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs): `simulator5` written over its five operations (`π`, the chain answers, the fake
-- table, a uniform scalar, the programming), so that it may be run with its programming kept privately.
import ZK5End.MultiDefs

/-!
# The simulator over its operations

`simulator5` (`ZK5End.Defs`) uses the simulator's model through five operations: `π` (`simPerm`), fresh chain
answers (`sampleYs`), the fake table (`fakeTable`), a uniform scalar (`coinE`), and the programming of edges
(`programOpened`). **`simulatorG o c stmt`** is the same program over any operations `o : SimOps m` in any monad;
**`simulator5_eq_G`**: `simulator5 = simulatorG trueOps circuit5` (by definition).

**`simulatorG_hom`**: a monad morphism `φ` carries `simulatorG o` to `simulatorG (o.map φ)` (the hom lemmas of
`StepWTHom` for `commitmentWith`, `levelsM`, `oodPointWith`, the chain, `reduceWith5`, `proveClaimWith`).
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.StepWT (MH)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- Programmed edges. -/
abbrev PE : Type := PermutationEdges KeccakState

/-- **The simulator's operations**: `π`, `N` leaves' fresh chain answers, the fake table of a layout (claim, point,
answer), a uniform scalar, and programming a list of edges. -/
structure SimOps (m : Type → Type) where
  F : KeccakState → m KeccakState
  ys : ℕ → m (Array (Array KeccakState))
  table : V5zCore.Layout → Claim → List E → E → m (Array K)
  coin : m E
  prog : PE → m Unit

/-- **The edges `simOpen` programs**: the chains of the leaves `R` of the word `word` onto the chain answers `ys`. -/
def openedEdges (word : Word) (ys : Array (Array KeccakState)) (R : List ℕ) : PE :=
  R.flatMap fun i ↦ MerkleHide.KeccakLeaf.keccakChain.edges (word i) (ysAt ys i)

variable {m : Type → Type} [Monad m]

/-- `simCommit` over the operations (the answer a uniform scalar). -/
def simCommitG (o : SimOps m) (μ : ℕ) : m (Hd5 × Commitment) := do
  let ys ← o.ys (2 ^ height μ)
  let digests : Array Digest := ys.map fun y ↦ MerkleHide.KeccakLeaf.keccakChain.out (y.getD 3 default)
  let levels ← levelsM o.F (height μ) digests
  let root : Digest := (levels.toArray.getD (height μ) #[]).getD 0 default
  let z ← oodPointWith o.F μ root
  let a ← o.coin
  return (.sim μ ys levels z, ⟨root, a⟩)

/-- `simOpen` over the operations. -/
def simOpenG (o : SimOps m) (h : Hd5) (c : Commitment) (claim : Claim) : m (Option Compile.Proof) :=
  match h with
  | .real tree table => proveClaimWith o.F nonceFuel tree table c claim
  | .sim μ ys levels z => do
    let table ← o.table (layoutOf μ) claim z c.ood
    let word := stackWordFast μ logInvRate table
    let r ← proveClaimWith o.F nonceFuel ⟨height μ, word, levels.toArray⟩ table c claim
    o.prog (openedEdges word ys (revList (layoutOf μ) (revOpen (layoutOf μ) levels.toArray (c, claim) r)))
    return r

/-- **The simulator over its operations** (`simulator5Of`'s program). -/
def simulatorG (o : SimOps m) (c : HalfCircuit) (stmt : Statement) : m (Option Proof5) := do
  let mv := c.cellVars
  let sigmaHat := c.wiringTable5
  let (indexTree, index) ← commitmentWith o.F mv sigmaHat
  let (hW, wCom) ← simCommitG o (mv + 2)
  let ch ← Chain.startWith o.F (label5 index stmt)
  let wS := CommitmentScalars.of wCom
  let ch := ch.absorbCommitment wS
  let (α, ch) ← ch.squeezeWith o.F
  if denom5 c stmt α = 0 then return none
  let (hT, tCom) ← simCommitG o (mv + 4)
  let tS := CommitmentScalars.of tCom
  let ch := ch.absorbCommitment tS
  let (s, _) ← ch.squeezeWith o.F
  let x ← o.coin
  let cc ← o.coin
  let y ← o.coin
  let v ← o.coin
  let (_, nextU, nextV) := valuesAt5 c #[] #[] s
  let proof : ReductionProof5 := ⟨wS, tS, ![x, cc, y, v], nextU, nextV⟩
  let some r ← reduceWith5 o.F c.logRows index stmt proof | return none
  let some oW ← simOpenG o hW r.commitments.witness r.claims.witness | return none
  let some oσ ← proveClaimWith o.F nonceFuel indexTree sigmaHat index r.claims.wiring | return none
  let some oT ← simOpenG o hT r.commitments.table r.claims.copy | return none
  return some ⟨proof, ⟨oW, oσ, oT⟩⟩

/-- **The simulator's own operations** (`simulator5`'s). -/
def trueOps : SimOps (StateT SimState ProbComp) where
  F := simPerm
  ys N := liftSim (sampleYs N)
  table L claim z a := liftSim (fakeTable L claim z a)
  coin := simCoinE
  prog V := modify fun s ↦ (s.1, V ++ s.2)

/-- **`simulator5` is `simulatorG` at its own operations.** -/
theorem simulator5Of_eq_G (c : HalfCircuit) (stmt : Statement) : simulator5Of c stmt = simulatorG trueOps c stmt :=
  rfl

theorem simulator5_eq_G (stmt : Statement) : simulator5 stmt = simulatorG trueOps circuit5 stmt :=
  simulator5Of_eq_G circuit5 stmt

/-! ### Through a monad morphism -/

/-- The operations read through a monad morphism. -/
def SimOps.map {n : Type → Type} [Monad n] (o : SimOps m) (φ : MH m n) : SimOps n where
  F x := φ.app (o.F x)
  ys N := φ.app (o.ys N)
  table L claim z a := φ.app (o.table L claim z a)
  coin := φ.app o.coin
  prog V := φ.app (o.prog V)

section Hom

variable [LawfulMonad m] {n : Type → Type} [Monad n] [LawfulMonad n] (φ : MH m n) (o : SimOps m)

open V5z.StepWT in
theorem simCommitG_hom (μ : ℕ) : φ.app (simCommitG o μ) = simCommitG (o.map φ) μ := by
  simp only [simCommitG, φ.app_bind, φ.app_pure, levelsM_hom, oodPointWith_hom]
  rfl

open V5z.StepWT in
theorem simOpenG_hom (h : Hd5) (c : Commitment) (claim : Claim) :
    φ.app (simOpenG o h c claim) = simOpenG (o.map φ) h c claim := by
  cases h with
  | real tree table => exact proveClaimWith_hom φ o.F nonceFuel tree table c claim
  | sim μ ys levels z =>
    simp only [simOpenG, φ.app_bind, φ.app_pure, proveClaimWith_hom]
    rfl

open V5z.StepWT in
/-- **`simulatorG` through a monad morphism.** -/
theorem simulatorG_hom (c : HalfCircuit) (stmt : Statement) :
    φ.app (simulatorG o c stmt) = simulatorG (o.map φ) c stmt := by
  unfold simulatorG
  simp only [φ.app_bind, φ.app_pure, commitmentWith_hom, simCommitG_hom, startWith_hom, squeezeWith_hom]
  refine bind_congr fun ⟨it, ix⟩ ↦ ?_
  dsimp only
  refine bind_congr fun ⟨hW, wCom⟩ ↦ ?_
  dsimp only
  refine bind_congr fun ch ↦ bind_congr fun ⟨α, ch'⟩ ↦ ?_
  dsimp only
  split
  · simp only [φ.app_pure]
  · simp only [φ.app_bind, φ.app_pure, simCommitG_hom, squeezeWith_hom, reduceWith5_hom]
    refine bind_congr fun ⟨hT, tCom⟩ ↦ ?_
    dsimp only
    refine bind_congr fun ⟨s, ch''⟩ ↦ ?_
    dsimp only
    refine bind_congr fun x ↦ bind_congr fun cc ↦ bind_congr fun y ↦ bind_congr fun v ↦ bind_congr fun r ↦ ?_
    rcases r with _ | r
    · simp only [φ.app_pure]
    · simp only [φ.app_bind, simOpenG_hom]
      refine bind_congr fun oW ↦ ?_
      rcases oW with _ | oW
      · simp only [φ.app_pure]
      · simp only [φ.app_bind, proveClaimWith_hom]
        refine bind_congr fun oσ ↦ ?_
        rcases oσ with _ | oσ
        · simp only [φ.app_pure]
        · simp only [φ.app_bind, simOpenG_hom]
          refine bind_congr fun oT ↦ ?_
          rcases oT with _ | oT
          · simp only [φ.app_pure]
          · simp only [φ.app_pure]

end Hom

end

end V5z.Multi
