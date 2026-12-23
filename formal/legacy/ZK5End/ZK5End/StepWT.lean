-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`/`StepT`; `docs/LEAN_V5Z_PLAN.md` §2(e), `formal/V5zCore/README.md`, "Composition").
-- The worlds are `ZK5End.Defs`' (`progOracle`, `hybPcs`, `simOpen`), in leanerVM `mumbai`'s random-permutation model
-- (6175f1a0, MIT OR Apache-2.0).
import ZK5End.StepWTSplit
import ZK5End.End

/-!
# One table opened adaptively: the single-table statement `StepW` and `StepT` reduce to

**The environment** of one tested table of layout `L` is four oracle computations, over the model's oracles and the
calls of **another** table's PCS (`ESpec`: commit a table, open a claim on it; the world keeps its handle):

* `pre₀`, before the tested table's mask is drawn; `pre₁`, after it (it cannot see it), giving the tested table's
  data (or stopping with a verdict);
* the tested table committed: its mask uniform (`sampleWords L.maskDim`), the table `L.table D r`, the commitment of the world
  (`hybPcs`: WHIR's, or the plain simulator's with the table's own answer);
* `mid`, given the commitment: a commitment and a claim to open (**the claim point chosen after the commitment**), or
  a verdict;
* the tested table opened by the world (`simOpen`: WHIR's prover, or the plain simulator's fake table with the claim's
  value and the committed answer, its leaves programmed); then `post`, the verdict.

`adaptExp L simW simT …` runs it in the world of `hyb5 simW simT` (`progOracle`, every query through the simulator's
oracle; the other table's calls by `hybPcs simW simT`, its handle in the state). **`AdaptiveSim L good f₀ f₁ qo ε`**
is the single-table statement the steps take: the worlds `f₀` and `f₁` (which differ in the tested table only) are
within `ε Q` for environments of at most `Q` calls (`π`, `π⁻¹`; a call of the other PCS counted `qo`), that commit
no other table of the tested size, **plus the probability that the opened claim is bad** in world `f₀` (`flagExp`:
the claim's commitment not the tested one, its value not the table's, or its point not `good`: (N2) at the claim
point, `docs/ZK_PLAIN_WHIR.md`). For `W` it is Theorem 1 with the claim point chosen after the commitment (the
adaptive form of `PlainZkTable.theorem1`), for `T` Theorem 5's, in the presence of `W`'s simulated commitment and
opening (the other table).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### The other table's calls -/

/-- **A call of the other table's PCS**: commit a table of `2^μ` words; open a claim on the last commitment. -/
inductive OCall where
  | commit (μ : ℕ) (table : Array K)
  | openC (c : Commitment) (claim : Claim)

/-- Their answers: a commitment, an opening. -/
def oSpec : OracleSpec OCall
  | .commit _ _ => Commitment
  | .openC _ _ => Option Compile.Proof

/-- **The environment's oracles**: the model's (coins, `π`, `π⁻¹`) and the other table's PCS. -/
abbrev ESpec := RandomPermutationOracles + oSpec

/-- The world's state: the simulator's (`SimState`), and the other table's handle. -/
abbrev EState : Type := SimState × Option Hd5

/-- A computation of the simulator's world, the handle kept. -/
def liftS {α : Type} (x : StateT SimState ProbComp α) : StateT EState ProbComp α :=
  StateT.mk fun s ↦ (fun p ↦ (p.1, (p.2, s.2))) <$> x.run s.1

/-- **The world's oracles** (`hyb5 simW simT`'s): the model's queries by the simulator's oracle; the other table
committed by `hybPcs simW simT` (its handle kept), opened by the simulated or real opening of its handle. -/
def oImpl (simW simT : Bool) : QueryImpl ESpec (StateT EState ProbComp)
  | .inl t => liftS (progOracle t)
  | .inr (.commit μ table) => do
    let p ← liftS ((hybPcs simW simT).commit μ table)
    modify fun s ↦ (s.1, some p.1)
    pure p.2
  | .inr (.openC c claim) => do
    let s ← get
    match s.2 with
    | some h => liftS (simOpen h c claim)
    | none => pure none

/-- An environment's computation run in the world. -/
def runE (simW simT : Bool) {α : Type} (oa : OracleComp ESpec α) : StateT EState ProbComp α :=
  simulateQ (oImpl simW simT) oa

/-- The model's queries as the environment's. -/
def embedImpl : QueryImpl RandomPermutationOracles (OracleComp ESpec) :=
  fun t ↦ liftM (ESpec.query (.inl t))

/-- A computation of the model as one of the environment. -/
def liftE {α : Type} (oa : OracleComp RandomPermutationOracles α) : OracleComp ESpec α :=
  simulateQ embedImpl oa

/-! ### The adaptive experiment -/

variable (L : V5zCore.Layout)

/-- **The adaptive experiment's run** in the world `simW, simT`: `pre₀`; the tested table's mask; `pre₁`; the
tested table committed; `mid` (the claim, chosen after the commitment); the tested table opened; `post`. -/
def adaptBody (simW simT : Bool) {σ₀ σ₁ σ₂ : Type} (pre₀ : OracleComp ESpec σ₀)
    (pre₁ : σ₀ → OracleComp ESpec (Bool ⊕ (σ₁ × (Fin L.dataDim → K))))
    (mid : σ₁ → Commitment → OracleComp ESpec (Bool ⊕ (σ₂ × Commitment × Claim)))
    (post : σ₂ → Option Compile.Proof → OracleComp ESpec Bool) : StateT EState ProbComp Bool := do
  let st₀ ← runE simW simT pre₀
  let r ← liftS (liftSim (sampleWords L.maskDim))
  let e ← runE simW simT (pre₁ st₀)
  match e with
  | .inl b => pure b
  | .inr (st₁, D) => do
    let p ← liftS ((hybPcs simW simT).commit L.n (L.table D r).toArray)
    let e' ← runE simW simT (mid st₁ p.2)
    match e' with
    | .inl b => pure b
    | .inr (st₂, c, claim) => do
      let o ← liftS (simOpen p.1 c claim)
      runE simW simT (post st₂ o)

/-- **The adaptive experiment of one table of layout `L`** in the world `simW, simT`, from the empty state. -/
def adaptExp (simW simT : Bool) {σ₀ σ₁ σ₂ : Type} (pre₀ : OracleComp ESpec σ₀)
    (pre₁ : σ₀ → OracleComp ESpec (Bool ⊕ (σ₁ × (Fin L.dataDim → K))))
    (mid : σ₁ → Commitment → OracleComp ESpec (Bool ⊕ (σ₂ × Commitment × Claim)))
    (post : σ₂ → Option Compile.Proof → OracleComp ESpec Bool) : ProbComp Bool :=
  (adaptBody L simW simT pre₀ pre₁ mid post).run' (simS₀, none)

open Classical in
/-- **A bad opening** of the tested table: the claim's commitment not the tested one, its value not the table's at
its point, or its point not `good`. -/
def BadOpen (good : List E → Prop) (table : Array K) (com c : Commitment) (claim : Claim) : Bool :=
  decide (c ≠ com ∨ claim.value ≠ tableEval table claim.point ∨ ¬ good claim.point)

/-- **The bad opening's event**: the experiment run to the tested opening, `true` if it is bad. -/
def flagExp (good : List E → Prop) (simW simT : Bool) {σ₀ σ₁ σ₂ : Type} (pre₀ : OracleComp ESpec σ₀)
    (pre₁ : σ₀ → OracleComp ESpec (Bool ⊕ (σ₁ × (Fin L.dataDim → K))))
    (mid : σ₁ → Commitment → OracleComp ESpec (Bool ⊕ (σ₂ × Commitment × Claim))) : ProbComp Bool :=
  (do
    let st₀ ← runE simW simT pre₀
    let r ← liftS (liftSim (sampleWords L.maskDim))
    let e ← runE simW simT (pre₁ st₀)
    match e with
    | .inl _ => pure false
    | .inr (st₁, D) => do
      let table := (L.table D r).toArray
      let p ← liftS ((hybPcs simW simT).commit L.n table)
      let e' ← runE simW simT (mid st₁ p.2)
      match e' with
      | .inl _ => pure false
      | .inr (_, c, claim) => pure (BadOpen good table p.2 c claim)).run' (simS₀, none)

/-- **The environment's cost**: a call of `π` or `π⁻¹` one, a coin nothing, a call of the other PCS `qo`. -/
def eCost (qo : ℕ) : ESpec.Domain → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => qo

/-- **Commitments of another table of the tested size** (excluded: they would be simulated in the tested world). -/
def sameSizeCost (L : V5zCore.Layout) : ESpec.Domain → ℕ
  | .inr (.commit μ _) => if μ = L.n then 1 else 0
  | _ => 0

/-- **The single-table statement** (Theorems 1 and 5 with the claim point chosen after the commitment, in the
world of the hybrids): the worlds `f₀`, `f₁` (`simW, simT`), for environments of `Q₀ + Q₁ + Q₂ + Q₃ ≤ Q` calls
(`eCost qo`) committing no other table of the tested size, within `ε Q` plus the probability of a bad opening in
world `f₀`. -/
def AdaptiveSim (good : List E → Prop) (f₀ f₁ : Bool × Bool) (qo : ℕ) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₀ σ₁ σ₂ : Type} (pre₀ : OracleComp ESpec σ₀)
    (pre₁ : σ₀ → OracleComp ESpec (Bool ⊕ (σ₁ × (Fin L.dataDim → K))))
    (mid : σ₁ → Commitment → OracleComp ESpec (Bool ⊕ (σ₂ × Commitment × Claim)))
    (post : σ₂ → Option Compile.Proof → OracleComp ESpec Bool) (Q₀ Q₁ Q₂ Q₃ Q : ℕ),
    Q₀ + Q₁ + Q₂ + Q₃ ≤ Q →
    QueryCostAtMost pre₀ (eCost qo) Q₀ → (∀ s, QueryCostAtMost (pre₁ s) (eCost qo) Q₁) →
    (∀ s c, QueryCostAtMost (mid s c) (eCost qo) Q₂) → (∀ s o, QueryCostAtMost (post s o) (eCost qo) Q₃) →
    QueryCostAtMost pre₀ (sameSizeCost L) 0 → (∀ s, QueryCostAtMost (pre₁ s) (sameSizeCost L) 0) →
    (∀ s c, QueryCostAtMost (mid s c) (sameSizeCost L) 0) → (∀ s o, QueryCostAtMost (post s o) (sameSizeCost L) 0) →
    Within (adaptExp L f₀.1 f₀.2 pre₀ pre₁ mid post) (adaptExp L f₁.1 f₁.2 pre₀ pre₁ mid post)
      (ε Q + Pr{let b ← flagExp L good f₀.1 f₀.2 pre₀ pre₁ mid}[b = true])

/-! ### The world's lemmas -/

theorem liftS_pure {α : Type} (a : α) : liftS (pure a : StateT SimState ProbComp α) = pure a := by
  funext s
  show (fun p ↦ (p.1, (p.2, s.2))) <$> (pure (a, s.1) : ProbComp _) = pure (a, s)
  simp

theorem liftS_bind {α β : Type} (x : StateT SimState ProbComp α) (f : α → StateT SimState ProbComp β) :
    liftS (x >>= f) = liftS x >>= fun a ↦ liftS (f a) := by
  funext s
  show (fun p ↦ (p.1, (p.2, s.2))) <$> (x >>= f).run s.1 = (liftS x >>= fun a ↦ liftS (f a)).run s
  rw [StateT.run_bind, StateT.run_bind, map_bind]
  show _ = ((fun p ↦ (p.1, (p.2, s.2))) <$> x.run s.1) >>= _
  rw [bind_map_left]
  rfl

/-- `liftS` as a monad morphism. -/
def liftSHom : MH (StateT SimState ProbComp) (StateT EState ProbComp) where
  app := liftS
  app_pure := liftS_pure
  app_bind := liftS_bind

theorem liftS_run' {α : Type} (x : StateT SimState ProbComp α) (s : SimState) (h : Option Hd5) :
    (liftS x).run' (s, h) = x.run' s := by
  show Prod.fst <$> ((fun p ↦ (p.1, (p.2, h))) <$> x.run s) = Prod.fst <$> x.run s
  rw [Functor.map_map]

/-- **A computation of the model, embedded and run in the world**, is the simulator's run of it. -/
theorem runE_liftE (simW simT : Bool) {α : Type} (X : OracleComp RandomPermutationOracles α) :
    runE simW simT (liftE X) = liftS (liftSim X) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp only [runE, liftE, liftSim, simulateQ_pure, liftS_pure]
  | query_bind t k ih =>
    simp only [runE, liftE, liftSim] at ih ⊢
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, ih,
      liftS_bind, embedImpl]
    rfl

end

end V5z.StepWT
