-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`/`StepT`): the adaptive single-table statement both steps reduce to, in the simulator's
-- world (`progOracle`, `simCommit`, `simOpen` of `ZK5End.Defs`); the real side is `PlainZkTable`'s adaptive
-- experiment (`adaptOpenExp`, `formal/PlainZkTable/PlainZkTable/AdaptGame.lean`).
import ZK5End.StepWTW2
import PlainZkTable.AdaptRepRun

/-!
# One table, opened adaptively, in the simulator's world: `AdaptOne`

**The experiment** (`adaptOne L simX D mid post E₀`), run in the simulator's world (`progOracle`) from the
permutation's edges `E₀` and no programmed edge: the mask uniform (`sampleWords L.maskDim`); the table
`L.table D r` committed (`oneCommit`: the plain simulator's `simCommit` with the table's own out-of-domain answer if
`simX`, WHIR's `commitmentWith` otherwise, as `hybPcs` commits a table of the tested size); the environment's `mid`
on the commitment (a verdict, or its state and a commitment and claim, **chosen after the commitment**); the claim
opened by the world (`simOpen`); `post` on the opening. `mid` and `post` are computations of the model, of the
shapes of `PlainZkTable.adaptOpenExp` (its opening form `claimOp`).

**The bad opening** (`flagOne`): the run to the opening in the real world (`simX = false`), `true` if the claim is
bad (`BadOpen`: its commitment not the table's, its value not the table's, its point not `good`) or its point has
more than `L.n` coordinates (cut off, so the real opening is `bclaimOp`'s).

**`AdaptOne L good ε Qpre`**: for every `E₀` of at most `Qpre` edges, all data `D` and every environment of at most
`Q` calls (`mid` and `post`), the two worlds are `Within` `ε (Q + Qpre)` plus the bad opening's probability.
`StepT` (`AdaptiveSimT`, `StepWTT.lean`) and `StepW` (`AdaptiveSimW2`, `StepWTW2.lean`) reduce to it at `tLayout`
and `wLayout`: the run before the tested table's commitment fixes `E₀` (its edges) and `D`, the rest of the run is
`mid` and `post`.

**`adaptOne_false_eq`**: in the real world the experiment **is** `adaptOpenExp L (claimOp L) D mid post E₀` (with
no programmed edge the simulator's oracle is the lazily sampled permutation, `run_simulateQ_progOracle`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-- **The tested table's commitment** in the world `simX`: the plain simulator's (`simCommit`, the table's own
out-of-domain answer) if `simX`, WHIR's (`commitmentWith`, the real handle) otherwise; `hybPcs`'s commitment of a
table of the tested size (`hybPcs_commit_W`, `hybPcs_commit_T`). -/
def oneCommit (simX : Bool) (table : Array K) : StateT SimState ProbComp (Hd5 × Commitment) :=
  if simX = true then simCommit L.n fun z ↦ pure (tableEval table z)
  else do
    let (tree, c) ← commitmentWith simPerm L.n table
    return (.real tree table, c)

/-- **The adaptive experiment's run** of one table of layout `L` in the world `simX`: the mask uniform, the table
committed (`oneCommit`), `mid` on the commitment (a verdict, or its state, a commitment and a claim), the claim opened
(`simOpen`), `post` on the opening. -/
def adaptOneBody (simX : Bool) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    StateT SimState ProbComp Bool := do
  let r ← liftSim (sampleWords L.maskDim)
  let p ← oneCommit L simX (L.table D r).toArray
  let e ← liftSim (mid p.2)
  match e with
  | .inl b => pure b
  | .inr (st, c, claim) => do
    let o ← simOpen p.1 c claim
    liftSim (post st o)

/-- **The adaptive experiment of one table** in the world `simX`, from the permutation's edges `E₀` and no
programmed edge. -/
def adaptOne (simX : Bool) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : Edges) : ProbComp Bool :=
  (adaptOneBody L simX D mid post).run' (E₀, [])

/-- **A bad or long claim**: `BadOpen`, or a point of more than `L.n` coordinates. -/
def BadOne (good : List E → Prop) (table : Array K) (com c : Commitment) (claim : Claim) : Bool :=
  BadOpen good table com c claim || decide (L.n < claim.point.length)

/-- **The bad opening's event** of `adaptOne`: the real world's run to the opening, `true` if the claim is bad or
long (`BadOne`). -/
def flagOne (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (E₀ : Edges) :
    ProbComp Bool :=
  (do
    let r ← liftSim (sampleWords L.maskDim)
    let table := (L.table D r).toArray
    let p ← oneCommit L false table
    let e ← liftSim (mid p.2)
    match e with
    | .inl _ => pure false
    | .inr (_, c, claim) => pure (BadOne L good table p.2 c claim)).run' (E₀, [])

/-- **The adaptive single-table statement** (Theorems 1 and 5 with the claim chosen after the commitment, in the
simulator's world): from any `E₀` of at most `Qpre` edges, for all data `D` and every environment whose `mid` makes
at most `Q₁` and `post` at most `Q₂` calls of `π`, `π⁻¹` (`Q₁ + Q₂ ≤ Q`), the real and the simulated worlds are
within `ε (Q + Qpre)` plus the probability of a bad or long claim (`flagOne`). -/
def AdaptOne (good : List E → Prop) (ε : ℕ → ℝ≥0∞) (Qpre : ℕ) : Prop :=
  ∀ {σ : Type} (E₀ : Edges) (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Q₁ Q₂ Q : ℕ),
    E₀.length ≤ Qpre → Q₁ + Q₂ ≤ Q →
    (∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁) →
    (∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) →
    Within (adaptOne L false D mid post E₀) (adaptOne L true D mid post E₀)
      (ε (Q + Qpre) + Pr{let b ← flagOne L good D mid E₀}[b = true])

/-! ### `hybPcs` at the tested sizes -/

/-- `hybPcs`'s commitment of a table of `W`'s size is `oneCommit wLayout simW`. -/
theorem hybPcs_commit_oneW (simW simT : Bool) (t : Array K) :
    (hybPcs simW simT).commit wLayout.n t = oneCommit wLayout simW t := by
  cases simW <;> cases simT <;> simp [hybPcs, oneCommit, V5zCore.wLayout_n, V5zCore.tLayout_n]

/-- `hybPcs`'s commitment of a table of `T`'s size is `oneCommit tLayout simT`. -/
theorem hybPcs_commit_oneT (simW simT : Bool) (t : Array K) :
    (hybPcs simW simT).commit tLayout.n t = oneCommit tLayout simT t := by
  cases simW <;> cases simT <;> simp [hybPcs, oneCommit, V5zCore.wLayout_n, V5zCore.tLayout_n]

/-! ### The real world is `PlainZkTable`'s adaptive experiment -/

/-- With no programmed edge, a model computation's run in the simulator's world is its run against the lazily
sampled permutation. -/
theorem run'_progOracle_nil {α : Type} (X : OracleComp RandomPermutationOracles α) (E : Edges) :
    (simulateQ progOracle X).run' (E, []) = (simulateQ lazyRandomPermutationOracles X).run' E := by
  show Prod.fst <$> (simulateQ progOracle X).run (E, []) = _
  rw [run_simulateQ_progOracle, Functor.map_map]
  rfl

/-- **The real world is `PlainZkTable`'s adaptive experiment** (the claim opened as given, `claimOp`). -/
theorem adaptOne_false_eq {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : Edges) :
    adaptOne L false D mid post E₀ = PlainZkTable.adaptOpenExp L (PlainZkTable.claimOp L) D mid post E₀ := by
  unfold adaptOne PlainZkTable.adaptOpenExp
  rw [← run'_progOracle_nil]
  congr 1
  unfold adaptOneBody oneCommit
  simp only [Bool.false_eq_true, ite_false, liftSim, simulateQ_bind, bind_assoc]
  rw [show L.sampleMask = sampleWords L.maskDim from rfl]
  refine bind_congr fun r ↦ ?_
  rw [show simulateQ progOracle (commitmentWith queryPermutation L.n (L.table D r).toArray) =
    commitmentWith simPerm L.n (L.table D r).toArray from commitmentWith_hom (simHom progOracle) _ _ _]
  refine bind_congr fun ⟨tree, com⟩ ↦ ?_
  simp only [pure_bind]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩
  · simp
  · simp only [simulateQ_bind]
    show (simOpen (Hd5.real tree (L.table D r).toArray) c claim >>= _) =
      (simulateQ progOracle (proveClaimWith queryPermutation nonceFuel tree (L.table D r).toArray c claim) >>= _)
    rw [show simulateQ progOracle (proveClaimWith queryPermutation nonceFuel tree (L.table D r).toArray c claim) =
      proveClaimWith simPerm nonceFuel tree (L.table D r).toArray c claim from
        proveClaimWith_hom (simHom progOracle) queryPermutation _ _ _ _ _]
    rfl

end

end V5z.StepWT

/-- info: 'V5z.StepWT.adaptOne_false_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.adaptOne_false_eq
