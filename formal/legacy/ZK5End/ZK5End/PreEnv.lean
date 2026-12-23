-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the environments of `StepT` and `StepW` (`ZK5End.StepWTT`, `ZK5End.StepWTW2`) behind a pre-proof
-- phase, and the bad openings' statements there.
import ZK5End.PreDefs
import ZK5End.StepWTCost

/-!
# The environments behind a pre-proof phase

`AdaptiveSimT` and `AdaptiveSimW2` quantify over **every** environment `pre₀ … post`, from the empty state, its first
part `pre₀` any computation of the model. So the pre-proof phase goes into `pre₀`: `preTP₀ A` (`preWP₀ A`) runs `A`,
then the environment's own `pre₀`; the later parts carry the phase's output `x = (st, stmt, w)` in their states (the
`P` environments below: each part the environment's at `x.2.1`, `x.2.2`, `D x.1`, its state paired with `x`). The
relation is checked at the first part returning a verdict (`preTP₂`, `preWP₁`): `false` outside it.

* `T`'s environment: `preTP₀ A`, `preTP₁`, `preTP₂ D`, `midTP₁ D`, `midTP₂ D`, `postTP D`;
* `W`'s environment: `preWP₀ A`, `preWP₁`, `midWP₁ D`, `midWP₂ D`, `postWP₁ D`, `postWP₂ D`;
* the bad openings: `flagTP good A D` (`T`'s, in the world `false, false`), `flagWP good A D` (`W`'s, in the world
  `false, true`), and their bounds **`FlagTPre good δ`**, **`FlagW2Pre good δ`**: at most `δ Qpre Q` for every
  pre-proof phase of at most `Qpre` calls and post-proof phase of at most `Q`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable {σ : Type}

/-- The pre-proof phase's output: its state, a statement, a witness. -/
abbrev PX (σ : Type) : Type := σ × Statement × Secret

/-! ### `T`'s environment -/

/-- **`pre₀`**: the pre-proof phase, then the padding rows' coins and `W`'s mask (`preT₀`). -/
def preTP₀ (A : PreAdv5 σ) :
    OracleComp RandomPermutationOracles (PX σ × ((Fin padRows → K × K × K) × (Fin wLayout.maskDim → K))) := do
  let x ← A
  let p ← preT₀
  return (x, p)

/-- **`pre₁`**: `preT₁` at the phase's witness. -/
def preTP₁ (y : PX σ × ((Fin padRows → K × K × K) × (Fin wLayout.maskDim → K))) :
    OracleComp RandomPermutationOracles ((PX σ × StT) × Array K) :=
  (fun q ↦ ((y.1, q.1), q.2)) <$> preT₁ y.1.2.2 y.2

open Classical in
/-- **`pre₂`**: `false` outside the relation; `preT₂` at the phase's statement and `D st` otherwise. -/
def preTP₂ (D : σ → Distinguisher5) (y : PX σ × StT) (c : Commitment) :
    OracleComp RandomPermutationOracles (Bool ⊕ ((PX σ × (StT × Commitment × PreT)) × MaskKer.TData)) :=
  if Relation y.1.2.1 y.1.2.2 then Sum.map id (fun q ↦ ((y.1, q.1), q.2)) <$> preT₂ y.1.2.1 (D y.1.1) y.2 c
  else pure (.inl false)

/-- **`mid₁`**: `midT₁`. -/
def midTP₁ (D : σ → Distinguisher5) (y : PX σ × (StT × Commitment × PreT)) (c : Commitment) :
    OracleComp RandomPermutationOracles
      (Bool ⊕ ((PX σ × (StT × V5zCore.ReductionProof5 × Reduced)) × Commitment × Claim)) :=
  Sum.map id (fun q ↦ ((y.1, q.1), q.2)) <$> midT₁ y.1.2.1 (D y.1.1) y.2 c

/-- **`mid₂`**: `midT₂`. -/
def midTP₂ (D : σ → Distinguisher5) (y : PX σ × (StT × V5zCore.ReductionProof5 × Reduced))
    (o : Option Compile.Proof) :
    OracleComp RandomPermutationOracles
      (Bool ⊕ ((PX σ × (V5zCore.ReductionProof5 × Compile.Proof × Compile.Proof)) × Commitment × Claim)) :=
  Sum.map id (fun q ↦ ((y.1, q.1), q.2)) <$> midT₂ (D y.1.1) y.2 o

/-- **`post`**: `postT`. -/
def postTP (D : σ → Distinguisher5) (y : PX σ × (V5zCore.ReductionProof5 × Compile.Proof × Compile.Proof))
    (o : Option Compile.Proof) : OracleComp RandomPermutationOracles Bool :=
  postT (D y.1.1) y.2 o

/-- **`T`'s bad opening behind the pre-proof phase**, in the real world. -/
def flagTP (good : List E → Prop) (A : PreAdv5 σ) (D : σ → Distinguisher5) : ProbComp Bool :=
  flagExpT good false false (preTP₀ A) preTP₁ (preTP₂ D) (midTP₁ D) (midTP₂ D)

/-- **`T`'s opening is bad with probability at most `δ Qpre Q`** behind every pre-proof phase of at most `Qpre`
calls, the post-proof phase of at most `Q` (called where the prover stops). -/
def FlagTPre (good : List E → Prop) (δ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ : Type} (A : PreAdv5 σ) (D : σ → Distinguisher5) (Qpre Q : ℕ),
    QueryCostAtMost A permutationCallCost Qpre → (∀ st proof, QueryCostAtMost (D st proof) permutationCallCost Q) →
    Pr{let b ← flagTP good A D}[b = true] ≤ δ Qpre Q

/-! ### `W`'s environment -/

/-- **`pre₀`**: the pre-proof phase, then the padding rows' coins (`preW₀`). -/
def preWP₀ (A : PreAdv5 σ) : OracleComp RandomPermutationOracles (PX σ × (Fin padRows → K × K × K)) := do
  let x ← A
  let p ← preW₀
  return (x, p)

open Classical in
/-- **`pre₁`**: `false` outside the relation; `preW₁` at the phase's witness otherwise. -/
def preWP₁ (y : PX σ × (Fin padRows → K × K × K)) :
    OracleComp RandomPermutationOracles (Bool ⊕ ((PX σ × StW) × (Fin wLayout.dataDim → K))) :=
  if Relation y.1.2.1 y.1.2.2 then Sum.map id (fun q ↦ ((y.1, q.1), q.2)) <$> preW₁ y.1.2.2 y.2
  else pure (.inl false)

/-- **`mid₁`**: `midW₁`. -/
def midWP₁ (D : σ → Distinguisher5) (y : PX σ × StW) (c : Commitment) :
    OracleComp RandomPermutationOracles (Bool ⊕ ((PX σ × (StW × Commitment × PreT)) × Array K)) :=
  Sum.map id (fun q ↦ ((y.1, q.1), q.2)) <$> midW₁ y.1.2.1 (D y.1.1) y.2 c

/-- **`mid₂`**: `midW₂`. -/
def midWP₂ (D : σ → Distinguisher5) (y : PX σ × (StW × Commitment × PreT)) (c : Commitment) :
    OracleComp RandomPermutationOracles
      (Bool ⊕ ((PX σ × (StW × V5zCore.ReductionProof5 × Reduced)) × Commitment × Claim)) :=
  Sum.map id (fun q ↦ ((y.1, q.1), q.2)) <$> midW₂ y.1.2.1 (D y.1.1) y.2 c

/-- **`post₁`**: `postW₁`. -/
def postWP₁ (D : σ → Distinguisher5) (y : PX σ × (StW × V5zCore.ReductionProof5 × Reduced))
    (o : Option Compile.Proof) :
    OracleComp RandomPermutationOracles
      (Bool ⊕ ((PX σ × (V5zCore.ReductionProof5 × Compile.Proof × Compile.Proof)) × Commitment × Claim)) :=
  Sum.map id (fun q ↦ ((y.1, q.1), q.2)) <$> postW₁ (D y.1.1) y.2 o

/-- **`post₂`**: `postT`. -/
def postWP₂ (D : σ → Distinguisher5) (y : PX σ × (V5zCore.ReductionProof5 × Compile.Proof × Compile.Proof))
    (o : Option Compile.Proof) : OracleComp RandomPermutationOracles Bool :=
  postT (D y.1.1) y.2 o

/-- **`W`'s bad opening behind the pre-proof phase**, in the world `false, true`. -/
def flagWP (good : List E → Prop) (A : PreAdv5 σ) (D : σ → Distinguisher5) : ProbComp Bool :=
  flagExpW2 good false true (preWP₀ A) preWP₁ (midWP₁ D) (midWP₂ D)

/-- **`W`'s opening is bad with probability at most `δ Qpre Q`** behind every pre-proof phase of at most `Qpre`
calls, the post-proof phase of at most `Q` (called where the prover stops). -/
def FlagW2Pre (good : List E → Prop) (δ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ : Type} (A : PreAdv5 σ) (D : σ → Distinguisher5) (Qpre Q : ℕ),
    QueryCostAtMost A permutationCallCost Qpre → (∀ st proof, QueryCostAtMost (D st proof) permutationCallCost Q) →
    Pr{let b ← flagWP good A D}[b = true] ≤ δ Qpre Q

/-! ### `W`'s environment carrying `T`'s bad opening (for the flags' bounds)

`midWF₁` is `midWP₁` keeping `T`'s table in its state; `midWF₂` is `midWP₂` with `W`'s claim's commitment replaced
by `bumpC wCom` (`≠ wCom`, so the claim is bad) where `T`'s claim is bad (`BadOne tLayout goodT'` at `T`'s table,
the world's `T` commitment and `T`'s claim clamped to `28` coordinates). So `flagWF` (`flagExpW2` of this environment)
is raised where `W`'s claim or `T`'s is bad. -/

/-- A commitment other than `c`: its answer moved by one. -/
def bumpC (c : Commitment) : Commitment := ⟨c.root, c.ood + 1⟩

theorem bumpC_ne (c : Commitment) : bumpC c ≠ c := by
  intro h
  have h' : c.ood + 1 = c.ood := congrArg Commitment.ood h
  have : (1 : E) = 0 := by
    calc (1 : E) = c.ood + 1 - c.ood := by ring
      _ = 0 := by rw [h', sub_self]
  exact one_ne_zero this

/-- **`mid₁`, `T`'s table kept**: `midW₁`, its state carrying `T`'s table. -/
def midWF₁ (D : σ → Distinguisher5) (y : PX σ × StW) (c : Commitment) :
    OracleComp RandomPermutationOracles
      (Bool ⊕ ((PX σ × ((StW × Commitment × PreT) × Array K)) × Array K)) :=
  Sum.map id (fun q ↦ ((y.1, (q.1, q.2)), q.2)) <$> midW₁ y.1.2.1 (D y.1.1) y.2 c

/-- **`mid₂`, `T`'s bad claim carried into `W`'s**: `midW₂`; where `T`'s claim is bad (at `T`'s table, the world's
commitment `c` of `T`), `W`'s claim's commitment `bumpC wCom`. -/
def midWF₂ (goodT' : List E → Prop) (D : σ → Distinguisher5) (y : PX σ × ((StW × Commitment × PreT) × Array K))
    (c : Commitment) :
    OracleComp RandomPermutationOracles
      (Bool ⊕ ((PX σ × (StW × V5zCore.ReductionProof5 × Reduced)) × Commitment × Claim)) :=
  (fun e ↦ match e with
    | .inl b => .inl b
    | .inr (q, cW, clW) =>
      .inr ((y.1, q),
        (if BadOne tLayout goodT' y.2.2 c q.2.2.commitments.table (clampN 28 q.2.2.claims.copy) = true
          then bumpC y.2.1.2.1 else cW), clW)) <$>
    midW₂ y.1.2.1 (D y.1.1) y.2.1 c

/-- **`W`'s or `T`'s bad opening behind the pre-proof phase**, in the world `simW, true`. -/
def flagWF (goodW' goodT' : List E → Prop) (simW : Bool) (A : PreAdv5 σ) (D : σ → Distinguisher5) : ProbComp Bool :=
  flagExpW2 goodW' simW true (preWP₀ A) preWP₁ (midWF₁ D) (midWF₂ goodT' D)

end

end V5z.StepWT
