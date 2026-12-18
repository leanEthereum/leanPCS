-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P): the hybrid chain of `docs/membership/V5Z.md` §4, as
-- `formal/EndToEnd/ZK`'s for the current protocol (real → hybrid → simulator), over plain WHIR.
import ZK5End.Defs

/-!
# v5z is zero knowledge over plain WHIR: the hybrid chain

The chain of `docs/membership/V5Z.md` §4 over the concrete experiments of `ZK5End.Defs`, for the deployed prover
(`realPcs`, mumbai's plain WHIR on the masked layouts) against `simulator5` and its programmed oracle `progOracle`:

  `realExperiment5  ≈[StepT]  hyb5 false true  ≈[StepW]  hyb5 true true  ≈[StepReveal]  simulator5`

* **`StepT ε`**: `T`'s commitment and opening replaced by the plain simulator's (`simCommit`, `simOpen`): Theorem 5
  with the claim point chosen after the commitment, the rest of the proof run by the reduction with the witness.
  `T` first: `W` is real there, so the environment programs nothing.
* **`StepW ε`**: the same for `W` (Theorem 1), `T` already simulated; `T`'s simulated opening programs its leaves only
  after `W`'s opening.
* **`StepReveal ε`**: with both tables simulated, the revealed scalars (the two out-of-domain answers and
  `X, C, Y, V`) replaced by uniform ones.

**`zeroKnowledge_plain_of_steps`** is the chain, `ζ Q = εW Q + εT Q + εr Q`. The steps are proved
(`V5z.End.stepReveal`; `V5z.Assemble.stepT_final`, `V5z.StepWT.stepT_tight`; `V5z.StepWT.GlueW.stepW_final`,
`stepW_tight`) given the evaluated `C5.WiringCheck5`; the end theorem is `V5z.End.zeroKnowledge_plainWhir`
(`formal/V5z`, [`ZK5End/README.md`](../README.md)).
-/

namespace V5z

open LeanVM.Parameters PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open scoped ENNReal

noncomputable section

/-- Two experiments' verdicts within `ε`, both ways. -/
def Within (A B : ProbComp Bool) (ε : ℝ≥0∞) : Prop :=
  Pr{let b ← A}[b = true] ≤ Pr{let b ← B}[b = true] + ε ∧ Pr{let b ← B}[b = true] ≤ Pr{let b ← A}[b = true] + ε

theorem Within.trans {A B C : ProbComp Bool} {ε δ : ℝ≥0∞} (h₁ : Within A B ε) (h₂ : Within B C δ) :
    Within A C (ε + δ) := by
  refine ⟨h₁.1.trans ?_, h₂.2.trans ?_⟩
  · calc Pr{let b ← B}[b = true] + ε ≤ Pr{let b ← C}[b = true] + δ + ε := by gcongr; exact h₂.1
      _ = Pr{let b ← C}[b = true] + (ε + δ) := by ring
  · calc Pr{let b ← B}[b = true] + δ ≤ Pr{let b ← A}[b = true] + ε + δ := by gcongr; exact h₁.2
      _ = Pr{let b ← A}[b = true] + (ε + δ) := by ring

/-- A step of the chain, for every statement and witness of the relation and every distinguisher of at most `Q`
calls of `π`, `π⁻¹`. -/
def Step (A B : Statement → Secret → Distinguisher5 → ProbComp Bool) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w →
  ∀ (D : Distinguisher5) (Q : ℕ), (∀ proof, QueryCostAtMost (D proof) permutationCallCost Q) →
    Within (A stmt w D) (B stmt w D) (ε Q)

/-- **`T`'s opening simulated first** (Theorem 5 with the point after the commitment, in v5z; `W` real around it,
so the environment programs nothing). -/
def StepT (ε : ℕ → ℝ≥0∞) : Prop := Step realExperiment5 (hyb5 false true) ε

/-- **`W`'s opening simulated** (Theorem 1 with the point after the commitment, in v5z; `T` simulated around it,
its leaves programmed only after `W`'s opening). -/
def StepW (ε : ℕ → ℝ≥0∞) : Prop := Step (hyb5 false true) (hyb5 true true) ε

/-- **The revealed scalars uniform** (the answers and `X, C, Y, V`; `revealedUniform5`, the masks' (V1), and the
Fiat–Shamir phase): the hybrid with both tables simulated against the simulator. -/
def StepReveal (ε : ℕ → ℝ≥0∞) : Prop :=
  Step (hyb5 true true) (fun stmt _ D ↦ idealExperiment5 simS₀ simulator5 progOracle stmt D) ε

/-- **The hybrid chain**: v5z over plain WHIR is zero knowledge for `simulator5` within `εW + εT + εr`. -/
theorem zeroKnowledge_plain_of_steps {εW εT εr : ℕ → ℝ≥0∞} (hW : StepW εW) (hT : StepT εT) (hR : StepReveal εr) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ εW Q + εT Q + εr Q) := by
  intro stmt w hrel D Q hD
  have h := ((hT stmt w hrel D Q hD).trans (hW stmt w hrel D Q hD)).trans (hR stmt w hrel D Q hD)
  rwa [add_comm (εT Q) (εW Q)] at h

/-- **The padding rows' bad set** (`Zk5Reveal.revealedUniform5`, `|K| = 2^64`): `|K|^11 / |K|^padRows`. -/
def εRevealBad : ℝ≥0∞ := (2 ^ 64) ^ 11 / (2 ^ 64) ^ padRows

end

end V5z
