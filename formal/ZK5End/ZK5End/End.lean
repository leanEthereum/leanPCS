-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P): the hybrid chain of `docs/membership/V5Z.md` §4, as
-- `formal/EndToEnd/ZK`'s for the current protocol (real → hybrid → simulator), over plain WHIR.
import ZK5End.Defs

/-!
# v5z is zero knowledge over plain WHIR: the hybrid chain

`V5z.zeroKnowledge_plain`: v5z run with the deployed plain WHIR openings (`realPcs`, mumbai's prover) on the masked
layouts is statistically zero knowledge (honest verifier, random-permutation model, the permutation programmable)
for the simulator `simulator5` and its oracle `progOracle`, **with no `PcsZeroKnowledge` hypothesis**: the PCS is
the deployed one, and its hiding comes from the layouts (Theorems 1 and 5).

The chain, each step a named statement about the concrete experiments of `ZK5End.Defs`:

  `realExperiment5  ≈[StepT]  hyb5 false true  ≈[StepW]  hyb5 true true  ≈[StepReveal]  simulator5`

(`T` first: in `StepT` `W` is real, so the environment programs nothing; in `StepW` `T`'s simulated opening
programs its leaves only after `W`'s opening.)

* **`StepW ε`**: `W`'s commitment and opening replaced by the plain simulator's (Merkle hybrid root, the table's own
  answer; at the opening a table of `W`'s layout with the claim's value and that answer, its mask uniform on the
  answer's fibre, the prover's opened leaves programmed after it): Theorem 1 (`V5zCore.Theorem1`, WP-I's `PlainZkTable.theorem1`) **with the
  claim point chosen after the commitment** (the point `embedPoint (c₀, p(s), c₂₃)` depends on `W`'s root through
  `α`, `T` and `s`), the rest of the proof (`T`, the values, the index) run by the reduction with the witness. Its
  bound: `2 · merkleTerm wLayout … + εc Q ≤ 2^-1040 + (Q + Qp) 2^-1062 + εc Q` (`PlainZkTable.two_merkleTerm_le`),
  `εc` the coupling's bad coins: WP-E's deployed `wLayout.BadBound 1 nq p (9/2^128)` (`MaskBad`), given (N2) at the
  claim point, which fails only for `s ∈ K` (`MaskBad.card_claimPoints_bad`, `2^-128`).
* **`StepT ε`**: the same for `T` (Theorem 5, `2^28`; `tLayout.BadBound 1 nq p (9/2^128)`).
* **`StepReveal ε`**: with both tables simulated, the revealed scalars (the two answers and `X, C, Y, V`) replaced by
  uniform ones: `X, C, Y, V` uniform off the padding rows' bad set (`Zk5Reveal.revealedUniform5`,
  `|K|^11/|K|^padRows`) and `s ∈ K` (`2^-128`), the answers uniform by the masks (Theorems 1 and 5's (V1)); the
  Fiat–Shamir term (WP-O's `Zk5FS`) makes the challenges computed on uniform scalars as good as independent ones (the
  adaptivity argument of `formal/EndToEnd/ZK/PcsTrace.lean`).

**`zeroKnowledge_plain_of_steps`** is the chain: `ζ Q = εW Q + εT Q + εr Q`, the one every end theorem uses.
**`zeroKnowledge_plain`** (superseded) states it at the deployed sizes with per-step bounds the steps were first
expected to meet (`εMerkle`, `εBad`, `εSinK`, `εRevealBad`, a free Fiat–Shamir term `εfs`, the openings' own calls
`QpW`, `QpT` as parameters), under the three steps as hypotheses; the proved steps meet other bounds, and nothing uses
it.

**The steps are proved**: `StepReveal` (`V5z.End.stepReveal`), `StepT` (`V5z.Assemble.stepT_final`,
`V5z.StepWT.stepT_tight`) and `StepW` (`V5z.StepWT.GlueW.stepW_final`, `stepW_tight`), given the evaluated
`C5.WiringCheck5` (`lake exe membership-v5z-wiring-check`). The end theorem is `V5z.End.zeroKnowledge_plainWhir`
(`formal/V5z`): within `(Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123` for `Q ≤ 2^64` (`V5z.End.zkBound_le'`),
about `2^-89 + Q · 2^-119`. Its scope: one proof, the distinguisher's queries after it, the statement and witness
fixed before `π`; the prover's coins uniform (the Rust's come from ChaCha12, so deployed zero knowledge is
computational). The route through `StartBoundW`, `ProverStartT`, `RestCostT`, `RestIdealT` and `GoodTHBoundW`
(`stepW_closed'`, `stepW_closed''`, `stepW_of_rest`) is superseded by `stepW_final` and kept building
([`ZK5End/README.md`](../README.md)).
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

/-! ### At the deployed sizes -/

/-- **The Merkle hybrid's term** of one opening in numbers (`PlainZkTable.two_merkleTerm_le`, at most `2^23`
leaves): `2^-1040 + (Q + Qp) · 2^-1062`, `Qp` the opening's own permutation calls. -/
def εMerkle (Qp Q : ℕ) : ℝ≥0∞ := (2 ^ 1040)⁻¹ + ((Q + Qp : ℕ) : ℝ≥0∞) * (2 ^ 1062)⁻¹

/-- **One opening's bad coins** (WP-E, `MaskBad`): the deployed `BadBound 1 nq p (9/2^128)` of `W`'s and of `T`'s
layout, about `2^-124.8`. -/
def εBad : ℝ≥0∞ := 9 / 2 ^ 128

/-- **`s ∈ K`**, where (N2) at the claim points and the revealed values' map fail: `|K|/|E| = 2^-128`
(`MaskBad.card_claimPoints_bad`). Charged once in each step. -/
def εSinK : ℝ≥0∞ := (2 ^ 128)⁻¹

/-- **The padding rows' bad set** (`Zk5Reveal.revealedUniform5`, `|K| = 2^64`): `|K|^11 / |K|^padRows`. -/
def εRevealBad : ℝ≥0∞ := (2 ^ 64) ^ 11 / (2 ^ 64) ^ padRows

/-- **Superseded** (nothing uses it; the end theorem is `V5z.End.zeroKnowledge_plainWhir`, from
`zeroKnowledge_plain_of_steps` with the proved steps). **v5z is statistically zero knowledge over plain WHIR**
(`docs/membership/V5Z.md` §4, `docs/LEAN_V5Z_PLAN.md` §2(e)), at the deployed sizes: the deployed prover (`realPcs`, mumbai's plain WHIR, on the masked layouts) against
`simulator5` with its programmed oracle `progOracle`, within

  `ζ Q = [εMerkle QpW Q + εBad + εSinK] + [εMerkle QpT Q + εBad + εSinK] + [εRevealBad + εSinK + εfs Q]`

(about `2^-123.8 + 3 · 2^-128 + (Q + Qp) 2^-1061 + εfs Q`), `εfs` the Fiat–Shamir phase's term (WP-O), `QpW`, `QpT`
the openings' own permutation calls; under the three steps at those bounds. No `PcsZeroKnowledge` hypothesis. -/
theorem zeroKnowledge_plain {QpW QpT : ℕ} {εfs : ℕ → ℝ≥0∞}
    (hW : StepW fun Q ↦ εMerkle QpW Q + εBad + εSinK) (hT : StepT fun Q ↦ εMerkle QpT Q + εBad + εSinK)
    (hR : StepReveal fun Q ↦ εRevealBad + εSinK + εfs Q) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ (εMerkle QpW Q + εBad + εSinK) + (εMerkle QpT Q + εBad + εSinK) + (εRevealBad + εSinK + εfs Q)) :=
  zeroKnowledge_plain_of_steps hW hT hR

end

end V5z
