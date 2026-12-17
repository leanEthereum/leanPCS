-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: v5z's end theorems restated under stable names, with their axiom checks.
import Soundness5
import ZK5End
import Evm5
import Kc5Circuit

/-!
# v5z's end theorems

Each theorem below is a restatement, under a stable name, of the end theorem a v5z library proves; its docstring says
exactly what it assumes. Every one depends on `propext`, `Classical.choice` and `Quot.sound` only (checked below).

* `knowledgeSoundness`, `ksBound_le` (`Soundness5`): knowledge soundness of the deployed membership proof, **no
  hypothesis**, and its error in numbers.
* `zeroKnowledge`, `stepReveal` (`ZK5End`): zero knowledge of the deployed prover over **plain WHIR** (no
  `PcsZeroKnowledge` hypothesis), under the named hypotheses still open (`StepW`, `StepT`, the masks' uniformity).
* `contract_iff_verifier` (`Evm5`): the deployed contract accepts exactly what the verifier accepts.
* `poleCondition`, `rowCount` (`Kc5Circuit`): (P5z) of the deployed circuit, proved from its structure; its
  used rows counted in the kernel.
-/

namespace V5z.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (iidE)
open scoped ENNReal

/-- **v5z's knowledge soundness** (`V5z.knowledgeSoundness`, `formal/Soundness5`), with **no hypothesis**: in the
random-permutation model, for every adversary of at most `Q` calls of `π`, `π⁻¹` (after the setup commits the
deployed index `halfCircuit22.wiringTable5`), the verifier `verifyWith5 … 22` accepts while the computable extractor
`extractor5` finds no witness of the relation with probability at most `Soundness5.ksBound5 Q`. The pole condition
(P5z), `Y³ ∉ K`, the rounds' error and the three WHIR openings' soundness (under leanerVM `mumbai`'s) are proved
inside. -/
theorem knowledgeSoundness : KnowledgeSoundness5 Soundness5.ksBound5 :=
  V5z.knowledgeSoundness

/-- **The knowledge-soundness error in numbers** (`Soundness5.ksBound5_le`): for `Q ≤ 2^64`,
`ksBound5 Q ≤ (Q + 2^22) · 2^-126 + 2^-378` (about 126 bits as `Q/ε`). No hypothesis. -/
theorem ksBound_le (Q : ℕ) (hQ : Q ≤ 2 ^ 64) :
    Soundness5.ksBound5 Q ≤ ((Q + 2 ^ 22 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 126 + (2 : ℝ≥0∞)⁻¹ ^ 378 :=
  Soundness5.ksBound5_le Q hQ

/-- **The revealed scalars' step, proved but for the masks' uniformity** (`V5z.stepReveal_parts` with
`V5z.Values.valuesClose_closed` and `V5z.phaseGood5`): with both tables simulated, the hybrid is within
`εRevealBad + (εW + εT + 2^-128 + εfsSim)` of the simulator, `εfsSim ≤ 2^-160`, given `MaskWUniform GW`,
`MaskTUniform GT` (each table's out-of-domain answer uniform over its masks at the points of `GW`, `GT`) and the
probabilities `εW`, `εT` of uniform points outside `GW`, `GT`. -/
theorem stepReveal {εW εT : ℝ≥0∞} {GW GT : List E → Prop} (hW : MaskWUniform GW) (hT : MaskTUniform GT)
    (hGW : Pr{let z ← iidE (circuit5.cellVars + 2)}[¬ GW z] ≤ εW)
    (hGT : Pr{let z ← iidE (circuit5.cellVars + 4)}[¬ GT z] ≤ εT) :
    StepReveal fun _ ↦ εRevealBad + (εW + εT + ((2 : ℝ≥0∞) ^ 128)⁻¹ + εfsSim) :=
  stepReveal_parts hW hT V5z.Values.valuesClose_closed (phaseGood5 hGW hGT)

/-- **v5z is statistically zero knowledge over plain WHIR** (`V5z.zeroKnowledge_plain_of_steps` with `stepReveal`):
the deployed prover (`realPcs`, leanerVM `mumbai`'s plain WHIR prover on the masked layouts, the masks and padding
words uniform) against the explicit simulator `simulator5` with its programmed oracle `progOracle`, within
`ζW Q + ζT Q + [εRevealBad + (εW + εT + 2^-128 + εfsSim)]`. **No `PcsZeroKnowledge` hypothesis**; the revealed values'
closeness (`valuesClose_closed`, the row count `Kc5Circuit.usedR_eq_count` in the kernel) and the simulator's
challenge phase (`phaseGood5`, `εfsSim ≤ 2^-160`) are proved. It assumes, until they are discharged:

* `hWs : StepW ζW`, `hTs : StepT ζT` (`W`'s, then `T`'s, opening simulated: Theorems 1 and 5 with the claim point
  chosen after the commitment, lifted to v5z), at the bounds their proofs give (left free here);
* `hW`, `hT`: `MaskWUniform GW`, `MaskTUniform GT` (each table's out-of-domain answer uniform over its masks at the
  points of `GW`, `GT`), with `hGW`, `hGT` the probabilities `εW`, `εT` of a uniform point outside them.

Deployed masks come from ChaCha12 keyed by a Keccak-256 KDF: in deployment the property is computational. -/
theorem zeroKnowledge {ζW ζT : ℕ → ℝ≥0∞} {εW εT : ℝ≥0∞} {GW GT : List E → Prop}
    (hWs : StepW ζW) (hTs : StepT ζT) (hW : MaskWUniform GW) (hT : MaskTUniform GT)
    (hGW : Pr{let z ← iidE (circuit5.cellVars + 2)}[¬ GW z] ≤ εW)
    (hGT : Pr{let z ← iidE (circuit5.cellVars + 4)}[¬ GT z] ≤ εT) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ ζW Q + ζT Q + (εRevealBad + (εW + εT + ((2 : ℝ≥0∞) ^ 128)⁻¹ + εfsSim))) :=
  zeroKnowledge_plain_of_steps hWs hTs (stepReveal hW hT hGW hGT)

/-- `εfsSim ≤ 2^-160` (`V5z.εfsSim_le`). -/
theorem εfsSim_le : εfsSim ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ := V5z.εfsSim_le

/-- **The v5z contract is v5z's verifier** (`Evm5.evm_accepts_iff_verifyWith`, `formal/Evm5`): on the calldata
(`321` bytes) of a statement and a proof, with the circuit's commitment `index` in storage and the deployed
Keccak-256, the contract accepts exactly when `verifyWith5` at Keccak-f[1600] does. It models what the block proves
of declared claim `k` by `Evm.pcsOpen` (the claim's bytes read back, then the opening check with the proof's opening
`k`); the bytecode computes the recorded graph `Evm5/Graph.lean` (by tests: `graph5_lean_is_current`). No other
hypothesis. -/
theorem contract_iff_verifier (index : Commitment) (stmt : Statement) (proof : Proof5) (frame : UInt8)
    (cd : List UInt8) (h : Evm5.calldata stmt proof.reduction frame = some cd) :
    Implementation.accepts (Evm.pcsOpen proof.openings) (Evm5.deployed index cd) = true ↔
      Id.run (verifyWith5 (m := Id) (fun s ↦ pure (keccakF1600 s)) 22 index stmt proof) = true :=
  Evm5.evm_accepts_iff_verifyWith index stmt proof frame cd h

/-- **(P5z) of the deployed circuit** (`Kc5Deployed.p5z_deployed`, `formal/Kc5Circuit`): the peeling of
`docs/membership/V5Z_POLES.md` reaches every gate and pin of the padded wiring, proved from the circuit's structure
(nothing evaluated). No hypothesis. -/
theorem poleCondition : Kc5Deployed.deployedParams5.P5z :=
  Kc5Deployed.p5z_deployed

/-- **The deployed circuit uses `3,878,615` rows** (`Kc5Circuit.usedR_eq_count`, a structural count in the kernel),
so the `315,689` padding rows fit in `2^22`. No hypothesis. -/
theorem rowCount : Kc5Circuit.usedR = 3878615 :=
  Kc5Circuit.usedR_eq_count

end V5z.End

/-- info: 'V5z.End.knowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.knowledgeSoundness

/-- info: 'V5z.End.ksBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.ksBound_le

/-- info: 'V5z.End.stepReveal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.stepReveal

/-- info: 'V5z.End.εfsSim_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.εfsSim_le

/-- info: 'V5z.End.zeroKnowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge

/-- info: 'V5z.End.contract_iff_verifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.contract_iff_verifier

/-- info: 'V5z.End.poleCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.poleCondition

/-- info: 'V5z.End.rowCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.rowCount
