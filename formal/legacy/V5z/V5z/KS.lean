-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: v5c's knowledge-soundness end theorems (`V5z.End.knowledgeSoundness`, `index_eq`, `ksBound_le`) and the
-- circuit's `poleCondition`, `rowCount`, split out of `V5z/End.lean` so that they build on `Soundness5` and
-- `Kc5Circuit` alone (the completeness, zero-knowledge and contract theorems of `End.lean` rest on other libraries).
import Soundness5
import Kc5Circuit

/-!
# v5c's knowledge soundness, end to end (`V5z.End.*`)

* `knowledgeSoundness`, `index_eq`, `ksBound_le` (`Soundness5`): knowledge soundness of the deployed membership
  proof (v5c), **no hypothesis**, at the Statement's index, and its error in numbers.
* `poleCondition`, `rowCount` (`Kc5Circuit`): (P5z) of the deployed circuit with v5c's owners, proved from its
  structure; its used rows counted in the kernel.

Every one depends on `propext`, `Classical.choice` and `Quot.sound` only (checked below).
-/

set_option linter.concreteInstances false

namespace V5z.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open scoped ENNReal

/-- **v5c's knowledge soundness** (`V5z.knowledgeSoundness`, `formal/Soundness5`), with **no hypothesis**: in the
random-permutation model, for every adversary of at most `Q` calls of `π`, `π⁻¹` (after the setup commits the
deployed index `halfCircuit22.wiringTable5`), the verifier `verifyWith5 … 22` accepts while the computable extractor
`extractor5` finds no witness of the relation with probability at most `Soundness5.ksBound5 Q`. The pole condition
(P5z), `Y³ ∉ K`, the rounds' error and the three WHIR openings' soundness (under leanerVM `mumbai`'s) are proved
inside. -/
theorem knowledgeSoundness : KnowledgeSoundness5 Soundness5.ksBound5 :=
  V5z.knowledgeSoundness

/-- **The soundness theorem's index is the Statement's** (`V5z.halfCircuit22_eq`, `formal/Soundness5/SigmaEqEnd.lean`):
the circuit `knowledgeSoundness` commits (`PcsBridge5.halfCircuit22`, the padded wiring of `Kc5Circuit`, on which
(P5z) is proved) is `HalfCircuit.of (membership5 22)`, the one the Statement's prover, completeness and zero knowledge
use; the two transcriptions of the padded wiring are proved equal in the kernel (`PcsQuotient5.paddedSigma_agree`).
`V5z.knowledgeSoundness_statementIndex` states the experiment's setup and extractor at it. No hypothesis. -/
theorem index_eq : PcsBridge5.halfCircuit22 = HalfCircuit.of (membership5 22) :=
  V5z.halfCircuit22_eq

/-- **The knowledge-soundness error in numbers** (`Soundness5.ksBound5_le`): for `Q ≤ 2^64`,
`ksBound5 Q ≤ (Q + 2^22) · 2^-126 + 2^-378` (about 126 bits as `Q/ε`). No hypothesis. -/
theorem ksBound_le (Q : ℕ) (hQ : Q ≤ 2 ^ 64) :
    Soundness5.ksBound5 Q ≤ ((Q + 2 ^ 22 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 126 + (2 : ℝ≥0∞)⁻¹ ^ 378 :=
  Soundness5.ksBound5_le Q hQ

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

/-- info: 'V5z.End.poleCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.poleCondition

/-- info: 'V5z.End.rowCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.rowCount

/-- info: 'V5z.End.index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.index_eq
