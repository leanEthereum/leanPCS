-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Plain.Circuit
public import LeanPCS.Security.Plain
public import Plain.Basis
public import Plain.Circuit
public import Plain.Pole
public import Plain.Claims.Tau
public import Plain.Claims.Setup
public import Plain.Claims.Read
public import Plain.Claims.Accepts
public import Plain.Soundness.Holds

/-!
# v5p: v5z without zero knowledge

`W` the columns' coefficients alone, `T` the kernel layout's `a = 0` half, no masks, the padding rows zero
(`crates/membership/quotient/src/v5z/prover.rs`, `prove_plain`; `verifier.rs`, `reduce_with(Variant::Plain, …)`; the
verifier as a specification: `Spec.Plain`). Its knowledge soundness at `2^22` rows, for **any circuit** of
membership's gate meeting the pole condition, reusing membership's `F1` (generic in the circuit) and its
knowledge-soundness argument:

* `Spec.Plain`: the plain verifier (`plainClaimsAt`, `plainVerifyFrameAt`), a circuit's index table and the relation
  (`Satisfies σ words cells`: every gate, every copy of the padded wiring `σ`, the pins);
* `Security.Plain` (namespace `Plain.Model`): the knowledge-soundness game and bound (`KnowledgeSoundness σ`,
  `ksBound`);
* `Plain.Basis`, `Plain.Claims`: the half domain of `2^22` rows, and the plain claims holding only if F1's verifier
  accepts (`Plain.Claims.accepts_of_claims`);
* `Plain.Circuit`: F1's wiring of a padded wiring (`wiringOf`), the pole condition (`PoleCondition`), cells by number;
* `Plain.Pole`: the permutation and the pole condition decided by compiled checks (`permCheck`, `poleCheck`);
* `Plain.Soundness`: **`knowledgeSoundness_holds σ hperm hpole : Plain.Model.KnowledgeSoundness σ plainExtractor`**,
  for `σ` a permutation of the cells (`Spec.Plain.PermOn`) meeting the pole condition, and
  `knowledgeSoundness_of_checks` from the two evaluated checks of `Plain.Pole` (`permCheck σ`, `poleCheck σ`).
-/
