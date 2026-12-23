-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCompose.Final7
import RecCompose.FsClosed7

/-!
# π2v7's end theorem with the Fiat–Shamir layer proved

`recKnowledgeSoundnessReduction_end_fs7`: `RecKnowledgeSoundnessReduction7 D pi2Bound7` at a deployment `D.Real`, from the
compiled circuit `C`, its facts `Fa` (rows of `2^4`; `Fa.core`, `Fa.terms` are `Spec7.of cc`'s), the tables' layer `T` at the
claims `V7.Pi2ClaimsHold7 D`, the circuit's corollary `hcirc` and the evaluated `GraphsAgreeK4`: **the Fiat–Shamir layer
and the openings are proved** (`V7.pi2FsLayer7_real_acc`). What stays inputs: the circuit's facts, the tables' layer and
the circuit's corollary for the compiled circuit (the compiler's checks, as for π2v4), and `Pi2Facts7`/`Pi2Tables7`'s
concrete instances at the deployed circuit (and its rows of 8 / π2v8's constants: the deployment's data `Data.lean` is
π2v4's D16v).
-/

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol
open scoped ENNReal

theorem recKnowledgeSoundnessReduction_end_fs7 (D : RecDeployment) (hD : D.Real) (C : Pi2Circuits D)
    (Fa : Pi2Facts7 D C 4) (hcore : ∀ roots, Fa.core roots = (Spec7.of cc).spec.core)
    (hterms : ∀ roots, Fa.terms roots = (Spec7.of cc).terms) (T : Pi2Tables7 D C Fa (V7.Pi2ClaimsHold7 D))
    (hcirc : Pi2CircuitAccepts7 C Fa) (hg : RecGraphKeccak.GraphsAgreeK4) :
    RecKnowledgeSoundnessReduction7 D pi2Bound7 ∧ ∀ Q ≤ 2 ^ 64, pi2Bound7 Q ≤ (2 : ℝ≥0∞)⁻¹ ^ 64 :=
  ⟨recKnowledgeSoundnessReduction_final7 D hD C Fa T (V7.pi2FsLayer7_real_acc D hD Fa hcore hterms) hcirc hg,
    pi2Bound7_le_bits⟩

end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundnessReduction_end_fs7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundnessReduction_end_fs7
