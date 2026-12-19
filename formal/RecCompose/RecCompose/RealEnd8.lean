-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCompose.Final8
import RecCompose.FsClosed8

/-!
# π2v8's end theorem with the Fiat–Shamir layer proved

`RealEnd7.lean` for π2v8. `recKnowledgeSoundnessReduction_end_fs8`: `RecKnowledgeSoundnessReduction8 D pi2Bound7` at a deployment
`D.Real`, from the compiled circuit `C`, its facts `Fa` (rows of `2^4`; `Fa.core`, `Fa.terms` are `Spec7.of cc.stripConst`'s: the circuit without its formulas' constants; `Fa.kents = V8.kz8`, the effective `κ`'s entries, the formulas' constants as entries of `κ`; the hypothesis `hk` is the effective form `(Spec8.of (D.circuitAt r)).kents = kz8`, equivalent to `κ = 0` in the data), the tables' layer `T` at the claims `V8.Pi2ClaimsHold8 D`, the circuit's corollary `hcirc` and the
evaluated `GraphsAgreeK4`: **the Fiat–Shamir layer and the openings are proved** (`V8.pi2FsLayer8_real_acc`). The bound
`pi2Bound7` is π2v8's (same rounds' errors as π2v7).
-/

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol
open scoped ENNReal

theorem recKnowledgeSoundnessReduction_end_fs8 (D : RecDeployment) (hD : D.Real)
    (hk : ∀ r, (Spec8.of (D.circuitAt r)).kents = V8.kz8) (C : Pi2Circuits D)
    (Fa : Pi2Facts8 D C 4) (hcore : ∀ roots, Fa.core roots = (Spec7.of cc.stripConst).spec.core)
    (hterms : ∀ roots, Fa.terms roots = (Spec7.of cc.stripConst).terms) (hkents : ∀ roots, Fa.kents roots = V8.kz8)
    (T : Pi2Tables8 D C Fa (V8.Pi2ClaimsHold8 D))
    (hcirc : Pi2CircuitAccepts8 C Fa) (hg : RecGraphKeccak.GraphsAgreeK4) :
    RecKnowledgeSoundnessReduction8 D pi2Bound7 ∧ ∀ Q ≤ 2 ^ 64, pi2Bound7 Q ≤ (2 : ℝ≥0∞)⁻¹ ^ 64 :=
  ⟨recKnowledgeSoundnessReduction_final8 D hD C Fa T (V8.pi2FsLayer8_real_acc D hD hk Fa hcore hterms hkents) hcirc hg,
    pi2Bound7_le_bits⟩

end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundnessReduction_end_fs8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundnessReduction_end_fs8
