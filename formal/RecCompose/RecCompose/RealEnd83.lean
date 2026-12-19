-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCompose.Final83
import RecCompose.FsClosed83

/-!
# π2v8's end theorem at D8t (`r = 3`), the Fiat–Shamir layer proved

`RealEnd8.lean` at `r = 3`: the circuit's facts `Fa : Pi2Facts8 D C 3` (rows of `2^3`; `Fa.core`, `Fa.terms` are
`Spec7.of V83.cc.stripConst`'s, `V83.cc = Data8.circuit`; `Fa.kents = V83.kz83`), `D.Real8` (the circuit `Data8.circuit`,
`pi1Calls = []`, the D8t digest and setup root), the Fiat–Shamir layer and the openings proved
(`V83.pi2FsLayer8_real_acc`). `recKnowledgeSoundnessReduction_end_fs83`: `RecKnowledgeSoundnessReduction8 D pi2Bound7` and
`pi2Bound7 Q ≤ 2^-64` for `Q ≤ 2^64`.
-/

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol
open scoped ENNReal

theorem recKnowledgeSoundnessReduction_end_fs83 (D : RecDeployment) (hD : D.Real8)
    (hk : ∀ r, (Spec8.of (D.circuitAt r)).kents = V83.kz8) (C : Pi2Circuits D)
    (Fa : Pi2Facts8 D C 3) (hcore : ∀ roots, Fa.core roots = (Spec7.of V83.cc.stripConst).spec.core)
    (hterms : ∀ roots, Fa.terms roots = (Spec7.of V83.cc.stripConst).terms) (hkents : ∀ roots, Fa.kents roots = V83.kz8)
    (T : Pi2Tables8 D C Fa (V83.Pi2ClaimsHold8 D))
    (hcirc : Pi2CircuitAccepts8 C Fa) (hg : RecGraphKeccak.GraphsAgreeK4) :
    RecKnowledgeSoundnessReduction8 D pi2Bound7 ∧ ∀ Q ≤ 2 ^ 64, pi2Bound7 Q ≤ (2 : ℝ≥0∞)⁻¹ ^ 64 :=
  ⟨recKnowledgeSoundnessReduction_final83 D hD C Fa T (V83.pi2FsLayer8_real_acc D hD hk Fa hcore hterms hkents) hcirc hg,
    pi2Bound7_le_bits⟩

end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundnessReduction_end_fs83' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundnessReduction_end_fs83
