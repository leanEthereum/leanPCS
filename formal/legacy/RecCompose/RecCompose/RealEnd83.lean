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

/-- The real circuit's verifier constants (`sp8`'s). -/
def core83 : CoreSpec E := (Spec7.of V83.cc.stripConst).spec.core

/-- The real circuit's public terms. -/
def terms83 : List (ℕ × LinF E) := (Spec7.of V83.cc.stripConst).terms

/-- **The circuit's facts of the real D8t circuit, without its verifier's constants**: `Pi2Facts8 D C 3` with `core`, `terms`
and `kents` fixed to `sp8`'s (`Spec7.of V83.cc.stripConst`, `V83.kz8`), so that the three equations the end theorem took
(`hcore`, `hterms`, `hkents`) hold by definition. What is left is the compiled circuit's side: the spec's link to its PIOP
(`spec`, `pub7`), the shape (`valid`, `logN`, `logW = 3`, `four`) and the public limbs (`pubOf`, `pub_len`, `pub_canon`). -/
structure Pi2Facts83 (D : RecDeployment) (C : Pi2Circuits D) where
  pubOf : RecSetupRoots → List E → ℕ → List E
  pairOf : RecSetupRoots → ℕ → RecPiop.Block × ℕ
  portOf : RecSetupRoots → ℕ → ℕ
  spec : ∀ roots, SpecOf core83 (C.G roots) UniComplete.Domain.basisE (pairOf roots)
    (portOf roots) (pubOf roots)
  pub7 : ∀ roots, PubSide7 core83 (C.G roots) (pubOf roots)
    (Spec7.of V83.cc.stripConst).terms (portOf roots)
  scale_ne : core83.scale ≠ 0
  valid : ∀ roots, (C.G roots).Valid
  logN : ∀ roots, (C.G roots).logN = 24
  logW : ∀ roots, (C.G roots).logW = 3
  four : ∀ roots, ∑ j ∈ Finset.range (C.G roots).nP, C.d roots j = 4
  pub_len : ∀ roots scalars, ∀ j < (C.G roots).nP, (pubOf roots scalars j).length = ((C.G roots).limbs j).length
  pub_canon : ∀ roots scalars, ∀ j < (C.G roots).nP, ∀ u : List E, u.length = ((C.G roots).limbs j).length →
    (∀ x ∈ u, x ∈ subK) →
    (∀ γ, RecPiop.fpList ((C.G roots).limbs j) γ u = (C.G roots).pubFp γ (pubOf roots scalars) j) →
      u = pubOf roots scalars j

set_option maxRecDepth 20000 in
/-- The facts as `Pi2Facts8 D C 3`: `core`, `terms`, `kents` are `sp8`'s. -/
def Pi2Facts83.toFacts8 {D : RecDeployment} {C : Pi2Circuits D} (F : Pi2Facts83 D C) : Pi2Facts8 D C 3 where
  pubOf := F.pubOf
  core _ := core83
  terms _ := terms83
  pairOf := F.pairOf
  portOf := F.portOf
  spec := F.spec
  pub7 := F.pub7
  scale_ne _ := F.scale_ne
  valid := F.valid
  logN := F.logN
  logW := F.logW
  logW_le := by norm_num
  four := F.four
  pub_len := F.pub_len
  pub_canon := F.pub_canon
  kents _ := V83.kz8

theorem core83_eq : core83 = (Spec7.of V83.cc.stripConst).spec.core := Eq.refl _

theorem terms83_eq : terms83 = (Spec7.of V83.cc.stripConst).terms := Eq.refl _

attribute [irreducible] core83 terms83

set_option maxRecDepth 20000 in
theorem Pi2Facts83.core_eq {D : RecDeployment} {C : Pi2Circuits D} (F : Pi2Facts83 D C) (roots : RecSetupRoots) :
    F.toFacts8.core roots = (Spec7.of V83.cc.stripConst).spec.core := core83_eq

set_option maxRecDepth 20000 in
theorem Pi2Facts83.terms_eq {D : RecDeployment} {C : Pi2Circuits D} (F : Pi2Facts83 D C) (roots : RecSetupRoots) :
    F.toFacts8.terms roots = (Spec7.of V83.cc.stripConst).terms := terms83_eq

set_option maxRecDepth 20000 in
theorem Pi2Facts83.kents_eq {D : RecDeployment} {C : Pi2Circuits D} (F : Pi2Facts83 D C) (roots : RecSetupRoots) :
    F.toFacts8.kents roots = V83.kz8 := Eq.refl _

set_option maxRecDepth 20000 in
/-- **`recKnowledgeSoundnessReduction_end_fs83` with `hcore`, `hterms`, `hkents` discharged by definition** (`Pi2Facts83`) and
`hk` in its `κ`-free form (`kentsOf = []`, equivalent given the circuit's formulas, `V83.spec8_eq`). -/
theorem recKnowledgeSoundnessReduction_end_fs83' (D : RecDeployment) (hD : D.Real8)
    (hk : ∀ r, kentsOf (D.circuitAt r) = []) (C : Pi2Circuits D) (F : Pi2Facts83 D C)
    (T : Pi2Tables8 D C F.toFacts8 (V83.Pi2ClaimsHold8 D))
    (hcirc : Pi2CircuitAccepts8 C F.toFacts8) (hg : RecGraphKeccak.GraphsAgreeK4) :
    RecKnowledgeSoundnessReduction8 D pi2Bound7 ∧ ∀ Q ≤ 2 ^ 64, pi2Bound7 Q ≤ (2 : ℝ≥0∞)⁻¹ ^ 64 :=
  recKnowledgeSoundnessReduction_end_fs83 D hD
    (fun r ↦ congrArg Spec8.kents (V83.spec8_eq (V83.circuitAt_real D hD r) (hk r))) C F.toFacts8 F.core_eq F.terms_eq F.kents_eq T hcirc hg

end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundnessReduction_end_fs83' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundnessReduction_end_fs83

/-- info: 'RecCompose.recKnowledgeSoundnessReduction_end_fs83'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundnessReduction_end_fs83'
