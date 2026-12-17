-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from this repository's `formal/EndToEnd/Soundness/PcsMatch.lean` (`claimsMatchK`, `roundError_le`,
-- `knowledgeSoundness_of_matches`) to v5z.
import Soundness5.Final
import Kc5Cantor
import Kc5Circuit.Pole

/-!
# The claims match `Kc5`'s verifier; the rounds at the deployed instance

* **`claimsMatch5_of`**: readings `readW`, `readT` of `W` and `T` such that, wherever `claimsAt5` returns claims that
  the three tables (the index's `wcol5`) satisfy, `Kc5.Accepts5` holds of the read messages (fork A's
  `PcsBridge5.accepts_of_claims5` has this form), make `SoundPcs5.ClaimsMatch5 (pcsWire5 I) wcol5`;
* `roundError_le5`: `Kc5.roundError deployedParams5 E ≤ 2^-164` (`Kc5.roundError_ofCantor5`: `≤ 2^-166`);
* **`knowledgeSoundness5_of_match`**: v5z's knowledge soundness for any index `I` and any such readings, the rounds
  sound by (P5z) of the deployed wiring (`Kc5Deployed.p5z_deployed`, proved by structure) and `Y³ ∉ K`.
-/

set_option linter.unusedSectionVars false

open scoped ENNReal NNReal

namespace Soundness5

open QuotientRpm QuotientSecurity Compose ComposePcs ComposePcs5 LeanVM LeanVM.Parameters
open LeanVM.Protocol WhirBridge.Pcs SoundPcs SoundPcs5 PcsKS5

-- `SoundPcs5`'s instances (`LeanDa`'s `Fintype K`, imported here, is another).
attribute [local instance 2000] LeanVM.Parameters.instFintypeK

/-- **The claims match `Kc5`'s verifier** for readings that turn satisfied claims into its decision. -/
def claimsMatch5_of (I : Kc5.Index Kc5Deployed.deployedParams5)
    (readW : Column 26 → Kc5.Msg₁ Kc5Deployed.deployedParams5)
    (readT : Column 28 → Kc5.Msg₂ Kc5Deployed.deployedParams5 E)
    (hacc : ∀ (stmt : PcsQuotient.Statement) (α s c0 c23 r : E) (vals : Fin 4 → E) (nU nV : E)
      (cl : PcsQuotient.Claims) (qW : Column 26) (qT : Column 28),
      PcsQuotient5.claimsAt5 22 stmt α s c0 c23 r vals nU nV = some cl →
      colEval qW cl.witness.point = cl.witness.value → colEval wcol5 cl.wiring.point = cl.wiring.value →
      colEval qT cl.copy.point = cl.copy.value →
      Kc5.Accepts5 PcsQuotient5.y3 I (Kc5Deployed.stmtOf stmt) (readW qW).1 (readT qT).1 α s vals nU nV c0 c23 r) :
    ClaimsMatch5 (pcsWire5 I) wcol5 where
  readW := readW
  readT := readT
  accepts a cl qW qT h _ _ _ hw hs hc := by
    unfold claimsD5 at h
    exact hacc _ _ _ _ _ _ _ _ _ cl qW qT h hw hs hc

/-- **The rounds' error at the deployed instance**: at most `2^-166`, so at most `2^-164`. -/
theorem roundError_le5 :
    Kc5.roundError Kc5Deployed.deployedParams5 E ≤ ((1 / 2 ^ 164 : ℝ≥0) : ℝ≥0∞) := by
  have h : Kc5.roundError Kc5Deployed.deployedParams5 E ≤ (2⁻¹ : ℝ≥0∞) ^ 166 :=
    Kc5.roundError_ofCantor5 Kc5Circuit.cB (by norm_num) Kc5Deployed.wiring5 card_E
  refine h.trans ?_
  rw [one_div, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat, ← ENNReal.inv_pow]
  exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- **v5z's knowledge soundness for any index and readings that match the claims**: the rounds sound by the
deployed wiring's (P5z) and `Y³ ∉ K`, the readings' satisfied tables spelling secrets. -/
theorem knowledgeSoundness5_of_match (I : Kc5.Index Kc5Deployed.deployedParams5)
    (hY : PcsQuotient5.y3 ∉ Set.range (algebraMap K E)) (M : ClaimsMatch5 (pcsWire5 I) wcol5)
    (hrel : StackRel5 Kc5Deployed.deployedParams5 M.readW) :
    PcsQuotient5.KnowledgeSoundness5 ksBound5 :=
  knowledgeSoundness5_of I (roundsSound5_of (W := pcsWire5 I) Kc5Deployed.p5z_deployed hY) roundError_le5 M hrel

end Soundness5

/-- info: 'Soundness5.knowledgeSoundness5_of_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Soundness5.knowledgeSoundness5_of_match
