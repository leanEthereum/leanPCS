module

public import Membership.Soundness.End
public import Membership.F0.Deployed
public import Membership.Claims.Accepts
public import LeanVM.Pcs.Sound.PcsExtractor

/-!
# Membership v5d's knowledge soundness at the deployed instance

The ingredients of `Core.lean` at the deployed circuit: F0's instance (`Membership.F0.deployedParams`, its (P5z),
cells satisfying it spelling a witness) and the claims bridge (`Membership.Claims`: `W` and `T` read as F1's
messages, the committed index as F1's, the claims holding only if F1's verifier accepts). The extractor is leanPCS's
(`LeanPcs.pcsExtractor`) at `W`'s commitment, its words decoded into the cells of `W`'s data, then into the witness
the input rows spell (`extractor`).

**`knowledgeSoundness`**: given the PCS layer's three bounds at leanPCS's extractor (`Needs LeanPcs.pcsExtractor`),
`Security.Membership.KnowledgeSoundness extractor`.
-/

@[expose] public section

namespace Membership.Soundness

open Spec Spec.Membership LeanVM.Parameters

/-- **The deployed ingredients.** -/
noncomputable def deployed : Ingredients where
  P := Membership.F0.deployedParams
  hR := Membership.F1.ofCantor5_card_R' _ 22 _ _
  I := Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma
  readW := Membership.Claims.readW Membership.F0.wiring
  readT := Membership.Claims.readT Membership.F0.wiring
  witnessOf := Membership.F0.witnessOfCells
  p5z := Membership.F0.p5z_deployed
  hY := Membership.Claims.y3_not_mem_range
  accepts st α s t r x c sum nU nV cl W T h hW hI hT :=
    Membership.Claims.accepts_of_claims Membership.F0.wiring Membership.F0.idx_sigma (fun _ ↦ rfl) h W T hW hI hT
  relation _ hy hr _ h := Membership.F0.relation_of_sat hy hr h

/-- **The membership extractor**: leanPCS's extractor at `W`'s commitment, its words decoded. -/
noncomputable def membershipExtractor : Security.Membership.Extractor :=
  extractor LeanPcs.pcsExtractor deployed.decode

/-- **Membership v5d's knowledge soundness**, given the PCS layer's three bounds at leanPCS's extractor. -/
theorem knowledgeSoundness (h : Needs LeanPcs.pcsExtractor) :
    Security.Membership.KnowledgeSoundness membershipExtractor :=
  knowledgeSoundness_of_needs deployed LeanPcs.pcsExtractor h

end Membership.Soundness

/-- info: 'Membership.Soundness.knowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.knowledgeSoundness

end
