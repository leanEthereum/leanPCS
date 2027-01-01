-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/{Deployed,Holds}.lean`, for v5p at `2^22` rows and any circuit.
module

public import Plain.Soundness.FrameBound
public import Plain.Soundness.PcsBound
public import Plain.Soundness.ChainBound
public import Plain.Soundness.Games
public import Plain.Circuit
public import Plain.Pole
public import LeanPcs.Sound.PcsExtractor

/-!
# v5p's knowledge soundness, for any circuit meeting the pole condition

The ingredients of `Core.lean` for a circuit given by its padded wiring `σ` and an F1 wiring of the same successors
(`ingredients`): F1's instance on the half domain of `2^22` rows (`Plain.Claims.params`), the plain claims bridge
(`Plain.Claims`: plain `W` and `T` read as F1's messages, the committed index as F1's, the claims holding only if F1's
verifier accepts), cells satisfying F1's instance satisfying the circuit (`Plain.satisfies_of_sat`). The PCS layer's
three bounds hold at leanPCS's extractor for every `σ` (`needs_holds`). The extractor (`plainExtractor`) is leanPCS's at
`W`'s commitment, its words decoded into the cells they hold (`Plain.decodeCells`): it depends on no circuit.

* **`knowledgeSoundness_of_wiring`**: for an F1 wiring whose successors are `σ`'s, whose pin `k` is row `k`, and which
  meets (P5z), `Plain.Model.KnowledgeSoundness σ plainExtractor`.
* **`knowledgeSoundness_holds`**: for `σ` a permutation of the `2^24` cells (`Spec.Plain.PermOn`) meeting the pole
  condition (`Plain.PoleCondition`), `Plain.Model.KnowledgeSoundness σ plainExtractor`: an adversary of at most `Q`
  calls of `π`, `π⁻¹` makes an accepted frame from which the extractor finds no cells satisfying the circuit, with
  probability at most `Plain.Model.ksBound Q`.
* **`knowledgeSoundness_of_checks`**: the same from the two evaluated checks `Plain.permCheck σ` and
  `Plain.poleCheck σ` (`Plain.Pole`).
-/

open LeanPCS

@[expose] public section

namespace Plain.Soundness

open Spec
open Membership.F1 (Wiring pinCount)

/-- **The PCS layer's three bounds**, at leanPCS's extractor, for any circuit. -/
theorem needs_holds (sigma : Array Nat) : Needs sigma LeanPcs.pcsExtractor where
  frame := frame_le sigma
  pcs := pcs_le sigma
  chain b₁ b₂ b₃t b₃r h₁ h₂ h₃ h₄ := chain_le b₁ b₂ b₃t b₃r h₁ h₂ h₃ h₄ sigma

variable (sigma : Array Nat) (wiring : Wiring R') (hσ : ∀ i, idx (wiring.σ i) = sigma.getD (idx i) 0)
  (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)

/-- **The ingredients of a circuit**, given an F1 wiring of its successors meeting (P5z). -/
noncomputable def ingredients (hp5z : wiring.P5z) : Ingredients sigma where
  P := Claims.params wiring
  hR := Membership.F1.ofCantor5_card_R' _ 22 _ _
  I := Claims.index wiring sigma hσ
  readW := Claims.readW wiring
  readT := Claims.readT wiring
  witnessOf := cellsOf
  p5z := hp5z
  hY := Membership.Claims.y3_not_mem_range
  accepts _ _ _ _ _ _ _ _ _ _ _ W T h hW hI hT := Claims.accepts_of_claims wiring sigma hσ hpins h W T hW hI hT
  relation st w h := satisfies_of_sat sigma wiring hσ hpins st w h

/-- The ingredients' decoding is `decodeCells`, whatever the wiring. -/
theorem decode_eq (hp5z : wiring.P5z) : (ingredients sigma wiring hσ hpins hp5z).decode = decodeCells :=
  funext fun W ↦ cellsOf_cells wiring W

/-- **The plain extractor**: leanPCS's extractor at `W`'s commitment, its words decoded into the cells they hold. -/
noncomputable def plainExtractor : Plain.Model.Extractor := extractor LeanPcs.pcsExtractor decodeCells

include hσ hpins in
/-- **v5p's knowledge soundness, from an F1 wiring of the circuit's successors meeting (P5z).** -/
theorem knowledgeSoundness_of_wiring (hp5z : wiring.P5z) : Plain.Model.KnowledgeSoundness sigma plainExtractor := by
  have h := knowledgeSoundness_of_needs (ingredients sigma wiring hσ hpins hp5z) LeanPcs.pcsExtractor
    (needs_holds sigma)
  rwa [decode_eq] at h

/-- **v5p's knowledge soundness at `2^22` rows, for any circuit meeting the pole condition**: for a padded wiring `σ`
permuting the `2^24` cells and meeting (P5z), an adversary of at most `Q` calls of `π`, `π⁻¹` makes an accepted frame
from which `plainExtractor` finds no cells satisfying the circuit (every gate, every copy of `σ`, the pins at the
statement's words) with probability at most `Plain.Model.ksBound Q`. -/
theorem knowledgeSoundness_holds (hperm : Spec.Plain.PermOn sigma) (hpole : PoleCondition sigma hperm) :
    Plain.Model.KnowledgeSoundness sigma plainExtractor :=
  knowledgeSoundness_of_wiring sigma (wiringOf sigma hperm) (idx_wiringOf sigma hperm) (pins_wiringOf sigma hperm)
    hpole

/-- **v5p's knowledge soundness at `2^22` rows from two evaluated checks of the circuit**: `σ` permutes the cells
(`permCheck`) and its peeling resolves every term (`poleCheck`). -/
theorem knowledgeSoundness_of_checks (hperm : permCheck sigma = true) (hpole : poleCheck sigma = true) :
    Plain.Model.KnowledgeSoundness sigma plainExtractor :=
  knowledgeSoundness_holds sigma (permOn_of_permCheck hperm)
    (poleCondition_of_poleCheck sigma (permOn_of_permCheck hperm) hpole)

end Plain.Soundness

end
