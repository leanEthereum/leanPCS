-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E).
import MaskBad.Ker
import MaskBad.ClaimPoints
import MaskBad.Ha

/-! # The axioms of `MaskBad`: no `sorryAx`, no axiom of its own -/

/-- info: 'MaskBad.card_mle_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.card_mle_eq_zero

/-- info: 'MaskBad.separated_linePts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.separated_linePts

/-- info: 'MaskBad.card_not_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.card_not_good

/-- info: 'MaskBad.wLayout_badBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.wLayout_badBound

/-- info: 'MaskBad.wLayout_badBound₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.wLayout_badBound₂

/-- info: 'MaskBad.tLayout_badBound₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.tLayout_badBound₂

/-- info: 'MaskBad.tLayout_badBound_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.tLayout_badBound_deployed

/-- info: 'MaskBad.n2_of_linearized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.n2_of_linearized

/-- info: 'MaskBad.card_claimPoints_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.card_claimPoints_bad

/-- info: 'MaskBad.wLayout_badBound_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.wLayout_badBound_deployed
