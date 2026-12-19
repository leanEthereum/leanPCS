-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Kc5Circuit.Padded
import Kc5Circuit.Relation
import Kc5Circuit.Honest
import Kc5Circuit.Labels
import Kc5Circuit.Deployed
import Kc5Circuit.Pole
import Kc5Circuit.RowCount

/-!
# `Kc5Circuit`: v5c's circuit on the half domain (WP-K1 of `docs/LEAN_V5Z_PLAN.md`, v5c: `docs/night/mgas.md` §2)

`PcsQuotient.membership 22` with its rows from `usedRows` on made padding rows (`docs/membership/V5Z.md` §1) and v5c's
anchors (`(zero, zero, s_k)` for every public word and constant; the pins on their `V` cells):

* `Padded`: the padded wiring (`paddedSigma`, `half::padded_sigma`; `sigP` on the deployed circuit) fixes every
  padding cell, fixes the anchors' `V` cells, and keeps every used cell in its padded slot (today's, but for the
  `Y` cells of anchors `9` and `10`, which join the zero slot);
* `Relation`: cells holding the gates of the used rows, the padded copies and the pins spell a secret
  (`relation_of_sat5`, by `Kc3Closed.relation_of_sat` on the cells `wT w`: the anchors' gates carry each pin from `V`
  to `C`, and the zero cycle holds `0` since `V = z²` at anchor `8`);
* `Honest`: the honest cells (anchors `9`, `10`'s `Y` cells `0` and `V` cells `1`, `3`; padding rows `X, Y, C` drawn,
  `V = Y + C + X C`) hold every gate, the padded copies and the pins (`sat_honest5`);
* `Labels`: `half::label` (`column c = (c ^ (c >> 1)) & 1`) is a bijection of the cells onto `span(β₀ … β₂₃)`
  (`halfLabel_bijective`), row `r`'s cells `X, Y, C, V` at `y, y + γ, y + 1 + γ, y + 1` (`halfLabel_row`), and `T'` sums
  low-degree polynomials to zero;
* `Pole`: (P5z) of the deployed wiring, by the structure (`Kc5Deployed.p5z_deployed`: the `Y` cells are unowned, so
  the zero cycle is seeded by anchor `0`'s `Y` cell and the one and three cycles by anchors `9`, `10`'s peeled terms;
  every output cycle by its unowned or fixed `V` cell);
* `Deployed`: the instance `Kc5Deployed.deployedParams5 : V5zCore.Kc5.Params K`, `relation_of_sat_deployed5`,
  `sat_honest_deployed5`.
-/

/-- info: 'Kc5Circuit.relation_of_sat5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc5Circuit.relation_of_sat5

/-- info: 'Kc5Circuit.sat_honest5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc5Circuit.sat_honest5

/-- info: 'Kc5Circuit.sigP_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc5Circuit.sigP_fixed

/-- info: 'Kc5Circuit.halfLabel_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc5Circuit.halfLabel_bijective

/-- info: 'Kc5Circuit.sum_halfT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc5Circuit.sum_halfT

/-- info: 'Kc5Deployed.deployedParams5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc5Deployed.deployedParams5

/-- info: 'Kc5Deployed.relation_of_sat_deployed5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc5Deployed.relation_of_sat_deployed5

/-- info: 'Kc5Deployed.sat_honest_deployed5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc5Deployed.sat_honest_deployed5

/-- info: 'Kc5Deployed.p5z_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc5Deployed.p5z_deployed
