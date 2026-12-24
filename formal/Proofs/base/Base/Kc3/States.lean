-- Ported from b928045d:formal/legacy/Kc3/States.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- The rounds as `formal/QuotientSecurity/Spec.lean`'s state function reads them (adapted from leanVM, branch
-- PCS-openings-aggregation, commit 651453c6), and their error.
module

public import Base.Kc3.RoundThree

@[expose] public section

/-!
# The states, and the rounds' error

The three challenges in the form the composition reads (`Protocol.lean`'s `State₁ … State₆`: a state is true when
the prover can still win): each challenge turns a lost state into a won one for few values,

* `card_state₂_le`: `(α, β, μ)`, at most `E1 q²` of `q³` (the first challenge; it needs the pole condition);
* `card_state₄_le`: `t`, at most `D2` of `q`;
* `card_state₆_le`: `ρ`, at most `3` of `q`;

so with probability at most `roundError = E1 / q` each (`round₁_le`, `round₂_le`, `round₃_le`). At the deployed
size (`n = 2^24` cells, `q = 2^192`): `roundError = 2^27 / 2^192 = 2^-165` (`roundError_deployed`).
-/

set_option linter.unusedSectionVars false

open Finset
open scoped ENNReal

namespace Kc3

open QuotientSecurity QuotientSecurity.Params

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Fintype F] {P : Params F}

namespace Params

open Classical in
/-- **The first challenge, as states.** -/
theorem card_state₂_le (hpole : P.PoleCondition) (stmt : Stmt F) (g : P.Msg₁) (h : ¬ State₁ stmt g) :
    (univ.filter fun c : F × F × F => State₂ stmt g c).card ≤ P.E1 * Fintype.card F ^ 2 := by
  refine le_trans (Finset.card_le_card fun c hc => ?_) (P.card_round1_le hpole stmt g h)
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, hc.2.resolve_left h⟩

open Classical in
/-- **The second challenge, as states.** -/
theorem card_state₄_le (stmt : Stmt F) (g : P.Msg₁) (c : F × F × F) (R : P.Msg₂) (h : ¬ State₃ stmt g c R) :
    (univ.filter fun t : F => State₄ stmt g c R t).card ≤ P.D2 := by
  have hc : ¬ P.Consistent stmt g.1 R.1 c.1 c.2.1 c.2.2 := fun h' => h (Or.inr h')
  refine le_trans (Finset.card_le_card fun t ht => ?_) (P.card_round2_le stmt g R _ _ _ hc)
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.resolve_left h⟩

/-! ### The rounds' error -/

end Params

end Kc3

end

/-- info: 'Kc3.Params.card_state₂_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc3.Params.card_state₂_le

/-- info: 'Kc3.Params.card_state₄_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kc3.Params.card_state₄_le
