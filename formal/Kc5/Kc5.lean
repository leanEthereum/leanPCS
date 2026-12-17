-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Kc5.Cleared
import Kc5.Numerators
import Kc5.Pole
import Kc5.Core
import Kc5.Half

/-!
# `Kc5`: v5z's soundness algebra (`docs/LEAN_V5Z_PLAN.md` WP-J1, WP-J2)

The half domain's copy round (`docs/membership/V5Z_POLES.md`, `V5Z.md` §3, `V3.md` §2), abstract over `K ⊂ E`, on
`V5zCore.Kc5`'s wiring and parameters. No partial-fraction API: sums of simple and double poles at distinct labels
are cleared over `Π (X + ℓ)^k`, and the residue equations are the cleared numerator and its derivative at a label
(plan, risk R2).

| File | What |
|---|---|
| `Cleared.lean` | `denom`, `cof` (cofactors), `mu` (a term's pole orders); the cofactor and its derivative at `−ℓ x₀` |
| `Numerators.lean` | `copySum` (`A`), `errSum` (`B`), their numerators `numA`, `numB` (`eval_numA`, `eval_numB`); **`linearCopy_residues`**; **`merge_Y3`**, `card_merge_le` |
| `Pole.lean` | **`residue_eq₂`**, **`residue_eq₁`** ((R2), (R1), (R1′)), **`err_step`**; `kmin`, `dCount` (`d`); `card_round1_generic` |
| `Core.lean` | `V5zCore.Kc5`'s statements: **`mergeY3`**, **`linearCopyResidues`**, **`errorsZero`**; `p5z_of_rank`; **`card_round1`** (`n + d` off the labels), **`card_round1_le`** (`2n + d`) |
| `Half.lean` | on `Params`: **`sum_eq_A_add_Y3B`**, `errors_sum_eq`, `sum_eq_A_add_Y3B'` (`Σ_{T'} h = A(α) + Y³ B(α)`); **`card_round1_half`** |
-/

/-- info: 'Kc5.mergeY3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.mergeY3

/-- info: 'Kc5.linearCopyResidues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.linearCopyResidues

/-- info: 'Kc5.errorsZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.errorsZero

/-- info: 'Kc5.p5z_of_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.p5z_of_rank

/-- info: 'Kc5.card_round1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.card_round1

/-- info: 'Kc5.card_round1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.card_round1_le

/-- info: 'Kc5.sum_eq_A_add_Y3B'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.sum_eq_A_add_Y3B'

/-- info: 'Kc5.card_round1_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.card_round1_half
