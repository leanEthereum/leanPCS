-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Kc5.Cleared
import Kc5.Numerators
import Kc5.Pole
import Kc5.Core
import Kc5.Half
import Kc5.Protocol
import Kc5.Identity
import Kc5.Conic
import Kc5.Rounds
import Kc5.Instance

/-!
# `Kc5`: v5z's soundness algebra and reduction (`docs/LEAN_V5Z_PLAN.md` WP-J1, WP-J2, WP-J3)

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
| `Protocol.lean` | v5z's reduction as polynomials (WP-J3): `Index` (`σ_u, σ_v`), `Msg₁` (`ũ, ṽ`), `Msg₂` (`A₀ A₁ B₀ B₁`), `cells`; `vT'` (`Z'`), `vRows1` (`Z_{R'+1}`), `cofPins` (`Z'/Z_{P'}`), `pinPoly`, `gPoly`, `kapPoly`, `zPoly`; **`identity5`** `= y Z' q + D_u D_v P + y·rest`, `Consistent5`, `ConsistentAt5`; `wRead`, `copyCheck`, **`Accepts5`**; `State₁ … State₆`, `E1 = 2n + d + 4`, `D2 = 4n'`, `roundError` |
| `Identity.lean` | `sum_T'_eval_eq_zero` (`hSum` over `E` by coordinates); **`consistent_sum5`** (the sum by the layout); **`identityOnT'_of`** (`IdentityOnT'` from the identity); `hz_of`, `hk0_of`, `hk1_of`; `errOf_row`, `errOf_pin` (`c_R ≠ 0`, `κ_k ≠ 0`); **`sat_of_errOf`** |
| `Rounds.lean` | **`card_round1_le5`** (`α`: `E1`), **`natDegree_identity5_le`** (`≤ 4n'`), **`card_round2_le5`** (`s`: `D2`), **`copyCheck_true`**, **`card_witness_le`** (`2|E|`), **`card_wiring_le`** (`1`), **`card_round3_le5`** (`3|E|²`); `card_state₂_le`, `card_state₄_le`, `card_state₆_le`; `round₁_le`, `round₂_le`, `round₃_le`; **`roundError_deployed`** (`≤ 2^-166`) |
| `Instance.lean` | `pos_injective`; **`Index.ofLagrange`** (the index of any half domain) |

The half domain on a Cantor basis (`Params.ofCantor5`, `roundError_ofCantor5`) is the library `Kc5Cantor`
(`formal/Kc5Cantor`), apart because it imports `Kc3.Cantor`.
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

/-- info: 'Kc5.consistent_sum5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.consistent_sum5

/-- info: 'Kc5.identityOnT'_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.identityOnT'_of

/-- info: 'Kc5.sat_of_errOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.sat_of_errOf

/-- info: 'Kc5.card_round1_le5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.card_round1_le5

/-- info: 'Kc5.card_round2_le5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.card_round2_le5

/-- info: 'Kc5.card_round3_le5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.card_round3_le5

/-- info: 'Kc5.card_state₂_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.card_state₂_le

/-- info: 'Kc5.card_state₄_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.card_state₄_le

/-- info: 'Kc5.card_state₆_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.card_state₆_le

/-- info: 'Kc5.round₃_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.round₃_le

/-- info: 'Kc5.roundError_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.roundError_deployed

/-- info: 'Kc5.Index.ofLagrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5.Index.ofLagrange
