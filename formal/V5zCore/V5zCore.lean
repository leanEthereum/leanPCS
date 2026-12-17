-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP0).
import V5zCore.Field
import V5zCore.View
import V5zCore.Layout
import V5zCore.Hiding
import V5zCore.Kc5
import V5zCore.Protocol5
import V5zCore.Axioms

/-!
# `V5zCore`: v5z's shared interfaces (WP0 of `docs/LEAN_V5Z_PLAN.md`)

The definitions and the statements (as `Prop`-valued definitions) that the work packages WP-A … WP-R are written
against. Nothing here is a hypothesis of anything: a package proves a statement, or uses a definition.

| File | What |
|---|---|
| `Field.lean` | `CubicOver K E` (`finrank K E = 3`), its instance on mumbai's `K = BF64`, `E = BF64.Ext3` (`finrank_KE`) |
| `View.lean` | `Table n`, `Table.eval`; `OpenCoins n m nq`; `View n m nq` (a `K`-module); `view c P t` in mumbai's prover's terms (`roundAt`, `leaf`, `fold₁`, `firstBlock`) |
| `Layout.lean` | `Layout` (`point`, `dataOf`, `maskOf`); `haLayout n` (`W` = `wLayout`, `n = 26`), `kerLayout` (`T` = `tLayout`, `n = 28`), `Y` |
| `Hiding.lean` | `Layout.Cancels`, `BlockFree`, `ViewIndist`, `BadBound`, `openExp`, `OpeningZK`; `Theorem1`, `Theorem5` |
| `Kc5.lean` | `Kc5.Wiring`, `Term`, `Owns`, `PoleAt`, `Peeled`, `P5z`, `errorsPart`, `copyPart`; `ErrorsZero`, `LinearCopyResidues`, `MergeY3`; `Kc5.Params`, `label`, `Sat` |
| `Protocol5.lean` | `padRows`, `Event5`, `transcript5`, `Coins5`, `ReductionProof5` |
| `Axioms.lean` | the axiom checks |

How each package uses them: `formal/V5zCore/README.md`.
-/
