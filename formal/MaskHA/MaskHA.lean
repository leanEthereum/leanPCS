-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-C).
import MaskHA.Steer
import MaskHA.Cells
import MaskHA.Construction
import MaskHA.Interp
import MaskHA.Axioms

/-!
# `MaskHA`: Lemma 3 for `W`'s `h, a` layout (WP-C of `docs/LEAN_V5Z_PLAN.md`)

`docs/ZK_PLAIN_WHIR.md` §3 on `V5zCore`'s plain WHIR view, for `haLayout (e + 7)` (`W = haLayout 26`).

| File | What |
|---|---|
| `Steer.lean` | abstract `K ⊂ E`: independent forms take every value (`pairing_surjective`); steering by `K`-relations through the conjugates' annihilator (`steer`, `steer_pairing`: stages 1 and 3); lanes with prescribed values on `Y` and a zero combination (`exists_lanes`: stage 2) |
| `Cells.lean` | a table of `e + 7` variables by its cells `(x, h, u)`: `eval_cells'`, `leaf_cells` (rows as `A_u(y) + Ŵ_e(y) B_u(y)`), `fold₁_eq_zero`; the layout's maps by cells (`cell_dataOf`, `cell_maskOf`) and a mask with any cells (`mkMask`) |
| `Construction.lean` | the conditions `NCondsAt` ((N0)–(N5) as rank conditions), `BlockSpan`; `stage1`, `stage3`, `assemble`; **`cancels`** (`NConds c p → (haLayout (e+7)).Cancels c p`), `wLayout_cancels`; **`blockFree`** ((V5)); **`masksInvisible`** |
| `Interp.lean` | (N0) outright: lanes of `e` bits interpolate on `≤ 2^e` points (`interp_of_card`, by mumbai's `range_msgPoly` and Lagrange); `qset_interp` (`nq ≤ 2^e`), `qset_insert_interp` |
| `Axioms.lean` | the axiom checks |
-/
