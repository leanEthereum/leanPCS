-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-D).
import MaskKer.Basic
import MaskKer.Algebra
import MaskKer.Construction
import MaskKer.Bridge
import MaskKer.C2
import MaskKer.Lemma6
import MaskKer.Axioms

/-!
# `MaskKer`: Lemma 6 for `T`'s kernel layout with partner lanes (WP-D of `docs/LEAN_V5Z_PLAN.md`)

`docs/ZK_PLAIN_WHIR.md` §9 for `V5zCore.tLayout` (`kerLayout`, `2^28` words) and `V5zCore.View`'s level-0 view
(mumbai's honest WHIR opening): under the coin conditions `KConds` ((N1)–(N5) at `d − 2`, (K2'), `⟨e_z, κ⟩ ≠ 0`,
the lane lines' two points) and the constants' (C1), (C2) (proved: `eκ_kerPoint`, `c2_ofBits_ne_zero`),
every data difference the claim reads as zero is cancelled in the view by mask coordinates (`tLayout.Cancels`), and
every first block of an unopened leaf is set by a mask the view does not see (`tLayout.BlockFree`). The masks are
`kerLayout.maskOf r`: they lie in the deployed sparse `M` (§9.4; in-lane positions `< 2^11 = 2^(r+3)` outside the
groups `0–3`, the space for one out-of-domain answer, `layout::MASK_RUN`) by construction (`InM`, `exists_maskOf`).
The theorems hold for any number `m` of out-of-domain points; (N4) is where `m` and the support meet (for `m = 1`
three position bits above `r` suffice; `m = 2` would need `2^(r+5)`, another layout).

| File | What |
|---|---|
| `Basic.lean` | `T` as a grid (`Pos × Slot × Lane`, `idx`, `toGrid`, `ofGrid`); `κ`; `M` on the grid (`InM`); the view's functionals `f1`, `rowv`, `phi`, `lineV`; `c2` ((C2)'s value), `eκ` |
| `Algebra.lean` | independent rows give every right-hand side (`exists_dot_eq`); `K`-bases of `E`; the annihilator of the conjugates by `K`-relations (`exists_rel_decomp`); the functionals on `κ`-grids and odd-lane grids; `sum_rowv` |
| `Construction.lean` | `KConds`; stages 1a, 1b, 2, 3; `construct` (any grid vanishing at the claim point, any row targets) |
| `Bridge.lean` | the view read on the grid: `eval_eq`, `leaf_eq`, `f₁_eq_zero`, `view_eq_zero`; `exists_maskOf` (`M` is `maskOf`'s range) |
| `C2.lean` | (C2) = (K3a): `c2 (K.ofBits π) ≠ 0` for every `π < 2^23`, by kernel evaluation (`decide +kernel` on `K`) |
| `Lemma6.lean` | `kerPoint`'s constants ((C1), `fstar`); `KCondsAt`, `KCondsBlock`; **`cancels`**, **`blockFree`**; `masksInvisible` (`kerLayout.MasksInvisible`) |
| `Axioms.lean` | the axiom checks |
-/
