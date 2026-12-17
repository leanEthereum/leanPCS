-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E).
import MaskBad.Count
import MaskBad.Sep
import MaskBad.Coins
import MaskBad.Bound
import MaskBad.Layouts
import MaskBad.ClaimPoints
import MaskBad.Ker
import MaskBad.Axioms
import MaskBad.Ha
import MaskBad.Split

/-!
# `MaskBad` (WP-E of `docs/LEAN_V5Z_PLAN.md`): the opening's coins in the bad sets of Lemmas 3 and 6

| File | What |
|---|---|
| `Count.lean` | counts over coin spaces: fibers, blocks, union bound; Schwartz–Zippel for multilinear extensions |
| `Sep.lean` | `InK`, `Conj`; Lemma 4 (b)'s separations for (N3), (N5) (`separated_linePts`), (N4)'s high bits, the dense groups |
| `Coins.lean` | `OpenCoins` as one function space; one-coordinate counts (`|K|`, `3`, `1`, polynomial roots) |
| `Bound.lean` | `Shape`, `Good` (the coordinate conditions), `badA`, `card_not_good`; (N4)'s `U` (`Uof`) |
| `Layouts.lean` | `W`'s and `T`'s shapes (deployed `m = 1`; `m ≤ 2`), `GoodW`, `GoodT`, consequences, `9 / 2^128`, `17 / 2^128` |
| `Ker.lean` | `GoodT → KConds` (WP-D), `interp` outright, `tLayout_badBound_deployed` |
| `Ha.lean` | `GoodW → NCondsAt`, `BlockSpan` (WP-C), `wLayout_badBound_deployed` |
| `ClaimPoints.lean` | (N2) at v5z's linearized claim points: off `s ∈ K` (`2^-128`) |
| `Axioms.lean` | the axiom checks |
-/
