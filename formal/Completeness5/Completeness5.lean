-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Completeness5.Accept5
import Completeness5.Bad
import Completeness5.BadS
import Completeness5.Chain5
import Completeness5.Check
import Completeness5.Claims
import Completeness5.Cost5
import Completeness5.Defs
import Completeness5.Duplex5
import Completeness5.End5
import Completeness5.Experiment5
import Completeness5.Final
import Completeness5.Grinding5
import Completeness5.HashLen5
import Completeness5.HonestCells
import Completeness5.HonestQ1
import Completeness5.HonestQ2
import Completeness5.HonestQ3
import Completeness5.HonestQ4
import Completeness5.HonestQ5
import Completeness5.HonestClaims
import Completeness5.HonestH
import Completeness5.Iface
import Completeness5.ReadT
import Completeness5.ReadW
import Completeness5.Scalars
import Completeness5.ScalarsTau
import Completeness5.Staging5
import Completeness5.WithHash5

/-!
# `Completeness5`: v5z's completeness (`docs/LEAN_V5Z_PLAN.md` WP-Q)

**`PcsQuotient5.completeness5_end`** (`Final.lean`): `Completeness5 (2^-143)` (2^-166 before the conic third challenge, `Grinding5`), the honest prover (`proveWith5` on the
deployed half circuit, uniform coins) rejected by the verifier with probability at most `2^-166` in the random
permutation model, given the evaluated check `WiringCheck5` (`lake exe membership-v5z-wiring-check`: the `b`
correction's denominator is a nonzero quadratic in `α`) and Soundness5's `PaddedSigmaAgree`.

| File | What |
|---|---|
| `Defs` | the statement (`Completeness5`, `completenessExperiment5`), the two-call code, the stages, `HonestClaims5` |
| `Iface` | the honest algebra's pieces as `Prop`s |
| `HonestCells`, `HonestH`, `HonestQ1`–`HonestQ5` | the honest messages: cells, index, `h`, `q`, the `b` correction, `Kc5.Consistent5` |
| `ReadW`, `ReadT`, `Scalars`, `ScalarsTau` | the three tables at the claims' points; the verifier's scalars |
| `Claims` | `HonestClaims5` from the pieces |
| `Check`, `Bad`, `BadS` | `WiringCheck5`; the degenerate `α` (`2^24 + 4`) and `s` (`5 · 2^23 + 12`) |
| `WithHash5`, `Experiment5`, `Staging5` | the experiment with two calls, staged at `α` and `s` |
| `Chain5`, `HashLen5`, `End5` | the challenges' bound in the random-oracle model; the staged end |
| `Duplex5`, `Cost5` | the duplex discipline and `2^48` blocks (the random-permutation transfer) |
| `Accept5`, `Grinding5` | the openings accepted off the degenerate challenges; the proofs of work (`2^-304`) |
| `Final` | `completeness5_end`, `deltaV5_le` |
-/
