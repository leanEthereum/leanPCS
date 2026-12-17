-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import PcsBridge5.Cells
import PcsBridge5.Basic
import PcsBridge5.Read
import PcsBridge5.Claims

/-!
# `PcsBridge5` (WP-M of `docs/LEAN_V5Z_PLAN.md`): v5z's claims as `formal/Kc5`'s decision

* `Cells.lean`: `W`'s data and cells read off its table (`dataOfW5`, `cellsOfW5`, computable), the deployed half
  circuit (`halfCircuit22`).
* `Basic.lean`: a coordinate inserted anywhere (`mle_insertNth`), lists with an element inserted (`getD_insert`),
  columns as `K`-tables (`colK`, `colEval_eq`).
-/
