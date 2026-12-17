-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import ComposePcs5.Defs
import ComposePcs5.Chain5

/-!
# `ComposePcs5`: v5z's two-root chain (WP-M of `docs/LEAN_V5Z_PLAN.md`)

* `Defs.lean`: the wire (`Wire5`), the proof (`RootProof5`), the label, the chain (`chainWith5`), its inputs'
  lengths and injectivity.
* `Chain5.lean`: the bad events with the candidates pinned (`listBad5P`), the rounds (`RoundsSound5`,
  `roundsSound5_of`), each fresh query's error (`prob_listBad5P`), the trace (`trace_core5P`).
-/
