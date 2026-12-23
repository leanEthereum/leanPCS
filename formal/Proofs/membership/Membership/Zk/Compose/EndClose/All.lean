module

public import Membership.Zk.Compose.EndClose.Close

/-!
# Membership v5d's zero knowledge: the last step (WP-ZK4)

* `Flat.lean`: `hybT2` and the ideal world written flat (`gameA`, `gameB`, `gameLate`; `hybT2_pr`, `ideal_pr`); the
  simulator reveals from columns with no cell (`blankColumns`).
* `Hops.lean`: `gameA` to `gameB` until the run is not good (`gameA_le`, `gameB_le`), `gameB` to `gameLate` with the
  witness's cells (`gameB_pr`, the padding draw commuted).
* `Padding.lean`: the padding rows hide the witness's columns (`gameLate_le`, `badX_le`).
* `Close.lean`: `EndClose` from the honest run's two bad events (`endClose_of`, `HonestRunGood`, `FreshS`).
-/
