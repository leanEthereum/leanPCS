-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import SoundPcs5.Deployed5
import SoundPcs5.Tables5
import SoundPcs5.Trace5
import SoundPcs5.Final5
import SoundPcs5.Bound5

/-!
# `SoundPcs5` (WP-M of `docs/LEAN_V5Z_PLAN.md`): v5z's deployed composition of the EIP's PCS claims

Knowledge soundness of v5z's deployed verifier (two commitments `W` (`26` variables) and `T` (`28`), each a root and
its out-of-domain answer; the index (`24`); three one-point PCS openings) in leanerVM `mumbai`'s two-oracle model,
for any read of the claims as `formal/Kc5`'s decision: **`SoundPcs5.knowledgeSoundness_deployed_pcs5_of`**. The
generic pieces of `formal/SoundPcs` (the opening interface, the setup, the stages, the pins) are reused.

* `Deployed5.lean`: the run (`withSetup5`, `S05`, `DA5`, `claimsD5`, `inW5`, `inσ5`, `inT5`, `dExp5`), the events
  (`EW5`, `Eσ5`, `ET5`, `EBn5`, `AccD5`) and their bounds;
* `Tables5.lean`: `W`'s size, `26` variables (`adm26`, `listHi_choose_26`, `δc_26 ≤ 2^-166`);
* `Trace5.lean`: the claims as F1's decision (`ClaimsMatch5`), `BreaksD5`, the trace (`trace_dExp5`);
* `Final5.lean`: **`knowledgeSoundness_deployed_pcs5_of`** and its bound `deployedBound5`;
* `Bound5.lean`: `deployedBound5_le`: `deployedBound5 Q ≤ (Q + 2^21) · 2^-126` for `Q + 2^21 ≤ 2^100`.
-/

/-- info: 'SoundPcs5.knowledgeSoundness_deployed_pcs5_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SoundPcs5.knowledgeSoundness_deployed_pcs5_of

/-- info: 'SoundPcs5.deployedBound5_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SoundPcs5.deployedBound5_le

/-- info: 'SoundPcs5.trace_dExp5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SoundPcs5.trace_dExp5

/-- info: 'SoundPcs5.δc_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SoundPcs5.δc_26
