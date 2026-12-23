-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Soundness5.Extractor
import Soundness5.Security
import Soundness5.VH
import Soundness5.VHDuplex
import Soundness5.VHCost
import Soundness5.Chain
import Soundness5.Setup
import Soundness5.DExp
import Soundness5.Verifier
import Soundness5.F1
import Soundness5.Extract
import Soundness5.Game
import Soundness5.Final
import Soundness5.FinalBound
import Soundness5.Match
import Soundness5.Deployed
import Soundness5.SigmaAgree
import Soundness5.End
import Soundness5.SigmaEq
import Soundness5.SigmaEqEnd

/-!
# `Soundness5` (WP-M of `docs/LEAN_V5Z_PLAN.md`): v5c's knowledge soundness end to end

* `Extractor.lean`: v5c's extractor (`PcsQuotient5.extractor5`, computable).
* `Security.lean`: the setup, the verifier, the experiment, `KnowledgeSoundness5`.
* `VH.lean`, `VHDuplex.lean`, `VHCost.lean`: the verifier and the setup with Keccak-256 a call
  (`reduceWithH5`, `verifyWithH5`, `setupWithH5`), their discipline (`disc_verifyWithH5`) and block counts
  (`cost_verifyWithH5`: `verifierPermCalls5 = 7 + 3 vOpen`; `qc_setupWithH5`: `comCost 24`).
* `Chain.lean`: the wire `pcsWire5 I`; the reduction is `ComposePcs5.chainWith5` then `claimsAt5`
  (`reduceWithH5_eq_chain5`).
* `Setup.lean`: the index's column `wcol5`; `SoundPcs`'s setup of it is v5c's (`setupPcs_eq5`).
* `DExp.lean`: the transfer's game is bounded by `SoundPcs5.dExp5` for any event on the protocol state and the
  verdict (`map_dExp5`, `le_dExp5`).
* `Verifier.lean`: the verifier is `dExp5`'s chain and three gated openings (`verifyWithH5_eq_contD5`), or rejects
  (`verifyWithH5_reject`).
* `SigmaEq.lean`: the two transcriptions of the padded wiring are equal, proved by program reasoning on the loop,
  generic in the circuit (`SigmaEq.paddedSigma_eq`; deployed: `PcsQuotient5.paddedSigma_agree`).
* `SigmaEqEnd.lean`: so the soundness index is the Statement's (`V5z.halfCircuit22_eq`), and `V5z.knowledgeSoundness`
  at `HalfCircuit.of (membership 22)` (`V5z.knowledgeSoundness_statementIndex`).
-/

/-- info: 'PcsKS5.reduceWithH5_eq_chain5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsKS5.reduceWithH5_eq_chain5

/-- info: 'PcsKS5.verifyWithH5_eq_contD5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsKS5.verifyWithH5_eq_contD5

/-- info: 'PcsKS5.verifyWithH5_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsKS5.verifyWithH5_reject

/-- info: 'PcsKS5.le_dExp5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsKS5.le_dExp5

/-- info: 'PcsKS5.setupPcs_eq5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsKS5.setupPcs_eq5

/-- info: 'PcsKS5.VH.cost_verifyWithH5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsKS5.VH.cost_verifyWithH5

/-- info: 'PcsKS5.VH.disc_verifyWithH5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsKS5.VH.disc_verifyWithH5

/-- info: 'PcsKS5.VH.simulateQ_verifyWithH5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsKS5.VH.simulateQ_verifyWithH5
