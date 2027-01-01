-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Moved here from `Pi1/Sound/Rate` (π1's, now
-- every chain's wide draws).
module

public import PcsUse.Rate.Defs
public import PcsUse.Rate.Unique
public import PcsUse.Rate.Fresh
public import PcsUse.Rate.Run
public import PcsUse.Rate.Count

/-!
# The freshness of a chain sponge's whole rate

A chain's wide draws (π1's `Spec.Transcript.KeccakChannel.sampleWideWith`, membership's `(t, r)`) read up to five challenges
from the sponge's rate after its last permutation, bytes `16 + 24 k` to `40 + 24 k`, beyond the 320-bit digest
`PcsUse.fresh_le` covers. In the
random-permutation model the whole rate of a fresh path end is fresh: the two-oracle simulator answers the query
completing a message's path with the random oracle's digest and uniform bits for the rest
(`LeanPcs.Common.rootedAnswer2`).

* `Rate.Defs`: a transcript's rate evaluations and answers (`rateEvals`, `rateAnswersOf`: the rate block of each
  rooted path's end, a digest part of 40 bytes and 96 more), their digests `PcsUse`'s (`answersOf_eq_map`); the
  rate's bytes (`rateOf`) and a wide draw's challenge read off it (`chalAtRate`).
* `Rate.Unique`: on every replay, one chain a block list (`chainInv_replay`), so a message's rate evaluations agree
  and are its answer (`rateAnswersOf_of_mem`), and an answer is kept by every longer transcript
  (`rateAnswersOf_take_le`).
* `Rate.Fresh`: **`freshRate_le`**: in a recorded game of at most `Q` calls, a message gets its first rate answer in a
  bad set of at most `b` rate blocks (of the rate evaluations before and the message) with probability at most
  `Q · b / 2^1088 + Q² / 2^508`.
* `Rate.Run`: a draw computed in a game is a sponge run of its transcript (`always_recorded_chainRateWith`),
  its bytes the run's end rate (`rateBytes_state_symm`), which is the transcript's rate answer unless a step is
  capacity-bad (`rateAnswersOf_of_run`, `PcsUse.capBad_le`).
* `Rate.Count`: the rate blocks whose `count ≤ 5` challenges fall in a set of `c` tuples are at most
  `c · 2^(1088 − 192 count)` (`card_chals_le`): the count `freshRate_le` takes for a wide draw of `1 ≤ count ≤ 5`
  challenges.
-/
