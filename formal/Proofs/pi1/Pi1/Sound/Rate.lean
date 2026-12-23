-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Rate.Defs
public import Pi1.Sound.Rate.Unique
public import Pi1.Sound.Rate.Fresh
public import Pi1.Sound.Rate.Run
public import Pi1.Sound.Rate.Count
public import Pi1.Sound.Rate.Chals

/-!
# The freshness of a Keccak-256 sponge's whole rate

π1's wide draws (`Spec.Pi1.KeccakChannel.sampleWideWith`) read up to five challenges from Keccak-256's rate after its
last permutation, bytes `8 + 24 k` to `32 + 24 k`, beyond the 320-bit digest `PcsUse.fresh_le` covers. In the
random-permutation model the whole rate of a fresh path end is fresh: the two-oracle simulator answers the query
completing a message's path with the random oracle's digest and uniform bits for the rest (`Common.rootedAnswer2`).

* `Rate.Defs`: a transcript's rate evaluations and answers (`rateEvals`, `rateAnswersOf`: the rate block of each
  rooted path's end, a digest part of 40 bytes and 96 more), their digests `PcsUse`'s (`answersOf_eq_map`); the
  rate's bytes (`rateOf`) and a wide draw's challenge read off it (`chalAtRate`).
* `Rate.Unique`: on every replay, one chain a block list (`chainInv_replay`), so a message's rate evaluations agree
  and are its answer (`rateAnswersOf_of_mem`), and an answer is kept by every longer transcript
  (`rateAnswersOf_take_le`).
* `Rate.Fresh`: **`freshRate_le`**: in a recorded game of at most `Q` calls, a message gets its first rate answer in a
  bad set of at most `b` rate blocks (of the rate evaluations before and the message) with probability at most
  `Q · b / 2^1088 + Q² / 2^508`.
* `Rate.Run`: a wide draw computed in a game is a sponge run of its transcript (`always_recorded_keccak256RateWith`),
  its bytes the run's end rate (`rateBytes_state_symm`), which is the transcript's rate answer unless a step is
  capacity-bad (`rateAnswersOf_of_run`, `PcsUse.capBad_le`).
* `Rate.Count`: the rate blocks whose `count ≤ 5` challenges fall in a set of `c` tuples are at most
  `c · 2^(1088 − 192 count)` (`card_chals_le`); with `freshRate_le`, a fresh wide draw of `1 ≤ count ≤ 5`
  challenges falls in a set of at most `c` tuples with probability at most `Q · c / 2^192 + Q² / 2^508`
  (`Rate.Chals`, `freshChals_le`).
-/
