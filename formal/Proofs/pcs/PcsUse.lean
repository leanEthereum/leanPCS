module

public import Base
public import Security.Frame
public import PcsUse.Basic
public import PcsUse.Run
public import PcsUse.Multi
public import PcsUse.Frame
public import PcsUse.Fs
public import PcsUse.Budget
public import PcsUse.Stable
public import PcsUse.Sponge
public import PcsUse.Prefix
public import PcsUse.Repeat
public import PcsUse.Couple
public import PcsUse.FrameRpm
public import PcsUse.Complete
public import PcsUse.Claim
public import PcsUse.Games
public import PcsUse.Zk.Layouts
public import LeanPcs.Zk.Masked.Instance
public import PcsUse.Cost
public import PcsUse.RawFresh
public import PcsUse.Agree
public import PcsUse.FoldChal
public import PcsUse.ChainBytes
public import PcsUse.Rate
public import PcsUse.Rate.Budget
public import PcsUse.Chain
public import PcsUse.TranscriptChain
public import PcsUse.OodChain
public import PcsUse.Honest
public import PcsUse.Opening

/-!
# PcsUse

leanPCS as the protocols use it, from `LeanPcs.theorems_hold` and leanPCS's transfer, in the statement's
random-permutation model (`Security.Rpm.Comp`, `Security.Rpm.Pr`), generic in the protocol:

* `PcsUse.Basic`, `PcsUse.Run`: recorded games (`Security.Frame.recorded` composes), the model's probabilities
  (monotone, subadditive, read in VCVio), leanPCS's verifier's calls (`verifyBytesWith_cost`);
* `PcsUse.Multi`: **several openings in one game** (`openings_extracted_idx`, `openings_extracted_lt`): every
  accepted opening's claim, of `k` chosen from the game's value, holds of the words leanPCS's extractor reads under its
  commitment from the game's log, but with probability `k · extractionBound (Q + Qpre + m · 2^15)`, the indices at
  most `m`; claims on one commitment read one set of words;
* `PcsUse.Frame`: **a frame accepted, its openings extracted** (`frame_extracted_lt`, the first `k`;
  `frame_extracted_last`, the last `k`, at most 16 claims);
* `PcsUse.Fs`: **fresh answers** (`fresh_le`): at some query of a recorded game's transcript a message gets its first
  hash answer in a bad set of at most `b` digests of the evaluations before it, or a changed answer, with probability
  at most `Q · b / 2^320 + Q² / 2^508`: the Fiat–Shamir challenges of the transcript's evaluations;
* `PcsUse.Stable`: **the words under a root are fixed when the root is known** (`wordUnder_take_eq`, off the bad
  set `stableBad`), and the extractor's words are a candidate's of that word (`pcsExtractor_mem_candidates`);
* `PcsUse.Sponge`: **hashes computed in a game are answered in its transcript**: Keccak-256 and
  SHAKE256-320 over the model's `π` are sponge runs of the transcript (`always_recorded_keccak256With`), the
  transcript's answers (`answersOf_of_run`) unless a fresh answer repeats a capacity (`capBad_le`,
  `Q · 2Q / 2^512 + Q² / 2^508`); and collisions among them: Keccak-256's (`keccak_eq_of_runs`,
  `keccakCollision_le`), SHAKE256-320's (`shake_eq_of_runs`, `shakeCollision_le`, `Q · Q / 2^320 + Q² / 2^508`);
* `PcsUse.FrameRpm`: **the frame's binding in the random-permutation model** (`statementCollision_le`): two lists of
  claims with one `pcs_statement`, both computed in a recorded game over the model's `π`
  (`always_recorded_pcsStatementWith`), with probability at most
  `Q · 2Q / 2^512 + Q · Q / 2^320 + 2 Q² / 2^508` (`h40` is SHAKE256-320: a collision of it, or of a capacity);
* `PcsUse.Complete`: **an honest opening is accepted, however late it is verified** (`honestOpening_accepted`,
  bound `completenessBound`), and **an honest commitment extracts to its words** (`honest_extracted`: leanPCS's
  extraction at a uniform point, its completeness and Schwartz–Zippel);
* `PcsUse.Claim`: a claim's bytes decode to the claim (`decodeClaim_claimBytes`), so the verifier on them is the
  verifier on the claim (`verifyBytesWith_claimBytes`);
* `PcsUse.Games`: a protocol's experiment as a recorded game (`recorded_seq`: a recorded setup and a recorded
  adversary are one recorded game, the logs one after the other; `Pr_run_recorded`), and the calls
  (`queryCostAtMost_recorded`, `honestCommitment_cost`: `2^40`);
* `PcsUse.Zk.Layouts`: what the membership proof's `W` and `T` layouts must satisfy to be masked layouts
  (`ZkLayout`) of leanPCS's zero-knowledge chain (`LeanPcs.Zk.Masked`), which membership's zero knowledge composes;
* `PcsUse.Chain`: Keccak-256 runs in a transcript (leanPCS's out-of-domain coordinates: runs, challenges, their bad
  sets), and costs;
* `PcsUse.TranscriptChain`: the PIOPs' Fiat–Shamir chain (`Spec.Chain`, 40-byte states): runs, counting answers
  by their challenges and states (generic in the draw), the bad states (`2|H| + 1` digests), births in order;
* `PcsUse.OodChain`: the out-of-domain answer along a Fiat–Shamir chain, generic in the answers (membership's digests,
  π1's rate blocks): the extracted words are the chain's choices (`mem_survOf`) off three events, counted
  (`ncard_oodBad_le`, `ncard_lateBad_le`, paid by a potential);
* `PcsUse.Honest`: what the completeness proofs share: honest runs through monad morphisms and at a function for the
  permutation (`bridge`), staged games and their stops (`AlwaysE`, `AlwaysR`, `CostE`);
* `PcsUse.Opening`: **a staged game's honest opening is refused with probability at most `completenessBound`**
  (`openingGame_le`, `openingGameD_le`: its shape chosen by the run, the game stopping without the opening or not);
* `PcsUse.Agree`: on a capacity-fresh transcript, honest commitments, openings and the verifier return their run over a
  function agreeing with the transcript (`always_recorded_commitH_agree`, `always_recorded_verifyFoldsH_agree`);
* `PcsUse.Cost`: leanPCS's prover's calls, level by level (`levelsCost`);
* `PcsUse.Couple`: two runs coupled step by step (`Pr_interp_le`);
* `PcsUse.FoldChal`: an opening's fold challenges are duplex challenges of the transcript
  (`always_recorded_verifyFoldsH`); `PcsUse.RawFresh`: fresh answers of the permutation along a duplex
  (`rawFresh_le`);
* `PcsUse.Prefix`: extraction from a prefix of a log (`pcsExtractor_prefix`); `PcsUse.Repeat`: calls that repeat
  earlier ones change no extraction (`pcsExtractor_insert`).
-/
