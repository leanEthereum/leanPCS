module

public import PcsUse
public import KeccakVmProofs
public import Security.Pi1
public import Pi1.Graph.Main
-- π1's code-level link (fork B)
public import Pi1.Sound.Code.Rounds
public import Pi1.Sound.Code.Sumcheck
public import Pi1.Sound.Code
-- WP-π1s: knowledge soundness
public import Pi1.Sound.Statement
public import Pi1.Sound.Game
public import Pi1.Sound.Pcs
public import Pi1.Sound.End
-- The round-by-round algebra (WP-π1s, fork D2): the heap, the rounds.
public import Pi1.Heap.Deployed
public import Pi1.Heap.Honest
public import Pi1.Heap.LeanIsa
public import Pi1.Rounds.RecStatement
public import Pi1.Rounds.Bus
public import Pi1.Rounds.Mle
public import Pi1.Rounds.Batch3
public import Pi1.Rounds.Draws
-- Flock's soundness (WP-π1s, fork D1)
public import Pi1.Flock.Core.All
public import Pi1.Flock.Keccak.Setup
public import Pi1.Sound.Rate
public import Pi1.Flock.Bridge
-- WP-π1s fork D1, part 2
public import Pi1.Rounds.BusSq
public import Pi1.Rounds.RingSplit
public import Pi1.Flock.Uni.Catch
public import Pi1.Flock.Uni.Transcription
public import Pi1.Flock.Keccak.Terminal
-- The Fiat–Shamir chain of n rounds (WP-π1s, fork E).
public import Pi1.Sound.Chain.Defs
public import Pi1.Sound.Chain.Count
public import Pi1.Sound.Chain.Core
public import Pi1.Sound.Chain.Words
public import Pi1.Sound.Chain.Main
public import Pi1.Sound.Chain.Bound
public import Pi1.Sound.Chain.Sound
-- WP-π1s2 fork DECODE: C1's words as the Keccak VM's stack, RelK, decode.
public import Pi1.Stack
-- π1's instance of the chain (WP-π1s2)
public import Pi1.Sound.Link
public import Pi1.Sound.Inst
public import Pi1.Sound.Code.Out
-- WP-π1s2, fork PIOP: the round-by-round PIOP, its identity model, the last link.
public import Pi1.Piop

/-!
# Pi1

π1-rec4's proofs (WP-π1, WP-π1c fill it).

**The recorded graph = the verifier** (`Pi1.Graph`): `Spec.Pi1.record shape setup` run on a stream
(`Graph.runWith`, `Graph.run`) gives the claims `Spec.Pi1.verifyWith` (`verify`) gives, for every valid shape, over
any permutation of the identity monad, on every stream with no merge hazard (`Pi1.Graph.graph_eq_verifier`,
`graph_run_eq_verifyWith`, `graph_run_eq_verify`; `NoMergeHazard`: the paired run, `same` by value, records
`record`'s graph). The Rust's recorded graphs at the reference and benchmark shapes are `record`'s
(`GraphsAgree`, evaluated by `lake exe pi1-differential`), so they too run to the verifier's claims
(`data_graph_run_eq_verify`, `data_graph8_run_eq_verify`).

The proof is a simulation (`Pi1.Graph.SimAt`, `SimG`): the verifier is generic in its channel (`Spec.Pi1.Channel`), so
one run pairs the recorder's nodes with their values on the stream (`PM`), and every function of the verifier is
simulated by the verifier on `E` (`sim_*`, by the tactics of `Pi1.Graph.Tactic`), `reduce` included (`sim_reduce`);
the claims' bytes are compared in `Pi1.Graph.Bytes` and `claims_eq`.

**Knowledge soundness, in progress** (`Pi1.Sound`). The proof targets `Security.Pi1.KnowledgeSoundness`
for the extractor `Pi1.Sound.extractor` (it reads `C1`’s commitment off the stream), on 32-byte public inputs. The experiment is a game with openings (`experiment_eq`, capped to 32-byte inputs:
`Pr_capped`); its PCS layer is bounded (`Pr_openingsBroken_le`, `Pr_setupNotExtracted_le`); and
`knowledgeSoundness_of` gives `KnowledgeSoundness` from the verifier's calls (`VerifierCost`), the rounds' bound
(`RoundsBound`: π1-rec4's round-by-round soundness through the code link and the Fiat–Shamir chain) and the
arithmetic. The rounds' parts ported so far: the round-by-round framework, the heap's bus, sumchecks, narrow and
paired rounds, π1-rec3's batch (`Pi1.Rounds`, `Pi1.Heap`), Flock's generic soundness and the Keccak-f block's setup
(`Pi1.Flock`), the verifier's structured terminal on `E` equal to `KeccakFlock`'s and to its bilinear form
(`Pi1.Flock.structuredTerminal_eq`, `structuredTerminal_eq_bilinear`), and the freshness of a Keccak-256 sponge's whole rate for the wide draws (`Pi1.Sound.Rate`).

The Fiat–Shamir chain theorem for `n` rounds (`Pi1.Sound.Chain.Pr_lostWon_le`): in a game of at most `Q` calls, a
chain of the transcript lost at its start and won at its end, for the words `pcsExtractor` reads under its
commitments, has probability at most `chainBound`, from the round-by-round PIOP's counts and leanPCS's level-0 lists.

The code link's toolkit (`Pi1.Sound.Code`): runs of `ChannelM`, observational equality up to the zeros' order,
chain programs on Spec's channel (`runW`), π1-rec4's rounds (`rounds`, `layout`), the sumcheck read as rounds
(`sumcheckDrawn_eq`).

Not yet here: the code link itself (`reduce` as `runW`), π1's instance of the chain (its `ChainSpec`), the identity
model, the narrow rounds' count, completeness.
-/
