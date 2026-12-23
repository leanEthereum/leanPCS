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
-- WP-π1s3 fork BUS
public import Pi1.Ids.ZbNe
public import Pi1.Ids.Points
public import Pi1.Ids.HeapRead
public import Pi1.Ids.Layout1
public import Pi1.Ids.C1Read
public import Pi1.Ids.MainTree
public import Pi1.Ids.MainLeaf
public import Pi1.Ids.MainHeap
public import Pi1.Ids.MainOk
public import Pi1.Ids.RowPos
public import Pi1.Ids.Realize
public import Pi1.Ids.RealizeB
public import Pi1.Ids.RealizeC
-- WP-π1s3: the constraint vectors
public import Pi1.Ids.FunctionalsData
public import Pi1.Ids.Functionals
public import Pi1.Ids.Cvec
public import Pi1.Ids.BusModel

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

**Knowledge soundness, down to the identity model** (`Pi1.Sound`). The proof targets
`Security.Pi1.KnowledgeSoundness` for the extractor `Pi1.Sound.extractor` (`C1`'s words, extracted under the
commitment the stream names, decoded by `Pi1.Sound.decode`: the memory read off `C1`'s columns, the halting step
count). **`Pi1.Sound.Inst.knowledgeSoundness_of_pieces`** proves it from π1-rec4's PIOP's pieces (`Inst.Pieces`:
the identity model's bridges at each deployment in scope) and the numeric check of the chain's sum over rounds
(`chainSum ≤ 3 · 2^950`). Proved on the way, with no hypothesis:

* the experiment as a game with openings and its PCS layer (`Pi1.Sound.Game`, `Pcs`, `End`: `knowledgeSoundness_of`);
* the code link (`Pi1.Sound.Code.reduce_obsEq`: the reduction is the chain program `prog`, observationally;
  `outFacts`, `valuesCount_eq`) and the verifier's calls (`Pi1.Sound.Inst.verifierCost`: `2^8 + 2`);
* the Fiat–Shamir chain theorem for `n` rounds (`Pi1.Sound.Chain.Pr_lostWon_le`), π1's instance of it: an
  accepted run traced in the recorded game (`Pi1.Sound.Link`: `always_verify`, `chainIn_of_trace`, `always_reach`)
  and the rounds' bound from an instance (`Link.Parts`, `roundsBound_of`);
* the instance from the PIOP and the code link (`Pi1.Sound.Inst.partsOf`, `link_of`), the first link
  (`Pi1.Sound.kvHolds_decode`, via `KeccakVmProofs.soundness`), the setup's words read back as the bytecode tuples and
  the addresses (`Pi1.Stack`), the reference shapes evaluated (`Pi1.Sound.Link.Shapes`), the arithmetic
  (`Pi1.Sound.Inst.arith_le`);
* π1-rec4's PIOP from its identity model, its errors, counts and last link (`Pi1.Ids`, `Pi1.Piop`: `piop`,
  `piop_count`, `lostWon`).

Left: the identity model's bridges (`Pi1.Ids.Bridges4`, the bus model `Pi1.Piop.BusModelG`, the identities as
polynomials, `FinalBridges`; their catalog is in `Pi1.Ids.Build`), then the sum over rounds evaluated; completeness.
-/
