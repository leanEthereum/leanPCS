module

public import Pi1.Sound.Holds
public import Pi1.Ids
public import Pi1.Complete.Final
public import Pi1.Hazard.Defs
public import Pi1.Hazard.Safe
public import Pi1.Hazard.Game
public import Pi1.Hazard.Bound
public import Pi1.Hazard.CombineT
public import Pi1.Hazard.CombineRec
public import Pi1.Hazard.Weights
public import Pi1.Hazard.Main
public import Pi1.Sound.Code
public import Pi1.Sound.Link
public import Pi1.Sound.Rate
public import Pi1.Sound.Rate.Budget
public import Pi1.Complete.Core.Trace
public import Pi1.Complete.Core.Flock.Term
public import Pi1.Complete.Core.Flock.Lin
public import Pi1.Complete.Core.Rel.Values
public import Pi1.Complete.Core.Rel.Heap
public import Pi1.Complete.Core.Rel.Quot
public import Pi1.Complete.Core.Rel.AtT
public import Pi1.Complete.Core.Rel.Assemble.C1
public import Pi1.Complete.Core.Batch.Weights
public import Pi1.Complete.Glue
public import Pi1.Complete.Phase
public import Pi1.Complete.Bad

/-!
# π1-rec4

**Knowledge soundness** (`Pi1.Sound`): **`Pi1.Sound.knowledgeSoundness_holds :
Security.Pi1.KnowledgeSoundness (extractor LeanPcs.pcsExtractor decode)`**, with no hypothesis, at `ksBound Q` (155.98
bits): `C1`'s words, extracted by leanPCS's extractor under the commitment the stream names and decoded
(`Pi1.Sound.decode`: the memory read off `C1`'s columns, the halting step count), satisfy `Spec.KeccakVm.KvHolds`. Its
parts:

* the experiment as a game with openings and its PCS layer (`Pi1.Sound.Game`, `Pcs`, `End`: `knowledgeSoundness_of`);
* the reduction as a chain program (`Pi1.Sound.Code.reduce_obsEq`) and the verifier's calls
  (`Pi1.Sound.Inst.verifierCost`: `2^8 + 2`);
* the Fiat–Shamir chain theorem for `n` rounds (`Pi1.Sound.Chain.Pr_lostWon_le`) and π1's instance of it
  (`Pi1.Sound.Link`, `Pi1.Sound.Inst`);
* the first link (`Pi1.Sound.kvHolds_decode`, from the Keccak VM's arithmetization, `KeccakArith.kvSoundness`), the
  setup's words read back as the bytecode tuples and the addresses (`Pi1.Stack`);
* π1-rec4's round-by-round PIOP from its identity model, its errors and last link (`Pi1.Piop`, `Pi1.Rounds`,
  `Pi1.Flock`, `Pi1.Heap`), and the identity model's bridges (`Pi1.Ids`): the bus model read off `C1`, the constraint
  vectors, the identities as polynomials and at `t`, the coordinate functionals at `SHA3`'s heights (kernel-checked),
  the degrees (`2^24.5` and `2^21.9`, column by column), the relations' number (`187`, `189`), the rounds;
* the chain's sum over rounds at both reference shapes (`Pi1.Sound.hcs_of`, by the kernel, with two words a
  commitment, the sole candidate of leanPCS's level-0 list fitting its out-of-domain answer); the assembly
  (`Pi1.Sound.knowledgeSoundness_of_ids`).

**Completeness** (`Pi1.Complete`): **`Pi1.Complete.completeness : Security.Pi1.Completeness`**, with no hypothesis,
for the honest prover `Spec.Pi1.proveWith`: the staged prover and its games (the three openings accepted but with
leanPCS's completeness bound, the prover's calls `≤ 2^33`); the verifier on the honest stream phase by phase
(`Pi1.Complete.Glue`, `Phase`), from the relations at `t` (`Core.Rel.Assemble.relationsAtT`: the trace's bus and `SHA3`
copies, Flock's prover, the heap, the quotients, the reads of `C1`, `C2` and the setup, the batch); the degenerate
challenges `β` and `t` bound through the commitment's binding (`Pi1.Complete.Bad`).

**The recorded graph is the verifier, off the merge hazard** (`Pi1.Graph`, `Pi1.Hazard`):
**`Pi1.Hazard.graphOrHazard : Pi1.Hazard.GraphOrHazard`**, with no hypothesis: at the reference shapes, over every
permutation of the identity monad, wherever `Spec.Pi1.record shape setup`'s graph (what π2's circuit is compiled from)
returns claims, the verifier accepts with those claims, or the stream is a merge hazard (`HazardRun`: the verifier's
prefix completes at a root `t` of `Z_bad`). The recorder itself simulates the verifier (`Pi1.Graph.SimG`, `SimAt`: its
nodes' values on the stream are the verifier's values, unless its cursor passes the stream's end; `sim_*`, by the
tactics of `Pi1.Graph.Tactic`) on `reduce`'s code before its merges (`Pi1.Graph.sim_reduceRels`) and on the batch
(`Pi1.Graph.sim_batch`); its merges by node, read at values, are the merges by tag (`combineT`), which off `Z_bad`'s
roots give the claims of the verifier's merges by value their values and weights (`Pi1.Hazard.Tail`).
-/
