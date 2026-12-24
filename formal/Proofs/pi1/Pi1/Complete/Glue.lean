-- New here: π1-rec4's deterministic core, assembled from its pieces.
module

public import Pi1.Complete.Glue.Defs
public import Pi1.Complete.Glue.Writer
public import Pi1.Complete.Glue.Main
public import Pi1.Complete.Glue.Stages
public import Pi1.Complete.Glue.Back
public import Pi1.Complete.Glue.Prover
public import Pi1.Complete.Glue.Verify
public import Pi1.Complete.Glue.End
public import Pi1.Complete.Glue.Prefix
public import Pi1.Complete.Glue.FlockForm
public import Pi1.Complete.Glue.Pieces
public import Pi1.Complete.Glue.Terms
public import Pi1.Complete.Glue.Placed

/-!
# π1-rec4's deterministic core, assembled

**`Pi1.Complete.Glue.coreFacts_of_pieces : CorePieces → CoreFacts Bad`**: the deterministic core of π1-rec4's
completeness (fork P's `CoreFacts`) from its pieces (`CorePieces`, `Glue/Main.lean`), each another fork's statement:
the honest trace's facts, the relations at `t`, `C2`'s layout, the claims' order, Flock's completeness, the verifier's
prefix on the honest stream (`PrefixRun`), the batch reading Flock's ring switch and every term, the terms well
placed, the stacks' sizes. `Bad` (`Glue/Main.lean`) is a degenerate bus draw (`BadBeta` of the honest trace) or a
degenerate point draw (`BadT`).

* `Defs`: the honest run's stages (`StagesA`, `Stages`: the writer cut at the verifier's reads, `front_eq`, `back_eq`),
  the honest relations and output, the pieces' statements;
* `Writer`: the writer's phases extend a written stream (`Ext`);
* `Stages`: the stages exist (`stagesA_of`, `stages_of`), the shapes are valid;
* `Back`: the prover's combined claims (`combinedOn_eq`), the batch (`relReads_of`, `batch_of`);
* `Prover`: the staged prover at `g` opens `C1`, `C2`, the setup (`proveAt_eq`);
* `Verify`: the verifier at `g` accepts the honest stream (`verifyWith_honest`);
* `End`: the claims are the openings' (`claims_eq`), and the core (`coreFacts_of_pieces`).
* `Prefix`: the verifier's prefix on the honest stream (`prefixRun_of`: `PrefixRun` from `FlockComplete` and the evaluated
  `readsAgree`).
-/
