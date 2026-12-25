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
public import Pi1.Complete.Core.Flock.Form
public import Pi1.Complete.Glue.Pieces
public import Pi1.Complete.Glue.Terms
public import Pi1.Complete.Glue.Placed

/-!
# π1-rec4's deterministic core, assembled

**`Pi1.Complete.Glue.coreFacts_of_pieces : CorePieces → CoreFacts Bad`**: the deterministic core of π1-rec4's
completeness (`CoreFacts`) from its pieces (`CorePieces`, `Glue/Main.lean`):
the honest trace's facts, the relations at `t`, `C2`'s layout, the claims' order, Flock's completeness, the verifier's
prefix on the honest stream (`PrefixRun`), the batch reading Flock's ring switch and every term, the terms well
placed, the stacks' sizes. `Bad` (`Glue/Main.lean`) is a degenerate bus draw (`BadBetaAt`: `BadBeta` of the honest
trace) or a degenerate point draw for the slots (`BadYAt`).

* `Defs`: the honest run's stages (`StagesA`, `Stages`: the writer cut at the verifier's reads, `front_eq`, `back_eq`),
  the honest relations and output, the pieces' statements;
* `Writer`: the writer's phases extend a written stream (`Ext`);
* `Stages`: the stages exist (`stagesA_of`, `stages_of`), the shapes are valid;
* `Back`: the prover's combined claims (`combinedOn_eq`), the batch (`relReads_of`, `batch_of`);
* `Prover`: the staged prover at `g` opens `C1`, `C2`, the setup (`proveAt_eq`);
* `Verify`: the verifier at `g` accepts the honest stream (`verifyWith_honest`);
* `End`: the claims are the openings' (`claims_eq`), and the core (`coreFacts_of_pieces`);
* `Prefix`: the verifier's prefix on the honest stream (`prefixRun_of`: `PrefixRun` from `FlockComplete` and the
  evaluated `readsAgree`);
* `FlockForm`: the form of Flock's prover's output (`flockProve_form`);
* `Pieces`: the pieces filled, the relations at `t` and the batch's reading taken as hypotheses (`corePieces_of`);
* `Terms`: the batch reads the honest relations' terms once they are placed (`termsRead_of`);
* `Placed`: the terms are placed (`termsPlaced`), so the core from the relations at `t` alone (`coreFacts_of_rel`).
-/
