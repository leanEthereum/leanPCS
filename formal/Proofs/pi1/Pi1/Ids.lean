-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Assemble
public import Pi1.Ids.Batch.Combine
public import Pi1.Ids.Batch.Run
public import Pi1.Ids.Batch.Start
public import Pi1.Ids.Batch.WMle
public import Pi1.Ids.Batch.Weight
public import Pi1.Ids.Build
public import Pi1.Ids.Bus.Count
public import Pi1.Ids.Bus.Cvec
public import Pi1.Ids.Bus.HeapRead
public import Pi1.Ids.Bus.Model
public import Pi1.Ids.Bus.Realize
public import Pi1.Ids.Bus.RealizeBoundary
public import Pi1.Ids.Bus.RealizeTables
public import Pi1.Ids.Bus.Rel
public import Pi1.Ids.Bus.RowPos
public import Pi1.Ids.Checks.Counts
public import Pi1.Ids.Checks.DegBound
public import Pi1.Ids.Checks.Degrees
public import Pi1.Ids.Checks.Errors
public import Pi1.Ids.Checks.Nums
public import Pi1.Ids.Checks.RelCount
public import Pi1.Ids.Checks.Shapes
public import Pi1.Ids.Columns.C1Read
public import Pi1.Ids.Columns.Limbs
public import Pi1.Ids.Columns.OneLimb
public import Pi1.Ids.Columns.Points
public import Pi1.Ids.Eval.All
public import Pi1.Ids.Eval.Constraint
public import Pi1.Ids.Eval.Core
public import Pi1.Ids.Eval.Heap
public import Pi1.Ids.Eval.Kinds
public import Pi1.Ids.Eval.Main
public import Pi1.Ids.Eval.Shapes
public import Pi1.Ids.Eval.Slots
public import Pi1.Ids.Eval.Tables
public import Pi1.Ids.Eval.Y
public import Pi1.Ids.Final.Batch
public import Pi1.Ids.Final.Flock
public import Pi1.Ids.Final.Link
public import Pi1.Ids.Final.Reduction
public import Pi1.Ids.Functionals.Basic
public import Pi1.Ids.Functionals.Data
public import Pi1.Ids.Functionals.ZbNe
public import Pi1.Ids.LeafChunks
public import Pi1.Ids.Model
public import Pi1.Ids.Polys.Basic
public import Pi1.Ids.Polys.Heap
public import Pi1.Ids.Polys.Identities
public import Pi1.Ids.Polys.Leaf
public import Pi1.Ids.Polys.Main
public import Pi1.Ids.Polys.Tree
public import Pi1.Ids.Proved
public import Pi1.Ids.Read
public import Pi1.Ids.RingSwitch.Flock
public import Pi1.Ids.RingSwitch.Inner
public import Pi1.Ids.TowerNet.Target
public import Pi1.Ids.TowerNet.Tower
public import Pi1.Ids.TowerNet.Weight

/-!
# π1-rec4's identity model and its bridges

The verifier's relations on the candidates (`Model`), the model built from named bridges (`Build`) and the bridges
proved (`Proved`), the PIOP on the chain's words (`Assemble`) and a run's opened transcript (`Read`). By topic:

* `Bus`: round `0`'s bus model read off `C1` (`busModel`): the heap (`hdOf`) realizing the Keccak VM's bus, its counts,
  the constraint vectors' vanishing giving the Keccak VM's constraints (`cvec_ok`), the executed rows at the active
  rows;
* `Polys`: the identities as polynomials in `t`: digits and claims (`Basic`), the leaves, the tree, the heap, and
  round `0`'s state from them (`mainOfPolys`);
* `Columns`: the verifier's points, digits and columns on the Cantor subspaces, the layouts' limbs, `C1`'s and the
  setup's columns at the points;
* `Eval`: the relations at `t`, all zero, give every identity at `t` (`diffsEval`); the slots' points (`SlotsShort`);
* `RingSwitch`, `TowerNet`: the ring term's inner product with `C1`, Flock's claim on `q_flock` from the ring switch,
  the ring-switch target and weight in tower order (the `XOR` network);
* `Batch`: the batch's start, its sumcheck as the verifier runs it, the `ρ`-combination, the weights (multilinear);
* `Final`: the last link: Flock's transcript, the batch's state and the verifier's reduction on a completed run;
* `Functionals`: the coordinate functionals at `SHA3`'s heights, checked by the kernel; `Z_bad ≠ 0`;
* `Checks`: the numbers the kernel checks at the reference shapes: the identities' degrees, the relations' number,
  the row counts, the rounds and their errors.
-/
