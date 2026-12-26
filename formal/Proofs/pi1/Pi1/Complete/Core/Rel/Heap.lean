-- New here: the honest prover's product heap (`Spec.Pi1.Prover.heapOf`), made and right.
module

public import Pi1.Complete.Core.Rel.Heap.Tree
public import Pi1.Complete.Core.Rel.Heap.Layout
public import Pi1.Complete.Core.Rel.Heap.Place
public import Pi1.Complete.Core.Rel.Heap.Fp
public import Pi1.Complete.Core.Rel.Heap.Leaves
public import Pi1.Complete.Core.Rel.Heap.Spec

/-!
# The honest heap

`c2Of`'s first steps (`Spec.Pi1.Prover.heapOf`, then the root's check against `expectedRoot`), on a placed trace with
its facts (`TraceFacts`) and a non-degenerate `β` (`¬ BadBeta`): **`Rel.Heap.heapOf_spec`** (the heap is made and
satisfies `Rel.Heap.HeapFacts`: its size, its tree of products, every block's leaf identity `leaf · den = num` with
`den ≠ 0`, its root the state boundary's ratio) and **`Rel.Heap.heapOf_check`** (the root's check passes).

* `Tree`: `treeLevels` is `Pi1.Heap.heapOf` of its leaves (`treeLevels_getD`, `_leaf`, `_node`, `_root`);
* `Layout`: `HeapLayout.new` unfolded (`heap_eq`): the used blocks end to end from `2^d` (`blocksFrom`), then unused
  blocks to `2^(d+1)` (`unusedBlocks_mem`);
* `Place`: the blocks' values placed (`fold_inBlock`, `fold_low`, `fold_high`, `fold_prod`);
* `Fp`: the prover's fingerprints are the bus tuples' (`fingerprintAt_eq`, `memoryPrint_eq`, `bytecodePrint_eq`,
  `statePrint_eq`, `rowProduct_eq`);
* `Leaves`: each kind's leaves made and right (`leavesOf_spec`), no denominator vanishing off a degenerate `β`
  (`leafDen_ne`);
* `Spec`: the products (`prod_pushed`, `prod_pulled`) and the end theorem.
-/
