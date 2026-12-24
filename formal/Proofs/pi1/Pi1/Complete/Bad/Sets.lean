-- New here: π1's bad edges and their counts.
module

public import Pi1.Complete.Bad.Sets.Count
public import Pi1.Complete.Bad.Sets.Window
public import Pi1.Complete.Bad.Sets.Block
public import Pi1.Complete.Bad.Sets.Pulled
public import Pi1.Complete.Bad.Sets.Edges

/-!
# π1's bad edges

* `Count`: counting bad points by fibres, the union of two sparse sets (`sparse_or`);
* `Window`: a wide draw's challenges are three lanes each of the answer, which they determine;
* `Block`: single-block inputs (`blockOf`, `keccakStateWith_single`), at most `2^(8n)` (`cardLe_blockInput`);
* `Pulled`: fewer than `2^30` pulled tuples and degenerate `t` at the deployed shapes;
* `Edges`: the point draw's and the bus draw's bad edges (`DegenerateEdge`), sparse with `2^1439`
  (`sparse_degenerate_shape`).
-/
