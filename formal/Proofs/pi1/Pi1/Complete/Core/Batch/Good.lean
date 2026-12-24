-- New here: the side conditions of the batch's end on the honest claims (WP-π1c, core fork D4).
module

public import Pi1.Complete.Core.Batch.Good.Combine
public import Pi1.Complete.Core.Batch.Good.Twist
public import Pi1.Complete.Core.Batch.Weights
public import Pi1.Ids.EvalShapes
public import Pi1.Complete.Core.Batch.Good.Sizes
public import Pi1.Complete.Core.Batch.Good.Layouts
public import Pi1.Complete.Core.Batch.Good.Honest
public import Pi1.Complete.Core.Batch.Good.Qflock

/-!
# The batch's side conditions on the honest claims

* `Good/Combine.lean`: a combined claim's term comes from one of its relations' terms, with its column and twist, at
  that term's merged point (`combineE_originT`);
* `Good/Twist.lean`: the relations at `t` are untwisted but Flock's ring-switch relation, their slots `SHA3`'s lanes'
  below `2^11` (`relsAt_twist_slots`, given the evaluated `slotsCheck`);
* `Good/Terms.lean`: **`termGood_relsAt`**, every term of the relations' combined claims read as written (fork D2's
  `TermGood`), and **`weightsOnCube_relsAt`**, fork D2's `WeightsOnCube` for them at a deployment in scope.
-/
