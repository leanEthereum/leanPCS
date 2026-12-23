module

public import Base
public import Security.Frame
public import PcsUse.Zk.Layouts
public import PcsUse.Zk.Instance

/-!
# PcsUse

leanPCS as the protocols use it (WP-P1 fills the rest).

* `PcsUse.Zk`: leanPCS's zero-knowledge proof (vendored leanVM `3f48028f`, `LeanVM/Pcs/Zk`)
  generalized to any masked layout (`ZkLayout`, namespace `LeanPcs.Zk.Masked`):
  `zeroKnowledge_holds`, one opening simulated from the claim's value given the layout's facts;
  `PcsUse.Zk.Layouts`, what the membership proof's `W` and `T` layouts must satisfy.
-/
