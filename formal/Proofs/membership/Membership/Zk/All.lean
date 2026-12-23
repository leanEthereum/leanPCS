module

public import Membership.Zk.W.Deployed
public import Membership.Zk.T.Req
public import Membership.Zk.Compose.All

/-!
# Membership v5d's zero knowledge (WP-M3)

* `W/`: `W`'s pruned masked layout (`Spec.Membership.wTable`) as a `ZkLayout`, and the facts of
  leanPCS's zero-knowledge proof for it (Lemma 3′ of `docs/night/mmask.md`): `W.w_layoutReq`,
  `W.w_zeroKnowledge`.
* `T/`: `T`'s pruned masked layout (`Spec.Membership.tTable`, masks at `r = 9`) likewise (Lemma 6′):
  `T.t_layoutReq`, `T.t_zeroKnowledge`.
* `Compose/`: the composition (WP-M3c): the revealed values uniform by the padding rows.
-/
