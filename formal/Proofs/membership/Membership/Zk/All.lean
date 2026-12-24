module

public import Membership.Zk.W.Deployed
public import Membership.Zk.T.Req
public import Membership.Zk.Compose.All

/-!
# Membership v5d's zero knowledge

* `W/`: `W`'s pruned masked layout (`Spec.Membership.wTable`) as a `ZkLayout`, and the facts of
  leanPCS's zero-knowledge proof for it (Lemma 3′ of `docs/membership.md` §6.4): `W.w_layoutReq`,
  `W.w_zeroKnowledge`.
* `T/`: `T`'s pruned masked layout (`Spec.Membership.tTable`, masks at `r = 9`) likewise (Lemma 6′):
  `T.t_layoutReq`, `T.t_zeroKnowledge`.
* `Compose/`: the composition, from the layouts' steps and the revealed values uniform by the padding rows to
  `Compose.zeroKnowledge_holds`, `Compose.zeroKnowledgePre_holds` and `Compose.zeroKnowledgeMulti_holds`.
-/
