module

public import Membership.Zk.Compose.End.Pre

/-!
# Membership v5d's zero knowledge: the end-to-end composition (WP-ZK3)

* `Sim.lean`: the simulator (`memSimulator`) from a witness-free prover of the game, and its ideal world
  (`idealWorld_toProbComp`).
* `Games.lean`: the hybrids, as environments of leanPCS's one-opening steps around `W` (`envW`) and `T` (`envT`).
* `Ideal.lean`: the simulator's proof (`fakeProof`), the simulator (`simulator`) and its ideal world as a game
  (`idealGame`, `ideal_Pr`).
* `Boundary.lean`: the end of `W`'s hybrids is the start of `T`'s (`boundary_eq_with`).
* `Steps.lean`: leanPCS's steps for `W` and `T` (`layout_close`), the other steps as statements (`RealClose`,
  `BoundaryEq`, `EndClose`, `EnvCost`), and zero knowledge from them (`zeroKnowledge_of_steps`).
* `Pre.lean`: zero knowledge with a pre-proof phase from the same steps (`zeroKnowledgePre_of_steps`).
-/
