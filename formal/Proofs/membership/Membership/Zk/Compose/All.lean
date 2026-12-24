module

public import Membership.Zk.Compose.Reveal.Table
public import Membership.Zk.Compose.Coupling.Deployed
public import Membership.Zk.Compose.Link.Reveal
public import Membership.Zk.Compose.End.All
public import Membership.Zk.Compose.EndClose.All
public import Membership.Zk.Compose.Real.All
public import Membership.Zk.Compose.Multi.All
public import Membership.Zk.Compose.Holds
public import Membership.Zk.Compose.Multi.Arith

/-!
# Membership v5d's zero knowledge: the composition

* `Reveal/`: the revealed values `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)` are exactly uniform on `E³` over
  the padding rows' words, off a set of `x`-words of probability at most `|K|^17/|K|^N` (`revealedUniform`,
  `revealedUniform_table`, `revealedUniform_lagrange`: the Lagrange basis of an additive subgroup `T' ∋ 1`).
* `Coupling/`: the honest prover's mask draws and the masks the layouts read from a uniform table have the same law
  (`wTable_sameLaw`, any size with `hRun ≤ 2^(inLane n − 1)`; `tTable_sameLaw`, the deployed size); with the model's
  coins (`wMasksWith_liftCoins`, `tMasksWith_liftCoins`); the committed tables are the layouts' (`toWords_wTable`,
  `toWords_tTable`).
* `Link/`: the Spec prover's revealed values are `revealedTable`'s on `T'` (`revealedAt_columns`), so the reveal step
  holds of the Spec prover (`revealed_uniform`).
* `End/`, `EndClose/`, `Real/`: the hybrids from the real world to the simulator's (`End/`), the last step
  (`EndClose/`, `endClose`) and the first (`Real/`, `realClosePre_holds`, `deployedClose_holds`).
* `Multi/`: several proofs on one state of the simulator, by a hybrid over the requests.
* `Holds.lean`: **`zeroKnowledge_holds`**, **`zeroKnowledgePre_holds`**, **`zeroKnowledgeMulti_holds`**, given the
  evaluated `wiringCheck`.
-/
