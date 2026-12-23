module

public import Membership.Zk.Compose.Reveal.Table
public import Membership.Zk.Compose.Coupling.T
public import Membership.Zk.Compose.Link.Reveal

/-!
# Membership v5d's zero knowledge: the composition (WP-M3c)

* `Reveal/`: the revealed values `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)` are exactly uniform on `E³` over
  the padding rows' words, off a set of `x`-words of probability at most `|K|^17/|K|^N` (`revealedUniform`,
  `revealedUniform_table`, `revealedUniform_lagrange`: the Lagrange basis of an additive subgroup `T' ∋ 1`).
-/
