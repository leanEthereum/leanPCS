<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `PlainZkTable`: one plain WHIR opening of a masked table

The single-table layer of v5z's zero knowledge ([`docs/ZK_PLAIN_WHIR.md`](../../docs/ZK_PLAIN_WHIR.md) §3, §9.2): `W`
in the `h, a` layout (`2^26` words) and `T` in the kernel layout with partner lanes (`2^28` words), committed and
opened once by leanerVM `mumbai`'s plain WHIR prover over the random permutation (leanVM `c445e3d5`'s WHIR, the PCS
before leanPCS; the deployed v5z opens with leanPCS, not modelled yet:
[`docs/membership/V5Z160.md`](../../docs/membership/V5Z160.md) §9). `ZK5End`'s single-table statement
`AdaptOne` (the claim chosen after the commitment) is proved from these pieces; the end theorems are in
`formal/V5z/V5z/End.lean`.

| Files | What |
|---|---|
| `Compose`, `LeafErr`, `Theorems`, `Numbers`, `PairCoins` | one opening as a game of level 0's leaves (`Game`, `merkleTerm`), the chain of Merkle hybrids (`openingZK_of_game`, at Keccak-f[1600]: four calls a 512-byte leaf); the leaves' collisions averaged over the mask (`expect_leafErr_le`); (N2) at the claim point (`N2W`, `N2T`), `PairCoinsW`, `PairCoinsT` from the bad coins' counting |
| `PrefixDefs`, `PrefixHist`, `PrefixWhir`, `CoupleTrace`, `CoupleBad`, `BadProb`, `BadSplit` | table games read off the table, prefix views and the frozen data oracle; WP-H's history sets from a prefix view (`histAt_freeze`); Lemma 2 on the hybrid (`freeze_hyb_eq`); the bad-coin swap (`real_le_freeze_add`) and the bad steps' probability (`badProb_repW`, `badProb_repT`) |
| `Represent`, `RepresentReplay`, `RepresentRun` | the opening experiment as WP-H's real game: the prover as a data oracle replaying itself after the leaf digests |
| `AdaptGame`, `AdaptRep`, `AdaptRepRun` | the adaptive opening (`adaptOpenExp`: from the edges `E₀`, the claim chosen by `mid` after the commitment, `post` after the opening) as a two-phase table game (`adaptOpenExp_represents`, the flagged runs from `E₀`, `adaptGame_queries`) |
| `CoinsDefs`, `CoinsAlt*`, `CoinsCompose` | the opening's coins (out-of-domain point, `λ`, the lane challenges, the query squeezes) as a computation with tracked queries (`coinsC`); the ideal run's coins uniform but for the proof of work's failure (`δfail ≤ 2^-256`); the cost of the tracked queries (the Merkle trees' top calls, the middle, the tail and the proof of work); from a start state `E₀` (`CoinsAltLazyE0`) |
| `Flag*` | the honest opening's stream of calls on a feed (`hflag`'s facts) |
| `Emulate` | programming is a private lookup, up to collisions (`close_prog_emulate`, `close_emulate_prog`) |
