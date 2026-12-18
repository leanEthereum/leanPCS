<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `PlainZkTable`: Theorems 1 and 5 (WP-I)

WP-I of [`docs/LEAN_V5Z_PLAN.md`](../../docs/LEAN_V5Z_PLAN.md): one plain WHIR opening of `W` (the `h, a` layout,
`2^26` words) and of `T` (the kernel layout with partner lanes, `2^28` words) hides the data beyond the claim
([`docs/ZK_PLAIN_WHIR.md`](../../docs/ZK_PLAIN_WHIR.md) §3, §9.2), as `V5zCore.Theorem1` and `V5zCore.Theorem5`
state it (`openExp`: commitment and opening over the random permutation, uniform masks, one out-of-domain answer,
one opening, a fixed claim point; any distinguisher of `Q` calls of `π`, `π⁻¹` after it).

## The statements

```lean
theorem theorem1 [Fintype Digest] [SampleableType (Fin wLayout.maskDim → K)] {Γ : Game wLayout} {Qp : ℕ} {εc}
    (hΓ : Γ.Sound N2W ($ᵗ (Fin wLayout.maskDim → K)) Qp pBlock εc) (hpair : PairCoinsW) :
    Theorem1 N2W fun Q ↦ 2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock Qp Q + εc Q
theorem theorem5 … (hΓ : Γ.Sound N2T ($ᵗ (Fin tLayout.maskDim → K)) Qp pBlock εc) (hpair : PairCoinsT) :
    Theorem5 N2T fun Q ↦ 2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock Qp Q + εc Q
theorem two_merkleTerm_le (L) (hN : nLeaves L ≤ 2 ^ 23) (Qp Q) :
    2 * merkleTerm L (leafBound (nLeaves L)) pBlock Qp Q ≤ (2 ^ 1040)⁻¹ + (Q + Qp) * (2 ^ 1062)⁻¹
```

**The claim point meets (N2)** (`N2W`: WP-C's `Surjective (H ↦ mleK H (pLo p))`; `N2T` = `MaskBad.N2At`):
`OpeningZK N2 ε` quantifies over such points only, and `Game.Sound`'s `hist` and `coupled` are asked there only. Off
(N2) the construction fails for every coin, so the theorem would be false (or `Game.Sound` unsatisfiable); (N2) at
the deployed points: `formal/N2Claims` (`wN2`, `tN2`; fails only for `s ∈ K`, `2^-128`).

So both are within **`2^-1040 + (Q + Qp) · 2^-1062 + εc Q`**, `Qp` the honest opening's own permutation calls,
`εc` the hybrids' coupling error (bad coins: WP-E's `2^-122`-ish).

## The proof (`Compose.lean`)

`openExp D = realExp_D ≈ hybExp_D ≈ hybExp_D' ≈ realExp_D' = openExp D'` (`openingZK_of_game`): WP-H's
`real_close_hyb` / `real_close_hyb_symm` at Keccak-f[1600] (four calls a 512-byte leaf, `2^1344`-state fibres),
twice, and the hybrids' coupling. The opening is described by a `Game` (data oracles on the mask, the game after
level 0's leaf digests), and `Game.Sound` lists what the chain needs of it:

| field | what | status |
|---|---|---|
| `represents` | `openExp D` is WP-H's `realExp` of the game (leaves hashed by `keccakChain`, rows `rowOf L D r`) | **proved** for the honest table game `repTGame L rev (qp n)` (`openExp_represents`, `represents_W`, `represents_T`; any `rev`, `6 ≤ n ≤ 28`) |
| `hist`, `revealed₀` | WP-H's `HistFamily` at `pBlock = 2^-1088` (the first block unpredictable given the data oracle's history) | **proved for the frozen game of a prefix view** (`histAt_freeze`) |
| `queries` | the game makes `≤ Q + Qp` permutation calls | **proved** for `repTGame` (`repGame_queries`, `Qp = qp n`: every call of the prover after the leaf digests; `qp 26, qp 28 < 2^46`, with the leaves' `4 · 2^(n−5)` calls still `< 2^46`) |
| `coupled` | the hybrids of data with equal claims are within `εc Q` (Lemma 2 at the coins the run reads, off the bad coins) | **proved for the frozen game, `εc = 0`** (`freeze_hyb_eq`); the bad coins cost `2 εbad` (`CoupleBad`) |

**Proved here**: the chain (`openingZK_of_game`); the leaves' collisions averaged over the mask
(`expect_leafErr_le`: `E[leafErr] ≤ N² 2^-1088 + 2 (4N)²/2^1600` from `PairShift` for every pair, which
`pairShift_of_blockFree` gets from `BlockFree` at coins opening the other leaf), discharged by WP-C's
`MaskHA.blockFree` (`PairCoinsW`: `NCondsAt` with the leaf added and `BlockSpan`, at some coins opening `j` and not
`i`) and WP-D's `MaskKer.blockFree` (`PairCoinsT`: `KCondsBlock`); **both hypotheses discharged**
(`PairCoins.lean`: `pairCoinsW`, `pairCoinsT`, from WP-E's counting: one query at `j`, a `2^-21` (`2^-23`) share of
the coins, against the bad coins' `9/2^128`; the claim point `wData s 0 0`, `tData s 0 0` at an `s ∉ K`), so
`theorem1'`, `theorem5'` take only `Γ.Sound`; the numbers (`Numbers.lean`).

## `hist` and `coupled`: from a prefix view, for the frozen game (`Prefix*.lean`, `Couple*.lean`)

`Game.Sound`'s `hist` cannot hold for the honest data oracle as is: at bad coins its answers may fix an unopened
leaf's first block. So the chain goes through the **frozen** game (`TGame.freeze`: the honest data oracle until its
first bad step, then answers as on the zero table, revealing nothing more) and pays the bad steps twice:

  `openExp D = real_D ≤ realF_D + εbad ≈ hybF_D = hybF_D' ≈ realF_D' ≤ real_D' + εbad = openExp D'`

* **`TGame`** (`PrefixDefs.lean`): a `Game` whose data oracle reads the table `L.table D r` (`step p t`), as the
  honest prover does. **`TGame.PrefixView p`**: classes `κ ds t` at each state (the view at the coins read so far)
  with the **prefix congruence** `cong` (a step's answer and the class before it are functions of the class after
  it), `rows` (an answer that reveals a leaf shows its row), `mono`, `revealed₀`, and an invariant `good` kept by every
  step but the `bad` ones, at which, for each unrevealed leaf, the class is a union of the view's classes at a
  completion of the coins with (V5) (`block`; the point may be the state's own: adaptive). **`Shifts D D'`**: at each
  good state a mask shift carrying `D`'s classes onto `D'`'s (`shifts_of_cancels` from `Cancels` at the claim point;
  `shifts_adaptive`: before the point, classes a function of a map the masks cover, the out-of-domain answers,
  `ZK_PLAIN_WHIR.md` §4; after, `Cancels` at the chosen point where the data agree).
* **`hist`** (`PrefixHist.lean`): `histOfClasses` (generic: sets closed under the classes are WP-H's
  `HistFamily`), `card_class_firstBlock` (a union of view classes at coins with (V5) splits evenly over the `|K|^17`
  first blocks: the affine counting, WP-F's `card_firstBlock`), **`PrefixView.histAt_freeze`**: the frozen game's
  `Game.HistAt` at `pBlock = 2^-1088`, and `revealed₀_freeze`.
* **`coupled`** (`CoupleTrace.lean`): the hybrids of data with shifts are equal (`freeze_hyb_eq`), by induction on
  the game: the masks consistent with a data history have equal weight in both worlds (the shift at the state's own
  coins), the revealed rows agree; no lazy-to-eager step for the permutation.
* **The bad-coin swap** (`CoupleBad.lean`): the real game with the honest oracle and with the frozen one are
  identical until the first bad step (`real_le_freeze_add`, `freeze_le_real_add`, leanerVM's `prEvent_run_le_add_bad`;
  `badProb` the probability of a bad step in the real run).
* **`openingZK_of_prefix`**, `theorem1_of_prefix`, `theorem5_of_prefix` (`PrefixCompose.lean`): `OpeningZK` within
  `2 (εleaf + (Q + Qp) β) + 2 εbad` from `represents`, `queries`, prefix views, shifts and `badProb ≤ εbad`
  (the last two at the points with (N2)).

**`Game.Sound` with an exact `represents` is not satisfiable** for the honest oracle (at bad coins, e.g. a Boolean
lane challenge, its answers fix first-block words of unopened leaves, so no `HistFamily` at `2^-1088` exists). The
prefix route avoids it: `represents` stays exact for the honest table game, and `hist`, `coupled` are proved for the
frozen game, the swap costing `badProb` twice. `openingZK_of_game` and `Game.Sound` are kept as the general chain;
the end statements to use are `theorem1_of_prefix`, `theorem5_of_prefix`.

## What remains

* `represents`, `queries`: **proved** (`Represent*.lean`) for `repTGame L rev (qp n)`: its data oracle **replays** the
  honest prover after the leaf digests (`post`: level 0's nodes, the out-of-domain point, the commitment,
  `proveClaimWith`, Keccak-256 expanded into calls of `π`), its state the leaf digests and the answers so far, answering
  the next call's input or the output (`replayOracle`); `G` drives it at most `qp n` rounds, then the distinguisher
  (`replayGame`). `run_drive`: driving it is running the prover against the permutation; `openExp_represents`: the
  mask first (`sampleMask` uniform, `sampP_uniform`), the commitment with Keccak-256 a call, lifted into the game, the
  leaf digests as `leaves keccakChain (rowOf …)`; `qp n` from `E2ECompleteness`'s block counts (`queryCost_post`).
  `rev` (the leaves an output reveals) is a parameter, for the prefix views to fix. They plug into
  `theorem1_of_prefix`, `theorem5_of_prefix` as `represents_W`/`represents_T` and `repGame_queries`.
* **The prefix views** (`PrefixWhir.lean`). `repTGame` itself has **no prefix view with informative classes**: a
  restart query `.inl dg` sends every state to `(dg, [], none)`, so `cong` forces that state's class to determine
  every class, and `mono` fails there (the output, hence `rev`, is dropped). So the views are built for the
  **history game** `Γ.histG` (any table game `Γ`): its state is the queries and answers so far and the leaves
  revealed (`newRev`: the leaves whose rows agree on any two tables giving the step's answer to the same queries); its
  answer is `Γ`'s from the state `Γ` reaches on the table over the queries (`replay`). **Same real game**
  (`realExp_histG`, a state projection), so `represents`/`queries` carry over from `repTGame`. **`histView`**: `κ` the
  prover's outputs so far on the table (`κH`); `cong`, `rows`, `mono`, `revealed₀` proved; `good` = at (N2) points
  Lemma 2's shift between data with equal claims, and every unrevealed leaf has coins with (V5) whose view refines the
  class; `bad s d` = some table's step leaves `good`; `block`, `good₀` (`blockFreeW`, `blockFreeT`: (V5) coins at every
  leaf, WP-E's counting) and the shifts (`histView_shifts`) proved. **`coinsOf L nq p z`**: the run's coins read off
  the final state (`π` from the run's edges `edgeF`, a table of the run `runTable`, the start digests; `pathCoins` of
  `openTrace`). **`theorem1_hist`, `theorem5_hist`**: Theorems 1 and 5 for the honest opening within
  `2 · merkleTerm + 2 (10 / 2^128 + εfs)`, given only `hflag` (for `histView`'s `bad` and `coinsOf`) and `hfresh`.
  `hflag` is where the **prefix congruence** goes (not proved): if the final coins are not in `BadStar`, every state
  of the run is good, because the prover's outputs so far are a function of the view at every completion of the coins
  read so far (WP-G at prefixes, the coins read a function of `π`'s answers), and `newRev` holds the opened leaves.
* `badProb ≤ εbad` (`BadProb.lean`): **`badProb_repW`, `badProb_repT`: `≤ 10 / 2^128 + εfs`** for `repTGame` at
  (N2) points (`nq ≤ 254` queries, one out-of-domain point), and `theorem1_rep_bad`, `theorem5_rep_bad` with it. The
  prefix-bad set `BadStar` (bad coins, or scalars bad for some leaf: no `Q` missing it is good) has share at most
  `BadBound`'s over `((N − 1)/N)^nq`, the share of `Q` missing the leaf (`card_badStar`), so
  `9 / 2^128 · (N/(N − 1))^nq ≤ 10 / 2^128` at `N = 2^21` (`W`) and `2^23` (`T`) (`badStar_W`, `badStar_T`).
  Left as hypotheses: `hflag` (a flagged run ends with coins in `BadStar`: the prefix view's `bad`) and `hfresh`
  (`CoinsUniform`: the run's coins uniform up to `εfs`, WP-O at the opening's coins).
* The adaptive form with the second world's table chosen after the point (the simulator's table): here `D'` is
  fixed in advance, and the point may be read off the state (`shifts_adaptive`).

## The adaptive game (`Adapt*.lean`)

The claim chosen **after** the commitment (`ZK5End.StepWT`'s `AdaptiveSim`). **`adaptOpenExp L op D mid post E₀`**:
from the permutation's edges `E₀` (the environment's run before the commitment), the mask uniform, the table
committed (`commitmentWith`), the environment's `mid` on the commitment (a verdict, or its state and an input `i`),
the honest opening (`proveClaimWith`) of `op t com i`, then `post`. The opening forms: `claimOp` (the environment's
commitment and claim, as `StepWT`'s real world opens them), `bclaimOp` (the same, its point of at most `n`
coordinates), `pointOp` (a data point, the value the table's: `openExp`'s claim at a point chosen late).

* **`adaptTGame`** (a `TGame`, its `p` and `A` dummies, the environment a parameter): its data oracle replays the
  honest prover after the leaf digests in **two phases** (`adaptOracle`): the commitment (`commitH`: level 0's nodes,
  the out-of-domain point; answered as the commitment only), then on the input `i` the opening (`openH`); the game
  (`adaptG`) drives the first, runs `mid`, hands over `i`, drives the second, runs `post`.
* **`adaptOpenExp_represents`** (`=ᵈ`, any `E₀`, `6 ≤ n ≤ 64`, any form whose points have at most `len i`
  coordinates): `adaptOpenExp L op D mid post E₀ =ᵈ realExp (Γ.setup D p) (Γ.G p A) E₀ Γ.d₀ ($ᵗ _)`, `Γ =
  adaptGame L op len rev mid post`; `adaptRepresents_W`, `adaptRepresents_T`. By `run_adaptG` (driving the oracle is
  running the prover's two phases, `run_driveA`) and `model_eq_adaptRef`.
* **The flagged runs from `E₀`** (`TGame.flagRunFrom`, `flagExpFrom`, `badProbFrom`, `CoinsUniformFrom`):
  `flagRun_runFactsE₀`, `flagExp_runFactsE₀` (`RunFacts` from any partial bijection `E₀`, no event on `E₀`: an input
  `E₀` records is answered by its edge, which stays recorded), `hflag_of_factsE₀`, `hflagE₀_W`, `hflagE₀_T`,
  `badProbFrom_W`, `badProbFrom_T` (`≤ 10 / 2^128 + εfs`, `εfs` the coins' error from `E₀`), and the bad-coin swap
  from `E₀` (`real_le_freeze_addFrom`, `freeze_le_real_addFrom`); the `[]` forms are their corollaries.
* **`adaptGame_queries`**: at most `Qm + Qq + (qpc n + qpo V)` calls (`mid` `Qm`, `post` `Qq`, points of at most `V`
  coordinates); at `V = n ≤ 28` at most `Qm + Qq + qp n` (`qpc_add_qpo_le`; `adaptQueries_W`, `adaptQueries_T`, for
  `bclaimOp` and `pointOp`).

## `CoinsUniform` (WP-O at the opening's coins: `CoinsAlt*.lean`)

**At the deployed sizes** (`CoinsAltDeployed`): **`coinsUniform_W'`**, **`coinsUniform_T'`**: the honest opening's
coins (`coinsOf`, `q0 26 = 224`, `q0 28 = 225` positions) are uniform up to **`ε1 + 2^-148`**, given `TopFresh1`
(level 1's top call, `ε1`) and `CoinsHeads` (the hflag agent's congruence); `TopFresh0` is proved
(`CoinsAltTop.topFresh0`, `ε0 ≤ 2^-200`: collision-freeness of the lazy run and Merkle heights), `CoinsUnfold` at 26
and 28 (`coinsUnfold`, `ladderShape_26/28`, `coinPrefixSplit`), the rest `≤ 2^-149` (`CoinsAltNum`: middle and tail
`≤ 2^-150`, the proof of work's failure `δfail ≤ 2^-256`).

**Unconditional** (`CoinsAltDrop*`, `CoinsAltUncond`): **`coinsUniform_W_uncond`**, **`coinsUniform_T_uncond`**:
within **`2^-148`**, no hypothesis (`TopFresh1` dropped, `CoinsHeads` by `coinsHeads_W/T`). Level 1's tree is one
untracked step (`coinsC1`); the first sponge call after level 1's commitment is fresh because its input carries the
last lane answer's capacity, which no input of level 1's tree carries (`prEvent_capHit_le`: rows of 48 words, so
Keccak chains of depth at most 2, against the lane answers' ancestry; `(6 + K1 n) δI`).

**From a start state** (`CoinsAltE0*`, `CoinsAltLazy*`): **`coinsLazyE₀_W`**, **`coinsLazyE₀_T`**: the coins of
`coinsM` run lazily from any `E₀` of at most `Qpre` edges, the mask uniform, are uniform up to
`εLazy Qpre = (Qpre + 2^29) 2^-180` (`prEvent_coinsM_le` from any start state; level 0's top call fresh above `E₀`,
`top0Cost_le`; no leaf's first block an input of `E₀` but with probability `2^(n−5) Qpre 2^-1088`). The two-stage
form (claim chosen after the commitment, `CoinsAdaptE₀Statement`, `(Q₁ + 1)` grinding factor) is stated, not proved.

**`coinsUniform_alt`** (`CoinsAltMain.lean`): for `7 ≤ n ≤ 28`, `q0 n ≤ 256` (`nq = q0 n`, the level-0 query count),
`(honestG L).CoinsUniform bad D p A (coinsOf L (q0 L.n) p) (δfail + (ε0 + ε1 + (εmid n 2^28 + εtail n 2^28)))`, from
`CoinsCompose.coinsUniform_of` with `eagerFlag` (proved), `coinsPure` (proved), `coinsIdent` (from `CoinsHeads`, the
hflag agent's congruence, and `CoinsUnfold`, the path's unfolding) and **`coinsCore_alt`**:

* **the computation with tracked queries** (`CoinsAltCore`: `coinsC`, `interpR_coinsC`; `CoinsAltBridge`:
  `coinsM_bridge`, naturality of `coinsM`): the out-of-domain point, `λ`, the six lane challenges and the query
  squeezes are coin queries; the claim's Keccak-256, the seed, level 1's samples, the proof-of-work trials and both
  Merkle trees' top calls are tracked non-coin queries; the rest of the trees black-box steps;
* **the ideal run's coins are uniform** but for the proof of work's failure (`CoinsAltIdeal.ideal_coinsC`,
  `δfail = (1 − 2^-17)^(2^25) ≤ 2^-256`, `CoinsAltFail`): the coin answers are a uniform stream
  (`OpeningAltCProg.streamC`), the coins its uniform pushforward (`OpeningAltStream.prEvent_coinsOfStream`; the
  positions are disjoint bit chunks of the post-nonce squeezes);
* **the cost** (`CoinsAltCost.badB_coinsC`): level 0's top call (`TopFresh0 L ε0`) and level 1's (`TopFresh1 L ε1`)
  — the Merkle trees' domain separation, left as hypotheses — then the middle (`CoinsAltMid.badB_midC`: the
  out-of-domain inputs and the claim's first block fresh in level 0's root, `firstBlock_ne_oodX`,
  `root_of_firstBlock`; the sponge and lane rounds chained by capacity, `CoinsAltChain`), the tail
  (`CoinsAltTail.badB_tailC`: level 1's samples fresh in level 1's root, then by capacity) with **the proof of work**
  (`Zk5FS/OpeningAltPow`: `searchF`, `interpR_searchF`, `badB_searchF_chain`: at most `2^17` expected trials, each
  fresh but for a capacity collision; the accepted trial's capacity is uniform given the test, `prEvent_ok_cap`).

## Build

```sh
rsync -a --exclude .lake formal/ h5:/root/pcs-quotient-fv/v5z-wpI/formal/
ssh h5 'cd /root/pcs-quotient-fv/v5z-wpI/formal/EndToEnd && PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=8 \
  systemd-run --scope -q -p MemoryMax=48G lake build PlainZkTable'
```

`Axioms.lean` checks `openingZK_of_game`, `expect_leafErr_le`, `theorem1`, `theorem5`, `two_merkleTerm_le`: only
`propext`, `Classical.choice`, `Quot.sound`.
