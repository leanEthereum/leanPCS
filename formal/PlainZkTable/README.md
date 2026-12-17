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
    (hΓ : Γ.Sound ($ᵗ (Fin wLayout.maskDim → K)) Qp pBlock εc) (hpair : PairCoinsW) :
    Theorem1 fun Q ↦ 2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock Qp Q + εc Q
theorem theorem5 … (hΓ : Γ.Sound ($ᵗ (Fin tLayout.maskDim → K)) Qp pBlock εc) (hpair : PairCoinsT) :
    Theorem5 fun Q ↦ 2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock Qp Q + εc Q
theorem two_merkleTerm_le (L) (hN : nLeaves L ≤ 2 ^ 23) (Qp Q) :
    2 * merkleTerm L (leafBound (nLeaves L)) pBlock Qp Q ≤ (2 ^ 1040)⁻¹ + (Q + Qp) * (2 ^ 1062)⁻¹
```

So both are within **`2^-1040 + (Q + Qp) · 2^-1062 + εc Q`**, `Qp` the honest opening's own permutation calls,
`εc` the hybrids' coupling error (bad coins: WP-E's `2^-122`-ish).

## The proof (`Compose.lean`)

`openExp D = realExp_D ≈ hybExp_D ≈ hybExp_D' ≈ realExp_D' = openExp D'` (`openingZK_of_game`): WP-H's
`real_close_hyb` / `real_close_hyb_symm` at Keccak-f[1600] (four calls a 512-byte leaf, `2^1344`-state fibres),
twice, and the hybrids' coupling. The opening is described by a `Game` (data oracles on the mask, the game after
level 0's leaf digests), and `Game.Sound` lists what the chain needs of it:

| field | what | status |
|---|---|---|
| `represents` | `openExp D` is WP-H's `realExp` of the game (leaves hashed by `keccakChain`, rows `rowOf L D r`) | **proved** for `repGame L rev` (`openExp_represents`, `represents_W`, `represents_T`; any `rev`, `6 ≤ n ≤ 28`, `Qp = qp n`) |
| `hist`, `revealed₀` | WP-H's `HistFamily` at `pBlock = 2^-1088` (the first block unpredictable given the data oracle's history) | **open** |
| `queries` | the game makes `≤ Q + Qp` permutation calls | **proved** for `repGame L rev` (`repGame_queries`): every call of the prover after the leaf digests, `qp 26, qp 28 < 2^46` (`qp_26_lt`, `qp_28_lt`; with the leaves' `4 · 2^(n−5)` calls still `< 2^46`) |
| `coupled` | the hybrids of data with equal claims are within `εc Q` (Lemma 2 at the coins the run reads, off the bad coins) | **open** |

**Proved here**: the chain (`openingZK_of_game`); the leaves' collisions averaged over the mask
(`expect_leafErr_le`: `E[leafErr] ≤ N² 2^-1088 + 2 (4N)²/2^1600` from `PairShift` for every pair, which
`pairShift_of_blockFree` gets from `BlockFree` at coins opening the other leaf), discharged by WP-C's
`MaskHA.blockFree` (`PairCoinsW`: `NCondsAt` with the leaf added and `BlockSpan`, at some coins opening `j` and not
`i`) and WP-D's `MaskKer.blockFree` (`PairCoinsT`: `KCondsBlock`); the numbers (`Numbers.lean`).

## What remains (the four fields)

The missing piece is the prover's interaction with `π` as a function of the view. WP-G proves the opening congruent
in the view **for a fixed function `F`** (`proveClaimWith (m := Id)`, `proveClaimWith_hybrid_path`); the game needs
it in the random-permutation model, where the prover's calls interleave with the lazily sampled answers:

**`represents`, `queries` (`Represent*.lean`).** The game `repGame L rev` (a table game `repTGame`, its data oracle
reading the table): the data oracle **replays** the honest prover after the leaf digests (`post`: level 0's nodes, the
out-of-domain point, the commitment, `proveClaimWith`, Keccak-256 expanded into calls of `π`), its state the leaf
digests and the answers so far, answering the next call's input or the output (`replayOracle`); `G` drives it at most
`qp n` rounds, then the distinguisher (`replayGame`). `run_drive`: driving it is running the prover against the
permutation; `openExp_represents`: the mask first (`sampleMask` uniform, `sampP_uniform`), the commitment with
Keccak-256 a call, lifted into the game, the leaf digests as `leaves keccakChain (rowOf …)`. `qp n` from
`E2ECompleteness`'s block counts (`qc_postH`, `queryCost_post`). `rev` (the leaves an output reveals) is free.

The original plan for these two fields:

* `represents`: write `commitmentWith` + `proveClaimWith queryPermutation` + the distinguisher as
  `leaves keccakChain (rowOf …) >>= G` (`leafDigestsM` = `leaves` by `keccak256With_fwd`, the order of the leaves;
  `run_liftComp_worldImpl`; the mask's coins moved before the run). A data oracle that is the prover's tree
  (`proveClaimWith (m := OracleComp (KeccakState →ₒ KeccakState)) query`, answers the next call or the proof, state
  the answers so far) makes `G` table-free; it needs a bound on the prover's calls (`queries`).
* `hist`: the sets of masks consistent with a history are unions of view classes at the history's coins, given a
  **prefix** congruence (each call of the prover a function of the view at the coins read so far); `BlockFree` at a
  good completion of the coins then gives `pBlock`; at bad coins the data oracle must answer independently of the
  mask (cost: the probability the run's coins are bad, which needs the opening's Fiat–Shamir coins fresh: WP-O).
* `coupled`: Lemma 2 at the data-oracle level (the hybrid depends on the mask only through the data oracle's answers
  and the opened rows), with `Coupling.Adaptive`; an eager form (permutation drawn first, the run `Id` at `π`) would
  let WP-G's congruence apply as is, but WP-H's hybrid is lazy.

## Build

```sh
rsync -a --exclude .lake formal/ h5:/root/pcs-quotient-fv/v5z-wpI/formal/
ssh h5 'cd /root/pcs-quotient-fv/v5z-wpI/formal/EndToEnd && PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=8 \
  systemd-run --scope -q -p MemoryMax=48G lake build PlainZkTable'
```

`Axioms.lean` checks `openingZK_of_game`, `expect_leafErr_le`, `theorem1`, `theorem5`, `two_merkleTerm_le`: only
`propext`, `Classical.choice`, `Quot.sound`.
