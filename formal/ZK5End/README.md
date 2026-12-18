<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `ZK5End`: v5z is zero knowledge over plain WHIR (WP-P)

WP-P of [`docs/LEAN_V5Z_PLAN.md`](../../docs/LEAN_V5Z_PLAN.md) §2(e). Build:
`cd formal/EndToEnd && lake build ZK5End` (on a build host, never the Mac; `#guard_msgs` checks the axioms).

- **`ZK5End.Defs`**: the experiment of v5z over a PCS (`pcsExperiment5`; the deployed one `realExperiment5`, plain
  WHIR on the masked layouts, uniform `Coins5`), `ZeroKnowledgeWith5` (`Security.lean`'s `ZeroKnowledgeWith` for
  `Proof5`), the simulator's model `progOracle` (the lazily sampled permutation with programmed edges behind its own,
  `MerkleHide.permWith`), the plain PCS simulator (`simCommit`: fresh level-0 chain answers, the tree over their
  digests, the out-of-domain point from the root; `simOpen`: a table of the layout with the claim's value and the
  committed answer, its mask uniform on the answer's fibre, every leaf's chain programmed, then mumbai's honest
  prover with the committed levels), the hybrids `hyb5 simW simT`, and **`simulator5`** in v5z's transcript order.
- **`ZK5End.Solve`**, **`ZK5End.Explicit`**: the simulator makes no choice. `fakeData` and `maskShift` are explicit
  linear solves (`Solve.solveLin`: a greedy scan keeps at most three coordinates whose weights are independent, then
  the unique solution on them, `fakeData_unique`, `maskShift_unique`), meeting their specifications (`fakeData_spec`,
  `maskShift_spec`, `fixMask_spec`); `simulator5_eq_with`: `simulator5` is the template `simulator5With` at those two
  functions, a function of the statement only.
- **`ZK5End.End`**: **`V5z.zeroKnowledge_plain`**, `ZeroKnowledgeWith5 (realPcs …) simS₀ simulator5 progOracle ζ`
  with no `PcsZeroKnowledge` hypothesis, `ζ Q = [εMerkle QpW Q + εBad + εSinK] + [εMerkle QpT Q + εBad + εSinK] +
  [εRevealBad + εSinK + εfs Q]` (`εMerkle Qp Q = 2^-1040 + (Q + Qp) 2^-1062`, `εBad = 9/2^128`, `εSinK = 2^-128`,
  `εRevealBad = |K|^11/|K|^padRows`), by the chain `realExperiment5 ≈ hyb5 true false ≈ hyb5 true true ≈ simulator5`
  (`zeroKnowledge_plain_of_steps`).

**`StepReveal`, reduced** (`ZK5End.StepRevealProg`, `StepReveal`, `StepRevealMass`):

- **The program** (`StepRevealProg`): with both tables simulated, the hybrid and the simulator are one program
  (`phaseProg5` then `finish5`, `RProg` of `formal/EndToEnd/ZK/PcsTrace.lean`) with six reveal queries (`Rev5`: `W`'s
  and `T`'s out-of-domain answers, `X, C, Y, V`). `hybrid_prove_eq`: the hybrid prover is the program answered by
  `revAns5` (functions of the witness and `Coins5`); `simulator5_eq`: the simulator is it answered by uniform draws.
  **The simulator now stops where the prover does**: the prover returns `none` when `T`'s correction `b` has a
  vanishing denominator (`tableData`); that denominator is a public function of `α` (`denom5`, `quotientRaw_snd`,
  `tableData_none_iff_denom5`), so `simulator5` checks it too (a change to `Defs.lean`, and to `Explicit.lean`'s
  template). No error term is paid for it.
- **`stepReveal_of`** (`StepReveal`): `RevealMass5 δ Good → PhaseGood5 ε Good → StepReveal (fun _ ↦ δ + ε)`, by
  `RProg.trace_le_approx`: `RevealMass5` says the prover's six scalars at a good phase output's queries take its
  answers with at least `1 − δ` of their uniform mass; `PhaseGood5` that the simulator's phase is good but with
  probability `ε`.
- **`revealMass5_of`** (`StepRevealMass`): `RevealMass5 δ (Good5 GW GT)` from `MaskWUniform GW` (`W`'s answer
  uniform over `W`'s masks at `z ∈ GW`), `MaskTUniform GT` (the same for `T`) and `ValuesClose δ` (`X, C, Y, V`
  within `δ` of uniform over the padding words at `s ∉ K`), by the coins' independence.
  **`zeroKnowledge_plain_parts`**: the end theorem with `StepReveal` replaced by these four hypotheses (no free
  Fiat–Shamir parameter: `[εRevealBad + εph]`, `εph` the bound of `PhaseGood5`).
- **`ValuesClose εRevealBad`, discharged** (`ZK5End.ValuesClose`, `V5z.Values.valuesClose`), given
  `Kc5Circuit.usedR ≤ 3,878,615` (`PadFits`, `padFits_iff`: the `padRows` padding rows fit in `2^22`; `usedR` is
  `3,878,615` by evaluation, `kc5-dump-circuit`, the kernel knowing only `≤ 4,002,627`). `valuesAt5`'s novel-basis
  evaluation at `s`, `s + 1` is `Σ_{i < 2^23} u(B(i)) Λ_i(z)` (`valuesAt5_0` … `_3`, `novSum_coefficients`, after
  `EndToEnd/ZK/PcsGroup1Weights`), Zk5Reveal's `interp Lw Tp` over `T' = {B(i) : i < 2^23}` with `T'`'s Lagrange weights
  `Λ_i(z) = w₂₃(z)/(z + B(i))` (`lam23_mul`, `lagrangeAt_Lw`: `LagrangeAt` with `κ = w₂₃(s) ≠ 0`); padding row `k`
  sits at `B(2r)`, `B(2r) + 1`, `r = usedRows + k` (`cells_u`, `cells_v`, `distinct_tPad`), the rest is the
  witness's (`u0`, `v0`), so the values are `revealedTable` (`revealed_eq`) and `Zk5Reveal.revealedUniform5_table`
  with the uniform words (`prEvent_wordsDist_ge`) gives the bound. **`zeroKnowledge_plain_values`**: the end theorem
  with `ValuesClose` replaced by `usedR ≤ 3,878,615`.

**`PhaseGood5`, discharged** (`ZK5End.PhaseGoodDefs`, `PhaseGoodTree`, `PhaseGoodIdeal`, `PhaseGoodBound`):
`phaseGood5 : PhaseGood5 (εW + εT + 2^-128 + εfsSim) (Good5 GW GT)` for any `GW`, `GT` with `Pr[z ∉ GW] ≤ εW`,
`Pr[z ∉ GT] ≤ εT` at uniform points (`iidE 26`, `iidE 28`), `εfsSim = 100 · δq 2^24 ≤ 2^-160` (`εfsSim_le`). The
simulator's phase runs with no programmed edge, so it is the model's (`prog_run_eq_edge`) and the real run of a
program with tracked queries (`phaseSimF`, `phase_run_eq`) in which **each simulated tree's right spine is tracked**:
each spine call's input is injective in the previous spine answer, the level's other parents adding edges only at
inputs fixed before it (`DomIn`, `badB_gapQ`; the first, in the last leaf's fresh digest, `badB_gapR`), so the root
is a fresh permutation output and the out-of-domain point after it costs `n · δq L` (`badB_oodAfter`). Costs:
`W` 21 + 26, `α` 1, `T` 23 + 28, `s` 1 (`badB_phaseSimF`); the ideal run's bad mass is `εW + εT + 2^-128`
(`ideal_bad_le`). **`zeroKnowledge_plain_phase`**: `zeroKnowledge_plain_parts` with `PhaseGood5` replaced by these two
hypotheses on `GW`, `GT` (`MaskUniformAlg`'s, whose bounds land separately).

**`MaskWUniform`, `MaskTUniform`, discharged** (`ZK5End.MaskUniformAlg`, `ZK5End.MaskUniform`):

- **The good sets**: `GW z` is `|z| = 26`, `z₂₀ ≠ 0` (`a`'s coordinate), `z₀, z₁ ∉ K`; `GT z` is `|z| = 28`,
  `z₂₂ ≠ 0`, `z₂₅, z₂₆, z₂₇ ≠ 1` (the dense groups `g < 4`), `z₀, z₁ ∉ K`. There the masks' answer maps
  `r ↦ tableEval (maskOf r) z` are onto `E` (`ansW_surjective`, `ansT_surjective`): the masks reach the sub-cube
  tables on `a = 1` (`W`: every such word; `T`: those of the groups `g < 4`), whose values are `c`, `c z₀`, `c z₁`,
  `c z₀ z₁` (`ZkAlg.mle_affine`), and these span `c E` by the separation lemma (`ZkAlg.mleK_surjective_of_two`).
- **Uniformity** (`maskWUniform : MaskWUniform GW`, `maskTUniform : MaskTUniform GT`): the answer is
  `c + ansLin z m` with `c` read from the padding rows' words alone (`revG5_oodW_eq`, `revG5_oodT_eq`, by
  `Statement5`'s `embed_eq_table`), the mask words are uniform (`prEvent_wordsDist`), and a surjective affine map
  pushes the uniform measure to the uniform one (`prEvent_affine`).
- **The bad mass**: `Pr{z ← iidE 26}[¬ GW z] ≤ 3 · 2^-128` (`prEvent_not_GW`: `2^-192 + 2 · 2^-128`),
  `Pr{z ← iidE 28}[¬ GT z] ≤ 3 · 2^-128` (`prEvent_not_GT`: `4 · 2^-192 + 2 · 2^-128`), for `PhaseGood5`.
- `revealMass5_good`, `stepReveal_masks`, `zeroKnowledge_plain_masks`; with `phaseGood5`
  (`ZK5End.MaskUniformEnd`): `phaseGood5_masks` (`PhaseGood5 (7 · 2^-128 + εfsSim) (Good5 GW GT)`),
  `zeroKnowledge_plain_masks_phase` (left: `StepW`, `StepT`, `ValuesClose εRevealBad`) and
  **`zeroKnowledge_plain_reveal`** (left: `StepW`, `StepT` and `usedR ≤ usedRows`, true by evaluation).

**The adaptive single-table statement** (`ZK5End.AdaptOne`, `ZK5End.AdaptOneCut`), which `StepT` (`AdaptiveSimT`)
and `StepW` (`AdaptiveSimW2`) reduce to at `tLayout` and `wLayout`:

- `adaptOne L simX D mid post E₀`: from the edges `E₀` (no programmed edge), the mask uniform, the table committed
  (`oneCommit`: `simCommit` with the table's own answer if `simX`, WHIR's `commitmentWith` otherwise; `hybPcs`'s
  commitment at the tested size, `hybPcs_commit_oneW`, `hybPcs_commit_oneT`), `mid` (a verdict, or a commitment and
  a claim chosen after the commitment), `simOpen`, `post`. `adaptOne_false_eq`: the real world is
  `PlainZkTable.adaptOpenExp L (claimOp L)`. `flagOne`: the claim bad (`BadOpen`) or longer than `L.n` coordinates
  (`BadOne`). **`AdaptOne L good ε Qpre`**: `Within (adaptOne false) (adaptOne true) (ε (Q + Qpre) + Pr[flagOne])`
  for `|E₀| ≤ Qpre` and environments of `Q` calls.
- **`adaptOne_of_cut`**: `CutCore L good εc Qpre → FlagStep L good εf Qpre → AdaptOne L good (εc + εf) Qpre`. The
  cut experiments (`adaptCut`) open only good claims (a bad one answered `false`): `CutCore` is the hiding of one
  adaptive opening of a good claim, no flag term; `FlagStep` bounds the bad claim's probability in the simulated
  world by the real world's plus `εf` (no opening). The bad claims are counted once (`adaptOne_le_cut_add`,
  `adaptCut_le`). `CutCore` is open (the Merkle hybrid of the adaptive game, the table swapped to
  `fakeData` at the open query, `simOpen`'s programming of every leaf).
- **`FlagStep`, proved** (`ZK5End.MerkleTagged`, `FlagGame`, `FlagRun`, `FlagStep`), with no hypothesis on the
  coins: `flagStep_W`, `flagStep_T : FlagStep L good (εFlag L) Qpre` for every `good`, `Qpre`;
  `εFlag L Q = leafBound N + N Q 2^-1088 + 8 N Q / 2^1600 + (Q + qpc n) · hybBeta(N, 3, 2^-896, 2^1344)`
  (`N = 2^(n−5)` leaves). Both worlds' bad claims are the bad claim read off WP-H's real and hybrid games of the
  commitment (`realFlag_eq`, `hybFlag_eq`, `flagAt_false_eq`, `flagAt_true_eq`; the data oracle `commitOracle`
  replays the commitment's core, which reads no table, starts once and answers the commitment: one value of `E`),
  which are close **with the mask in the output** (`real_close_hybW`, WP-H's proof mask by mask), so the observation
  may read the table. The first block is `|E| / |K|^17 = 2^-896`-unpredictable on every fibre of the answer, at
  every out-of-domain point (`card_fiber_block`, `sum_start_le`): no bad coins. The leaves' collisions from the
  edges `E₀` (`expect_leafErr_E₀`).

**The reductions' calls, discharged** (`ZK5End.StepWTCost`): `costT qo : CostT qo (2 qo + qIdx)`, `costW2 qo :
CostW2 qo (2 qo + qIdx)`, `qIdx = comCost 24 + 10 + qpo 24 = 38,032,877,632,644 < 2^46` (the index's commitment, the
transcript's ten calls, the index's opening); at `qo = qoW`, `QrTW = 114,098,627,654,990 < 2^47` (`costT_qoW`,
`costW2_qoW`). The distinguisher counts four times (`CostT`, `CostW2` are `≤ 4 Q + Qr`: it is a part of four of the
environment's computations, each bounded on its own). The environments' claims are clamped (`clampN`: `W`'s to `26`
coordinates, the index's to `24`, `T`'s to `28`), which changes nothing at the reduction's claims (`midT_clamp`), so
`ShortClaims` holds and `T`'s long-claim flag never fires; `midT` reads only the chain's state. With them:
`stepT_of_adaptiveSim`, `stepT_of_adaptOne` (`StepT (ε (4 Q + QrTW) + δ)` from `AdaptiveSimT`/`AdaptOne tLayout` and
`FlagT good δ`) and `stepW_of_adaptiveSim`; axioms in `ZK5End.CostFlagAxioms`.

**The bad openings, discharged** (`ZK5End.StepWTFlagRom`, `StepWTFlagGen`, `StepWTFlagT`, `StepWTFlagWRom`,
`StepWTFlagW`, `StepWTEnd`), given WP-Q's evaluated check `WiringCheck5`: `flagT_goodT : FlagT goodT δT`,
`flagW2_goodW : FlagW2 goodW δT` (for any `good` met at the claim off `s ∈ K`: `flagT_of_goodT`, `flagW2_of_goodW`),

  `δT = (2^24 + 4)/2^192 + (5 · 2^23 + 12 + 2^64)/2^192 + 2^-256 + rpmError (2^48) ≤ 2^-127` (`δT_le`):

the degenerate `α` (`alphaBad`), the degenerate `s` (`badS`) and `s ∈ K`, the chain's repeated state, the random
permutation against two random oracles. The flag's run is bounded by a run without the distinguisher and the
openings (`flagT_le_phi`, `flagW2_le_mid`; for `W`, `T`'s simulated chain answers drawn first, `mid_le_phiW`), which,
coins first, is a two-call run in WP-Q's stages' shape (`psiGH_eq`, `psiWGH_eq`): `rpm_le_rom`, the chain bound
`prEvent_stagedV_le` with the degenerate `s` widened by `K`, and at non-degenerate challenges the claim is the
table's (`HonestClaims5`, `reduce5_core`) and good (`claims_good`) (`flag_false_of_look`, `flagW_false_of_look`).
**`stepT_goodT`**: `AdaptiveSimT goodT false qoW ε → StepT (ε (4 Q + QrTW) + δT)`; **`stepW_goodW`**:
`AdaptiveSimW2 goodW true qoT ε → StepW (ε (4 Q + QrWT) + δT)`, `qoT = max (comCost 28) (qpo 28)`,
`QrWT = 114,098,627,654,994 < 2^47`.

**`CutCore`'s last hybrid, C2 ≈ C3** (`adaptHyb L true` against `adaptCut L true`; `ZK5End.LeafProgOpen`,
`ZK5End.MaskSwap`, `ZK5End.AdaptCutYs`, `ZK5End.AdaptCutAll`, `ZK5End.AdaptCutLeaf`):

- **Every leaf programmed against the opened ones only** (`LeafProgOpen`, generic `S`, after WP-H's
  `step_close`/`avg_hybCost`): on the simulator's state (own edges, programmed edges behind), `allChains` (every
  leaf, leaf 0 first: `simOpen`'s `programLeaves`) against `openChains` (the opened leaves in increasing order:
  `programOpened` on `revList`) in front of the same `W`. `step_close_open`: a step is within `openCost` (`1` at a
  call reaching an unopened chain, plus a fresh answer landing on one); `avg_open`: over `HΩ ×ˢ ysSet c dg R yr`
  (masks agreeing on the opened rows, each unopened leaf's first input taking any value on at most `p` of the
  weight: `sum_class_start_le`'s form; the answers with the given digests and opened answers) a computation of `Q`
  calls costs at most `Q · hybBeta` (`β = N (p + L/|S|) + N (L/|S| + 1/F)`); **`close_all_open`**,
  `close_open_all`: mixed over any distribution carried by such a set, the two runs are within `Q · β`, both ways.
- **The commitment's mask against a fresh one** (`MaskSwap`): `fixMask L D' z o r` of the commitment's own `r` (C2)
  and `fixMask L D' z o r'` of a fresh `r'` (C3) are equal in distribution jointly with any computation of the
  committed answer `o` (the fake data chosen from its output) where the mask's answer map at `z` is onto
  (**`fixMask_swap`**; generic `mask_swap`, `pair_law`: `(mE r, Π r)` and `(mE r, Π r')` have the same law).
- **C2 ≈ C3 reduced to one opening on a fibre** (`ZK5End.AdaptCutYs`, `AdaptCutAll`, `AdaptCutLeaf`):
  `within_of_ysClose` splits the simulated prefix as `AdaptCutFib` does, but with the **chain answers averaged over
  their digests** (`simCommitPre_split`: `sampleYs`, then `commitRest` on `digestsOf ys`; `ysW`), as C3's
  programming of every leaf needs (an unopened leaf's later chain inputs are hidden only by its chain answers).
  `c2c3_of_leafSwap`: at a good claim (`MasksInvisibleAt`, `flagOf_eq`) C2's fibre sum is the fake data's fibre sum
  of `openRun` (`hybCont_fib`), C3's that of **`allRun`** (every leaf programmed, the prover, `post`; `cutCont_fib`:
  `simOpen`'s fresh mask moved onto the fibre, `sum_fixMask`, `fibMass_eq`, `layoutOf_W`, `layoutOf_T`), so
  **`Within C2 C3 (ε + Pr[¬ Surj z])`** given **`LeafSwap L good rev post ε`** (the two openings of `L.table D' m`,
  `m` on `fib L D' z o`, chain answers with digests `d`, within `ε` of the weights' mass). **`c2c3_W`**, **`c2c3_T`**:
  at `goodW`, `goodT` within `ε + 3 · 2^-128 + εzW Qpre` (`εzT`), from at most `Qpre` edges. `leafSwap_of`:
  `LeafSwap (ε₁ + ε₂)` from **`ProverSwap ε₁`** (`allRun` against `midRun`: the prover with every leaf programmed
  against none, every leaf programmed after it) and **`PostSwap ε₂`** (`midRun` against `openRun`: `post` with every
  leaf programmed against the opened ones).
- **`ProverSwap` from the prover's first-block hits** (`ZK5End.ProverSwapCost`, `ZK5End.ProverSwap`): `allRun` and
  `midRun` end in the same state and differ only in the prover's run, against `pImpl (allChains ++ V)` or `pImpl V`
  (`allP_eq`, `midP_eq`; `run_progOracle_pImpl`: `progOracle` is `LeafProg.pImpl` on its programmed edges), so they
  are within its expected `openCost` with no leaf opened (`close_run_open`, both ways: `allP_le`, `midP_le`). The
  prover makes no inverse call (`fwd_prover`) and at most `qpo n` calls (`queryCost_prover`, any `n`), so that cost
  splits (`openCost_le`) into **the first-block hits** (`startCost`: a call at `start (row i)`, a function of the mask
  alone) and **the chain answers' cost** (`yCost`: later chain inputs, fresh answers on chain answers), which the
  prover never reads: averaged over the answers with the given digests it is at most
  `βK N = N (3 · 2^-1600) + N (3 · 2^-1600 + 2^-1344)` a call (`sum_yCost_le`; `tsum_ysW`: `ysDist` is uniform on the
  arrays of `N` rows of four states, so `ysW` is a constant weight on WP-H's `ysSet`). **`proverSwap_of`**:
  `StartFree L good δ → ProverSwap L good post (δ + qpo n · βK 2^(height n))`; **`proverSwap_W'`**,
  **`proverSwap_T'`**: `δ + 2^-1273` (`qpo_betaK_le`: `qpo n ≤ qp 28 < 2^46`, `βK 2^23 ≤ 2^-1319`);
  `leafSwap_of_startFree`: `LeafSwap (δ + qpo n · βK + ε₂)` with `PostSwap ε₂`.
- **`PostSwap` from the prover's output classes** (`ZK5End.PostSwapAvg`, `ZK5End.PostSwap`, `ZK5End.PostSwapView`):
  `midRun` and `openRun` are the prover's run from `s` (`proverRun`, an output `x = (o, E, V)`), then `post st o`
  under `pImpl (allChains ++ V)` or `pImpl (openChains (rev (c, claim) o) ++ V)` from `E` (`midP_eq`, `openP_eq`,
  `accP`). Disintegrated over the prover's outputs (`LeafProg.avg_post_le`): on each **class** (the fibre's masks
  weighted by `μm m · Pr[proverRun m = x]`) and each value of the opened chain answers (`ysSet`), `avg_open` costs
  `Q · β`; a set `B` of outputs of mass `δ` costs `δ`. **`PostClasses L good rev p δ`**: off `B`, the opened rows are
  constant on each class and each unopened leaf's first input takes any value on at most `p` of the class's weight.
  **`postSwap_of_classes`**: `PostClasses L good rev p δ` and `post` of `≤ Q` calls of `π`, `π⁻¹` give
  `PostSwap L good rev post (Q · hybBeta KeccakState (nLeaves L) 3 p 2^1344 + δ)`; **`postSwap_W`**,
  **`postSwap_T`** (`p = pBlock`): **`ε₂ = Q · εPostW + δ`**, `Q · εPostT + δ`, `εPostW = 2^21 (2^-1088 + 6 · 2^-1600
  + 2^-1344)`, `εPostT` the same with `2^23`. **`postClasses_of_view`** (`PostSwapView`): `PostClasses` at `pBlock`
  from **`ViewClasses L good rev δ`**: off `B`, the opened rows constant on each class, and `Pr[proverRun m = x]` and
  the fibre functions of the level-0 view (`V5zCore.view`) at some coins with (V5) (`BlockFree`) at every unopened
  leaf (`sum_start_le_of_view`: WP-F's `card_firstBlock` view class by view class); `postSwap_W_view`,
  `postSwap_T_view`.
- **Left**: **`StartFree L good δ`** (`ProverSwap`'s hypothesis): averaged over the masks of the fibre, the expected
  number of the prover's calls at a leaf's first input `start (row i)` (the zero state with the leaf's first `17`
  words), along its run against `pImpl V` from `E₀`, is at most `δ`, for every state `(E₀, V)`. Its calls depend on the
  table through its messages, so the per-call `N · pBlock` (`sum_class_start_le`) needs the first blocks'
  unpredictability given the prover's view (WP-H's history sets for this opening, as `PostSwap`'s `hunpred`); and
  `StartFree`, like `ProverSwap`, is asked at every state: at an `E₀` that answers the prover's first transcript calls
  with zero-capacity states, a hit is a linear coincidence between a prover message and a leaf's first block over the
  fibre, not a `2^-1088` event.
  `ViewClasses L good rev δ` (`PostSwap`'s hypothesis): the prover's output law a function of the view at its coins
  (PlainZkTable's `ProverFacts.full` for the run from a simulator state: the run is deterministic given the
  permutation's answers, recorded in the output's edges), the output showing the opened rows (`ProverFacts.reveal`),
  the bad coins (`BadStar`) as `B` of mass `δ`. Like `StartFree`, `PostSwap` and `ViewClasses` are asked at every
  state `(E₀, V)`: an adversarial `E₀` may fix the coins the prover draws before reading the table (bad ones among
  them), so `δ` small for every `E₀` needs the same restriction of the states.

**`CutCore`'s middle hybrid, C1 ≈ C2** (`adaptHyb L false` against `adaptHyb L true`; `ZK5End.AdaptCutStatic`,
`AdaptCutDrive`, `AdaptCutFrozen`, `AdaptCutMid`, `AdaptCutRel`):

- `cutSwap_of_rel`: within the two hybrids' flags (`flagOpen L bad (qpo n)`: the honest opening's answers have a bad
  prefix) and `Pr[¬ Surj z]`, given **`FrozenRel L good rev D bad t₀`** (Lemma 2 along the opening frozen at the bad
  histories, on the answer's fibres).
- **`FrozenRel`, proved** (`AdaptCutRel`, the opening-only `histView`): the class of a table at the answers `h` is
  `openC`'s moves along `h` (`clsO`, `movesAlong`); a history is good (`GoodO`) where, at a `Surj` point, data with
  equal values at the claim's point have a mask shift keeping the out-of-domain answer and carrying classes onto
  classes (`ShiftAt`), and two tables with the same proof after `h` agree on the leaves `rev` reveals of it
  (`RowsAt`); **`badO L rev`** = not good. **`frozenRel_badO`**: `FrozenRel L good rev D (badO L rev) t₀` for every
  layout, `good`, `rev`, `D`, `t₀` (generic part over any masks and moves: `frzRelO`, `frz_shift`,
  `frzRelO_mass`). **`cutSwapO_W`**, **`cutSwapO_T`**: C1 ≈ C2 at `goodW`, `goodT`, the zero table, within the two
  flags of `flagOpen L (badO L rev) (qpo n)` and `3 · 2^-128 + εzW Qpre` (`εzT`). `frozenRel_of_good`: the same at
  any bad histories off which the history is good.
- **The leaves the proof shows** (`ZK5End.RevOpen`, `AdaptCutRevOpen`, `RevOpenBirthday`). A proof's openings carry
  rows and authentication paths, not positions, so `RevF L` takes the committed levels first, and
  **`revOpen L lv (c, claim) o`** is the leaves whose path in `lv` (`pathAt (treeH L) lv i`) is one of the proof's
  first `q0 n` openings' paths (`n` admissible, `≤ 64`; `∅` otherwise). **`rowsAt_revOpen`** (`6 ≤ L.n`): `RowsAt L
  (revOpen L) w c claim h` wherever `w`'s level-0 digests are distinct (`Distinct0`): the opening driven on `h` is
  mumbai's prover on the feed `h` (`nxtT_out`), whose first `q0 n` openings are the tree's at the level-0 positions
  (`proveClaimWith_fpop_openings`, `runFrom_reach0`), and a path names its leaf (`opened_leaf`). So
  **`goodO_iff_shift`**: `GoodO L (revOpen L) w c claim h ↔ (Surj L w.z → ShiftAt L w c claim h)` at `Distinct0`;
  the bad histories are **`badRev L w c claim h = Surj L w.z ∧ (¬ Distinct0 (treeH L) w.levels.toArray ∨ ¬ ShiftAt
  L w c claim h)`** (`frozenRel_revOpen`, `anyBad_badRev`), and **`cutSwapR_W`**, **`cutSwapR_T`** are C1 ≈ C2 at
  `revOpen` within `flagOpen L (badRev L)`'s two flags. The collision part is a birthday bound on the uniform chain
  answers' digests (`card_coll`, `card_notInj_le`): **`prNotDistinct0_simCommitPre`**, `≤ (2^height μ)² · 2^-256`
  from every state (`2^-214` at `W`, `2^-210` at `T`), which discharges `AdaptCutBadR`'s `εR`
  (`cutSwapR_W_birthday`, `cutSwapR_T_birthday`).

**`CutCore`'s first hybrid C0 ≈ C1: the edge order** (`ZK5End.EdgeOrder`, `ZK5End.EdgeOrderWT`). WP-H's hybrid
(`hybImpl`) looks a call up in `new ++ chains(revealed) ++ E₀` (the last leaf first), the simulator (`progOracle`
from `(E₀, [])`, `programOpened`) in `new ++ E₀ ++ openChains(revealed)` (the first leaf first). On **clean** chains
(`Clean (chains univ) E₀`: no chain edge shares an input or an output with another chain edge or an edge of `E₀` but
itself) the two agree for any computation: `permWith_swap` (`E₀` moved into the state, `Compat`), `permWith_congr`
(a functional list's order), `uniformAvoiding_congr` (a fresh draw reads the avoided list's members only);
**`hyb_run_open`**: the hybrid from `([], d₀)` is `openImpl` (`worldImpl` with `openChains(revealed)`) from
`(E₀, d₀)`, the state mapped by `· ++ E₀`. **`prEvent_not_clean`**: the chains are not clean with probability at most
WP-H's `leafErr c row E₀` over uniform answers (`next` injective: a later input or an output is a fresh state).
**`hyb_close_openW(S)`**, **`open_close_hybW(S)`**: `MerkleTagged.hybExpW(S)` against `openExpW(S)` within
`E_ω[leafErr]`, both ways. At `W` and `T` (**`edgeOrder_W`**, **`edgeOrder_T`**: `EdgeOrderAt`, any data oracle on
the masks): within `εcoll L |E₀| = leafBound N + N |E₀| 2^-1088 + 8 N |E₀| / 2^1600` (`expect_leafErr_E₀`;
`εcoll_le`: `≤ 2^-1041 + N |E₀| (2^-1088 + 8 / 2^1600)` at `N ≤ 2^23`).

**The good points and the out-of-domain point** (`ZK5End.GoodPoints`, `ZK5End.SurjZ`), for `CutCore`'s hybrids:

- **The deployed `good`**: `goodW = LayoutGood wLayout N2W`, `goodT = LayoutGood tLayout N2T` (the layout's points
  `List.ofFn (L.point p)` at data points meeting (N2)); `masksInvisibleAt_W`, `masksInvisibleAt_T`
  (`MasksInvisibleAt`, from `MasksInvisible`); `claims_good`: the verifier's witness and copy claims are good for
  `s ∉ K`.
- **`prEvent_simCommitPre_le`**: an event `R` of `simCommitPre μ`'s point, run from `(E₀, [])` with `|E₀| ≤ Qpre`,
  has probability at most `Pr_{z ← iidE μ}[R z] + εz μ Qpre`, `εz μ Qpre = (height μ + μ) · δq (Qpre + 2^height μ + μ)`
  (the tracked spine, `badB_simPreF`, from any state; the ideal run, `IdealLe.simPre`). **`prSurjZ_W`**,
  **`prSurjZ_T`** (`cutSwap_of_static`'s `Pr[surjB L z = false]`) and `prNotGW_W`, `prNotGT_T`: at most
  `3 · 2^-128 + εzW Qpre` (`47 · δq (Qpre + 2^21 + 26) ≤ (Qpre + 2^22) · 2^-185`), `3 · 2^-128 + εzT Qpre`
  (`51 · δq (Qpre + 2^23 + 28) ≤ (Qpre + 2^24) · 2^-185`).

**What remains**: `StepW`, `StepT` (Theorems 1 and 5 with the claim point chosen after the commitment, lifted to v5z;
`formal/V5zCore/README.md`, "Composition"). For `StepReveal`: `usedR ≤ 3,878,615` (`ValuesClose`'s one
hypothesis, true by evaluation); `PhaseGood5` (`s ∉ K` and the out-of-domain points in `GW`, `GT` but with small probability in the
simulator's phase). WP-O's `Zk5FS` bounds the phase **with uniform roots over the lazily sampled permutation**
(`challengePhase5`, `fiatShamirUniform5_closed`, `εfs5 ≤ 2^-163`); the simulator's roots are the Merkle hybrid's (the
tree over fresh leaf digests, `simCommitPre`, under `progOracle` with no programmed edge yet): a bridge from that phase
to `challengePhase5` (the root a fresh permutation output, as a tracked query) is needed before `PhaseGood5` follows
at `εSinK + εfs5 +` the out-of-domain points' bad mass.

**`NoConfBoundW`, discharged** (`ZK5End.NoConfW`): in `W`'s step, `T`'s programmed leaves (`vOf`) conflict with the
run's edges or `W`'s programmed ones with probability at most `κW Q = (Q + cW)(2^23 · |E| · c64^17 + 2^23 · 8 · c64^8)`
(`κW_le`: `≤ (Q + 2^48) · 2^-485`), `noConfBoundW : NoConfBoundW qoT κW`. A conflict is a chain answer's capacity
(lanes `17 … 24`) on an edge, or a leaf's first block on an edge's input (`conf_cases`). The capacities are deferred:
XORing a uniform shift into one chain answer's capacity keeps the chain answers' law and digests, so the run's law
(`run_shift`: `tCommit_deq`, the congruence `bodyX_deq` and the naturality `bodyX_map`); averaged over the shift, `2 · L ·
2^-512` an answer (`capBad_le`). The fake table is drawn last (`bodyX_bindK`), its mask uniform up to the answer's
`2^192` values and every leaf's first block onto `K^17` from it (`blockFreeT`): `L · 2^192 · 2^-1088` a leaf
(`startBad_le`). **`stepW_closed`**: `StepW (fun Q ↦ epsW ε κW (4 Q + QrWT) + δT)` from `C5.WiringCheck5` and
`AdaptOne wLayout goodW ε` alone.
