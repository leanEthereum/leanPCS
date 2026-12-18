<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `ZK5End`: v5z is zero knowledge over plain WHIR (WP-P)

WP-P of [`docs/LEAN_V5Z_PLAN.md`](../../docs/LEAN_V5Z_PLAN.md) §2(e). Build:
`cd formal/EndToEnd && lake build ZK5End` (on a build host, never the Mac; `#guard_msgs` checks the axioms).

- **`ZK5End.Defs`**: the experiment of v5z over a PCS (`pcsExperiment5`; the deployed one `realExperiment5`, plain
  WHIR on the masked layouts, uniform `Coins5`), `ZeroKnowledgeWith5` (`Security.lean`'s `ZeroKnowledgeWith` for
  `Proof5`), the simulator's model `progOracle` (the lazily sampled permutation with programmed edges behind its own,
  `MerkleHide.permWith`), the plain PCS simulator (`simCommit`: fresh level-0 chain answers, the tree over their
  digests, the out-of-domain point from the root; `simOpen`: a table of the layout with the claim's value and the
  committed answer, its mask uniform on the answer's fibre, mumbai's honest prover with the committed levels, then
  **only the opened leaves' chains programmed**, after the proof: `revOpen`'s leaves, read off the proof's Merkle
  paths against the committed levels, `ZK5End.RevOpen`), the hybrids `hyb5 simW simT`, and **`simulator5`** in v5z's transcript order.
- **`ZK5End.Solve`**, **`ZK5End.Explicit`**: the simulator makes no choice. `fakeData` and `maskShift` are explicit
  linear solves (`Solve.solveLin`: a greedy scan keeps at most three coordinates whose weights are independent, then
  the unique solution on them, `fakeData_unique`, `maskShift_unique`), meeting their specifications (`fakeData_spec`,
  `maskShift_spec`, `fixMask_spec`); `simulator5_eq_with`: `simulator5` is the template `simulator5With` at those two
  functions, a function of the statement only.
- **`ZK5End.End`**: `zeroKnowledge_plain_of_steps` (the chain every end theorem uses) and **`V5z.zeroKnowledge_plain`**
  (superseded, unused: the chain under the three steps as hypotheses at the bounds first expected; the end theorem is
  `V5z.End.zeroKnowledge_plainWhir`, below), `ZeroKnowledgeWith5 (realPcs …) simS₀ simulator5 progOracle ζ`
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
  `fakeData` at the open query; C2 ≈ C3 is proved, `c2c3_W`, `c2c3_T`).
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
- **C2 ≈ C3, proved** (`ZK5End.AdaptCutAll`): `simOpen` programs, after the proof, the leaves `revOpen` reads off
  it, the order C2 (`hybOpen`) has at `rev = revOpen L`, so the two differ only in the mask: C2's `fixMask` of the
  commitment's own `r`, C3's of a fresh `r'`. `within_of_ysClose` splits the simulated prefix; at a good claim
  (`MasksInvisibleAt`, `flagOf_eq`) both fibre sums are the fake data's fibre sum of `openRun` at `revOpen L`
  (`hybCont_fib`; `cutCont_fib`: the fresh mask moved onto the fibre, `sum_fixMask`, `fibMass_eq`, `layoutOf_W`,
  `layoutOf_T`), so they are equal (`fibSum_c2_c3`) and **`c2c3`**: `Within C2 C3 Pr[¬ Surj z]`. **`c2c3_W`**,
  **`c2c3_T`**: at `goodW`, `goodT`, `rev = revOpen`, within `3 · 2^-128 + εzW Qpre` (`εzT`), from at most `Qpre`
  edges. No leaf-programming error.
- **Superseded, unused by the chain** (they compared the earlier `simOpen`, which programmed every leaf before the
  prover, with C2; kept building): `LeafSwap` (`AdaptCutAll`), `leafSwap_of` (`AdaptCutLeaf`), `ProverSwap`,
  `StartFree` (`ProverSwapCost`, `ProverSwap`), `PostSwap`, `PostClasses`, `ViewClasses` (`PostSwapAvg`, `PostSwap`,
  `PostSwapView`), `allRun`, `midRun`. `StartFree` needed a Schwartz–Zippel argument against adversarial start
  states; the new `simOpen` removes it from `CutCore`.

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
- **C1 ≈ C2 from the coins only** (`ZK5End.AdaptCutShift`, `AdaptCutOod`, `AdaptCutOodInv`). `ShiftBadStarO`
  (proved, `shiftBadStarO`) replaces `ShiftBadStar` at states where the commitment's point is the opening's
  (`OodAt`), so `cutSwapR_W_ood`, `_T_ood` need the prefix's invariant `PreInv L (OodAt L) (preOne L true D mid)
  (E₀, [])`. **`preInv_oodAt`** proves it: a run over the simulator's `π` computes its value over every function
  agreeing with its final edges (`simImpl_val`), so `simCommitPre`'s point is drawn from its root over the final
  edges (`simCommitPre_ood`); recorded forward answers stay (`Keeps`: `progOracle_keeps`, `liftSim_keeps`; an inverse
  call draws its input outside the recorded ones while fewer than `2^1600` edges are recorded), given
  `Qpre + 2^height n + n + Q < 2^1600` (`preInv_oodAt_W`, `_T`: `Qpre + Q < 2^1599`). The size condition costs
  nothing (where it fails the bound is `≥ 1`), so **`cutSwapR_W_final`**, **`cutSwapR_T_final`**: C1 ≈ C2 at
  `revOpen` within `2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + 2^-214) + 3 · 2^-128 + εzW Qpre` (`2^-210`, `εzT`
  at `T`) from `SimCoinsFree` and `SimCoinsPoint` alone.
  For the other consumers: **`OodRec n root z s`** (the point recorded at `s`; `oodAt_iff`), `OodRec.keeps`,
  **`oodPointWith_simPerm_rec`** (recomputing a recorded point returns it on the whole support, keeping the recorded
  answers), `simCommitPre_oodRec`, **`simCommit_oodRec`** (`simCommit` records its point, its answer keeping the
  recorded answers, e.g. `keeps_pure`), `keeps_simImpl`, `liftSim_keeps`; **`lamPre_ood`**, **`preOne_lamPre`** (`_W`,
  `_T`): after the prefix, a kept claim of `L.n` coordinates on the commitment's root has `lamPre`'s out-of-domain
  point the commitment's `z` (PostLam's replay); **`simCommitPre_run_lamPre`** (`_W`, `_T`): the same after
  `simCommitPre` and any run of at most `Q` calls; **`lamPre_len`**: `lamPre` adds at most `B + 4 + n` edges
  (`B` the claim's blocks); `keeps_program_nil`.

**The simulated coins' bridge, `SimBridge`, proved with no error** (`ZK5End.SimBridge`): the coins read off the
final edges after the opening (`simCoinsExp`) have the law of the coins the opening computes (`simCoinsM`).
`coinTail` is a prefix of mumbai's `proveClaimWith` (`Pfx`: `c₁ = g <$> pre`, `c₂ = pre >>= rest`; `pfx_coinTail`,
segment by segment against the verifier program, `pfx_reads`, `pfx_lane`, `pfx_samples`, `pfx_queries`, given
`LadderShape`); the path over a function is `coinTail`'s (`simCoins_eq`, `trace_parts`); the simulator's `π` keeps
every forward answer (`simPerm_facts`), so a run's value is its value over the final edges (`run_consistent`); the
opening is driven to its end (`queryCost_openC`). **`simBridge_of`**: `SimBridge L nq good 0` where good points have
`L.n` coordinates; **`simBridge_W`**, **`simBridge_T`**: at `goodW`, `goodT`, every `nq`, `εB = 0`.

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

**The cut game in the simulator's order is C1** (`ZK5End.HybOpen`, `CutChain.HybOpenEq`): **`hybOpenEq`** (for
`6 ≤ n ≤ 64`, `MasksInvisibleAt L good`, any `rev`), **`hybOpenEq_W`**, **`hybOpenEq_T`** (at `goodW`, `goodT`): the
cut game `cutTG` run against `openImpl` (the mask and the chain answers uniform) outputs `true` as often as
`adaptHyb L false`. Against `openImpl` the fixed edges are `[]` until the opening has output, then the opened leaves'
`openChains` (`run_cutG_open`: `run_cutG` with `run_driveSV`, `run_driveGV`, `post` in the simulator's model with
those edges programmed, `run_liftComp_worldImpl_prog`); `adaptHyb` draws the mask and `simCommit`'s answers first
(`adaptHyb_eq_body`, `sampP`, `FlagStep.ysP`), its cut is the game's (`badOne_table`), its opening over `simPerm` from
no programmed edge is `lazyFwd`'s (`run_simImpl_nil`), and `programOpened` on `revList` programs the same
`openChains` (`chains_eq`, `stackWordFast_rowOf`, `ysAt_encYs`).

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

**The assembly** (`ZK5End.Assemble`, `AssembleBound`, `AssembleTotal`). For each table (`W` at `goodW`, `T` at
`goodT`, `rev = revOpen`) `CutCore` is the chain C0 = `adaptCut L false` ≈ C1 = `adaptHyb L false` ≈ C2 =
`adaptHyb L true` ≈ C3 = `adaptCut L true` (`cutCore_W`, `cutCore_T`):

- C0 ≈ C1: `CutChain.c0c1_W'` (`HybOpenEq` proved, `HybOpen`), its flag in the simulator's order at most C1's flag
  of `badRevOpen = badRev ∨ badV ∨ notDistinct0` (`CutChain.flagLeCut_revOpen`); C1's flag through the opening's
  coins (`prFlagX_W_le_I`): `badRev` by `ShiftBadStarO`, `badV` by `CutBadV.flagBadStarXI_badV_W`,
  `notDistinct0` by the birthday bound; the size condition (`Q < 2^124`, `Qpre < 2^192`) paid by `εzW Qpre`
  (`flagC0W`, `prFlagC0_W`);
- C1 ≈ C2: `cutSwapR_W_final` with `SimCoinsClosed`'s `simCoinsFree_W`, `simCoinsPoint_W`;
- C2 ≈ C3: `c2c3_W`.

The chain's error at `Q₁` calls of `mid`, `Q` of the environment and `Qpre` edges (`cutW εC εP Q₁ Q Qpre`) is
folded into a function of `Q + Qpre` by a supremum over the splits (`εcutW`), and with `FlagStep.flagStep_W`,
**`adaptOne_W : AdaptOne wLayout goodW εOneW Qpre`**, `adaptOne_T`, and **`stepT_final hW : StepT (εOneT (4 Q +
QrTW) + δT)`**, no other hypothesis. With `stepW_final` (below): **`V5z.End.zeroKnowledge_unconditional`**.

**The bound.** `εOneW_le`, `εOneT_le`: `εOne N ≤ (N + 2) 2^-122 + (N + 2^30)² 2^-200` (`N = Q + Qpre`; the chain's
error at a split is at most `4 (Q₁ + 1) 2^-124 + 30 · 2^-128 + 27 S + 4 Z`, `S = (N + 2^30) 2^-180`,
`Z = (N + 2^30)² 2^-250`: the grinding of `λ` four times, `PostLam`'s and the out-of-domain point's `3 · 2^-128`,
the rest). **`V5z.End.zkBound_le`**: for `Q ≤ 2^64`,

  `ζ Q ≤ (Q + 2^46) · 2^-119 + (Q + 2^46)² · 2^-195 + 2^-123`,

about `2^-73 + Q · 2^-119`. **Where the floor `2^-73` comes from**: `PreLam`'s grinding factor, `(Q + 1) · avgZL`
(`SimCoinsPre`, `SimCoinsRest`: `mid` may run the claim's sponge up to `λ` for several claims before it picks one),
charged at `2^-124` a call on every call of `AdaptOne`'s `mid` (between the tested table's commitment and its claim),
four times in each step's chain (twice in C1's flag for C0 ≈ C1, twice in C1 ≈ C2). `AdaptOne`'s one-argument `ε`
puts all of the reduction's `4 Q + QrTW` calls there (`QrTW ≈ 2^46.7`). Even split into the calls of `mid` and the
edges before (`Qpre`), `T`'s `mid` keeps `W`'s opening (`qoW ≈ 2^45.1` calls) and the index's opening (`midT₂`,
`qpo 24 ≈ 2^45.1`), mostly their proofs of work (`2^25` nonces a round), so `T`'s floor would stay about `2^-76`;
`W`'s `mid` is `T`'s simulated commitment (about `2^25` calls), about `2^-97` once split. Two ways out: count only
the calls that can complete `T`'s claim sponge up to `λ` (a second, shaped cost threaded through `AdaptOne`; the
tracked prover model `runF` gives `W`'s and the index's openings' call shapes: their sponges' and nonce searches'
inputs are not `T`'s claim sponge's states); or a hybrid moving `W`'s and the index's openings after `T`'s opening
(into `post`, `2^-870` a call): free in the real world, in `T`'s simulated world it costs `W`'s calls hitting `T`'s
programmed leaves.

**The floor, mostly an artifact of the call count** (`ZK5End.TightCost`, `TightSteps`, `TightTotal`): `qpo n`
charges each of WHIR's `40,481` quarters (`Prog.Costs`) a full tree of `13 · 2^26` blocks and a proof of work,
`qpo ≈ 2^45.1`, 13/14 of it the trees. `TightCost.PCosts G` charges each operation its own blocks (a read or a
sample `1`, a proof of work `G = 2 fuel + 2`, a commitment of height `h` `13 · 2^h + 2`, an opening `0`);
`costsP_whirLevels` follows `Verifier/Cost.lean`'s WHIR chain (`whirCostP`), `cost_runFromWithHashP` the prover's
runner, `queryCost_proveClaimWith_tight` the opening. Decided over the ladders at rate `1` (`whirLE_24`, `_26`,
`_28`): `qpo24T = 341,934,320`, `qpo26T = 361,103,634`, `qpo28T = 508,297,516` (five or six proofs of work of
`2^26 + 2` blocks, the level trees about `2^24.7`). So `QrTWT = 2 qoWT + qIdxT = 1,066,763,062`,
`QrWTT = 2 qoTT + qIdxT = 1,361,150,826` (`< 2^31`), `stepT_tight`, `GlueW.stepW_tight` (`W`'s lookups' bound at
the smaller count by `noConf_shift`), and **`V5z.End.zeroKnowledge_unconditional'`**, **`V5z.End.zkBound_le'`**:
`ζ Q ≤ (Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123`, about `2^-89 + Q · 2^-119`.
**`V5z.End.zeroKnowledge_plainWhir`** is `zeroKnowledge_unconditional'` with its instance arguments (the masks'
samplers, `Fintype Digest`, absent from the statement) supplied; `zeroKnowledge_plainWhir_exists` packs it with
`zkBound_le'`. These are the end theorems to cite; their one hypothesis is the evaluated `WiringCheck5`.

**Superseded** (kept building): `StartBoundW`, `ProverStartT`, `RestCostT`, `RestIdealT`, `GoodTHBoundW`
(`stepW_closed'`, `stepW_closed''`, `stepW_of_rest`): `W`'s step by `stepW_final` instead. `usedR ≤ 3,878,615` and
`PhaseGood5` are proved (`stepReveal`).

**`NoConfBoundW` from the opened leaves' first blocks** (`ZK5End.NoConfW`): in `W`'s step, `T`'s simulated opening
runs `T`'s prover on the fake table (in `bodyX`, `postPre`), then programs the opened leaves (`vOf`: `revOpen`'s
leaves' chains, at most `4 · 2^23` edges, `length_vOf`); they conflict with the run's edges or `W`'s programmed ones
with probability at most `κW ρ Q = ρ (Q + cW) + (Q + cW) · 2^23 · 8 · c64^8` (`κW_le`: `≤ ρ (Q + cW) + (Q + 2^48) ·
2^-486`), **`noConfBoundW_of_start : StartBoundW ρ → Monotone ρ → NoConfBoundW qoT (κW ρ)`**. A conflict is a chain
answer's capacity (lanes `17 … 24`) on an edge, or an opened leaf's first block on an edge's input (`StartBad`,
`conf_cases`). The capacities are deferred: XORing a uniform shift into one chain answer's capacity keeps the chain
answers' law and digests, so the run's law (`run_shift`: `tCommit_deq`, the congruence `bodyX_deq` and the
naturality `bodyX_map`; `T`'s prover and `revOpen` read the levels only); averaged over the shift, `2 · L · 2^-512`
an answer (`capBad_le`). **Left: `StartBoundW ρ`** (the first blocks): the fake table is no longer drawn last, `T`'s
prover runs on it before the programming, so its calls (functions of the table) must not hit an opened leaf's first
input (a Schwartz–Zippel bound over the folding challenges, about `2^42` pairs at `2^-190`); the environment's edges,
drawn before the table, cost `|E| · 2^-1088` a leaf and an edge (`prEvent_start_le`, kept). **`stepW_closed`**:
`StepW (fun Q ↦ epsW ε (κW ρ) (4 Q + QrWT) + δT)` from `C5.WiringCheck5`, `AdaptOne wLayout goodW ε` and
`StartBoundW ρ` (`ρ` monotone).

**`StartBoundW` reduced to `T`'s prover's own edges** (`ZK5End.NoConfStart`): the run split before `T`'s opening
(`bodyX_postPre`: `post₁`, then `tOpenRun`, the fake table and `T`'s prover), every edge of the final state is one of
the state `s'` before the fake table (the table drawn after it: every one of the `2^23` leaves' first blocks meets it
with mass `|E| · c64^17`, `prEvent_tOpen_pre`; the state only grows, `liftSim_grow`, so `s'` has at most `Lb` edges)
or a new one, made by `T`'s prover. **Left: `ProverStartT δ`**: from any state of at most `Lb` edges, `tOpenRun` adds
an edge whose input is an opened leaf's (`revOpen`) first input with probability at most `δ Lb`.
**`startBoundW_of_prover : ProverStartT δ → StartBoundW (ρW δ)`**, `ρW δ Lb = Lb · 2^23 · |E| · c64^17 + δ Lb`
(`ρW_le`: `≤ Lb · 2^-873 + δ Lb`; `κW_ρW_le`: `κW (ρW δ) Q ≤ δ (Q + cW) + (Q + 2^48) (2^-873 + 2^-486)`), and
**`stepW_closed'`**: `StepW` from `C5.WiringCheck5`, `AdaptOne wLayout goodW ε` and `ProverStartT δ` (`δ` monotone).

**`ProverStartT`, toward a proof** (`ZK5End.ProverTracked`, `ProverStart`, `ProverStartPat`; **superseded**, kept
building: `StartBoundW`, `ProverStartT`, `RestCostT`, `RestIdealT`, `GoodTHBoundW` and `NoConfStart`'s route are
unused by the chain since `stepW_final` below):

- **The prover's run with tracked queries** (`V5z.Tracked`): `runF P fuel prog S sp cs`, mumbai's `runFrom` as an
  `FProg` (`EndToEnd/ZK/PcsFresh.lean`), every permutation call a tracked query (the sponge's duplexings `duplexF`,
  `absorbSF`, `squeezeSF`; the nonce search `powStepF`, `searchF`, `findNonceF`; the Merkle trees' Keccak-256 blocks
  `buildTreeF`), but the proof-of-work step repeated after a successful search (a `.step`). **`interpWith_runF`**:
  `interpWith P (runF P …) = runFrom P …` for every `P`; the pieces and the coins' steps (`readsF`, `sampleF`,
  `laneRoundsF`, `samplesF`, `queriesF`) likewise. **`proveClaimWith_split_lam`**: the opening is `prefixP` (the
  claim's sponge, the root's halves, the out-of-domain point, `λ`: no table read), then `interpWith P (restF P …)`.
- **`tOpenRun_split`**, **`tOpenRun_swap`**: `T`'s opening before its leaves is the fake table, `prefixP simPerm`, the
  tracked rest; in distribution, the fake table may be drawn after the prefix.
- **B1, the calls of fixed shape** (`ProverStartPat`): a duplexing with at most three scalars pending fixes at least
  `7` of lanes `0 … 16` (`duplexInput_matches`, `duplexPats`), a Merkle parent's block lanes `8 … 16`
  (`nodeBlock_matches`); a leaf's first input matching a pattern of `k` lanes has mass `|E| · c64^k`
  (`prEvent_start_lanes_le`, `prEvent_row_pat`); **`prEvent_tableBadPat`**: some leaf of `T` matches a duplexing's,
  a parent's or the degenerate pattern (`degPat`) with probability at most `εPat ≤ 2^-228`;
  `prEvent_fakeTable_fixed`: a leaf's first input among `|l|` inputs fixed before the table, `|l| · 2^23 · 2^-896`.

**`StepW` closed: `T`'s prover's log in front of `T`'s leaves** (`ZK5End.EmulateShadow`, `WFilterLog`, `WFilterGlue`,
`WFilterConf`). `T`'s prover runs on the fake table before `T`'s opened leaves are programmed, so it may already have
called an opened leaf's first input; the edge it made then **shadows** the programmed one (`progOracle` looks its own
edges up first). So `W`'s environment logs `T`'s prover's forward calls (`logRun`; the log changes and costs nothing,
`fst_logRun`, `qcr_logRun`) and keeps privately, for forward calls, the log in front of the leaves, for inverse calls
the leaves (`postL`: `emulate2 (log ++ vOf x) (vOf x)`):

- **`close_prog_emulate2`**, **`close_emulate_prog2`** (`EmulateShadow`): `Emulate`'s two bounds (`Q δ`, `2 Q δ`,
  `δ = |V| / (2^1600 − Lmax)`) with `NoConf` replaced by the lookups' agreement `Agree V Vf W E` (the programmed
  oracle's forward lookup is `Vf`'s, else `E ++ W`'s; its inverse lookup `V`'s, else `E ++ W`'s), which fresh answers
  keep (`agree_fwd`, `agree_inv`).
- **`logRun_facts`** (`WFilterLog`): run in the simulator's model, a computation with no inverse call (mumbai's prover:
  `fwdOnly_proveClaimWith`) ends with every logged edge the state's forward answer and every new edge's input logged.
- **`adaptiveSimW2_of_noConfL`**, **`stepW_of_noConfL`** (`WFilterGlue`): `AdaptGlueW`'s chain with the log: the
  hybrid is `bodyX` with the log then programming `vOf` (`coreP_eqL`), `AdaptOne` applies to `postL`, within
  `epsW ε κ` given `NoConfBoundWL qoT κ` (the lookups disagree with probability at most `κ Q`).
- **`noConfBoundWL : NoConfBoundWL qoT (κW (ρW 0))`** (`WFilterConf`): the lookups agree (`agree_of`, `agree_vOf`)
  unless a chain answer's capacity is an edge's (`capBad_le`) or an opened leaf's first block is the input of an edge
  made before `T`'s fake table (`prEvent_tOpen_pre`); `T`'s prover's own edges are logged and cost nothing.
  `κW (ρW 0) Q ≤ (Q + 2^48) (2^-873 + 2^-486)` (`κW_ρW0_le`).
- **`stepW_final (hW : C5.WiringCheck5) (hA : ∀ Qpre, AdaptOne wLayout goodW ε Qpre) : StepW (ζW ε)`**,
  `ζW ε Q = epsW ε (κW (ρW 0)) (4 Q + QrWT) + δT`, and **`V5z.End.zeroKnowledge_unconditional`**: v5z is zero
  knowledge over plain WHIR given only `WiringCheck5`, within
  `ζW εOneW Q + (εOneT (4 Q + QrTW) + δT) + εReveal`.

**Zero knowledge with a pre-proof phase** (`ZK5End.Pre*`). `ZeroKnowledgeWith5` is about one proof from an empty
permutation, the statement and witness fixed before it. `ZeroKnowledgeWith5Pre` lets the distinguisher first make
`Qpre` calls of `π`, `π⁻¹` (`A : PreAdv5 σ`, a computation of the model), choose the statement and witness from their
answers, then make `Q` calls on the proof (`D st`); outside the relation both worlds give `false`.

- **`PreDefs`**: `pcsExperiment5Pre`, `realExperiment5Pre`, `idealExperiment5Pre` (the simulator's oracle answers both
  phases from `simS₀`), `ZeroKnowledgeWith5Pre`; `zeroKnowledgeWith5_of_pre` (it gives `ZeroKnowledgeWith5 … (ζ 0)`);
  the hybrids `hyb5Pre simW simT`, the steps `StepTPre`, `StepWPre`, `StepRevealPre` and the chain
  `zeroKnowledge_pre_of_steps`.
- **`PreEnv`**: `AdaptiveSimT`, `AdaptiveSimW2` quantify over every environment from the empty state, so the
  pre-proof phase goes into `pre₀` (`preTP₀ A`, `preWP₀ A`), the later parts carrying its output; the relation checked
  at the first part returning a verdict. The bad openings behind it (`flagTP`, `flagWP`; `FlagTPre`, `FlagW2Pre`) and
  `W`'s environment carrying `T`'s bad claim into `W`'s claim's commitment (`midWF₁`, `midWF₂`, `bumpC`; `flagWF`).
- **`PreStepT`**, **`PreStepW`**: `hyb5Pre` is `T`'s (`W`'s) adaptive experiment at those environments
  (`hyb5Pre_eqd_adaptT`, `hyb5Pre_eqd_adaptW2`), their calls at most `4 Q + Qr + Qpre` (`costTP`, `costWP`):
  `stepTPre_tight : StepTPre (εOneT (4 Q + QrTWT + Qpre) + δ)` given `FlagTPre goodT δ`, `stepWPre_tight :
  StepWPre (epsW εOneW κT (4 Q + QrWTT + Qpre) + δ)` given `FlagW2Pre goodW δ`.
- **`PrePhase`**, **`PreReveal`**: the simulator's challenge phase from any `(E₀, [])`, `|E₀| ≤ Qpre`
  (`phaseGoodPre`, `εfsPre Qpre = 100 δq (Qpre + 2^24) ≤ (Qpre + 2^24) · 2^-184`), with `GoodF` (`Good5`, `α ∉ A`,
  `s ∉ S α`); the hybrid's phase off `GoodF` (`hybPhaseBad_pre`, by `trace_le_approx` from any state);
  `stepRevealPre : StepRevealPre (εRevealPre Qpre)`, `εRevealPre_le : ≤ 2^-125 + (Qpre + 2^24) · 2^-184`.
- **`PreFlagSwap`**, **`PreFlagT`**, **`PreFlagW`**: `FlagStep` reversed (`flagStepRev`: the real commitment's bad
  claim at most the simulated one's plus `εFlag`), the swaps `flagExpT_swap`, `flagExpW2_swap`, the reshapings (T2,
  W0); `flagTPre_le'`, `flagWPre_le'`: both pre-proof flags at most `flagWF goodW goodT true` (both tables simulated)
  plus `εFlag` terms, `εFlag L N ≤ (N + 2^30) · 2^-180`.
- **`PreFlagH`**, **`PreFlagH1`**, **`PreFlagEnd`**: in the world `true, true` the flag is the hybrid's challenge phase
  then the prover's reduction (`bodyWF_le`, `phaseFlag`); at `α ∉ alphaBad`, `s ∉ badS alphaBad α`, `s ∉ K` the
  reduction's claims are the honest tables' at good points over any function agreeing with the final edges
  (`flagFinH_false`, `badWT_false`: `simImpl_val`, `reduce5_core`, `honestClaims5_end`), so `flagWF_true_le`:
  at most `εH Qpre = εRevealBad + 2 εPhF alphaBad (5 · 2^23 + 12) Qpre`; `flagTPre_goodT : FlagTPre goodT δTP`,
  `flagW2Pre_goodW : FlagW2Pre goodW δWP`, given `WiringCheck5`.
- **`PreEnd`**: **`V5z.zeroKnowledge_pre`**: `ZeroKnowledgeWith5Pre (realPcs …) simS₀ simulator5 progOracle ζPre`
  given `WiringCheck5`, `ζPre Qpre Q = [εOneT (4 Q + QrTWT + Qpre) + δTP] + [epsW εOneW κT (4 Q + QrWTT + Qpre) +
  δWP] + εRevealPre Qpre`.
- **`PreBound`**: **`V5z.Assemble.ζPre_expr_le`**: for `N = Q + Qpre ≤ 2^64`, `ζPre`'s terms are at most
  `(N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-109` (`steps_le'` at `4 Q + Qr + Qpre` calls; the flags' `εH`,
  about `2^-124`, the swaps' `εFlag` and `εRevealPre` folded into `2^-109`). The pre-proof calls count like the
  post-proof ones (they enter `AdaptOne`'s one-argument `ε` through the prefix's edges).

**Zero knowledge for several proofs under one permutation** (`ZK5End.Multi*`). The distinguisher is an interactive
computation `A : OracleComp MultiSpec Bool` (`MultiSpec`: the model's oracles and proof requests, a statement and a
witness answered by a proof or `none`), of at most `k` requests and `Q` calls of `π`, `π⁻¹`, interleaved as it likes.

- **`MultiDefs`**: the real world (`pcsExperiment5Multi`: one lazily sampled permutation, each request in the relation
  answered by the honest prover with fresh coins, `none` outside it), the ideal world (`idealExperiment5Multi`: the
  simulator's oracle answers every call, the simulator every request in the relation, one state shared by all),
  **`ZeroKnowledgeMulti5 pcs s₀ sim simOracle ζ`** (within `ζ k Q`, both ways).
- **`MultiSim`**, **`MultiFree`**: `simulator5` over its five operations (`simulatorG`; `simulator5_eq_G`, by
  definition; `simulatorG_hom` through a monad morphism), as a free program (`simFree`: `π`, the coins, programming
  `progQ`, and a mark `markQ` at each simulated proof's start); the distinguisher with each request replaced by a mark
  and `simFree` (`flat`). Its runs: the simulator's world (`trueF`, `trueMulti_eq`), with a **ghost** (`trueG`: the
  state at the last mark `ref`, the inverse calls' edges since `invNew`, a **flag** set by a programming one of
  whose edges has its input an input of `ref` or `invNew`, or its output an output of `ref` or of the state:
  `badProg`), and **the private emulation** (`layerF`, `emulRun`: a computation of the model keeping its own log of
  forward answers, of inverse answers and the edges it programmed, `π` asked otherwise; `run_layerF`: in the simulator's
  model it is `emulF`).
- **`MultiCouple`**: **`close_core`**: the simulator's world and the emulation are within
  `Qπ · (D · cInv) + Pr[flag]`, both ways (the invariant `Inv`: the lookups agree in both directions, the logs hold
  the underlying answers, an edge whose input is neither `ref`'s nor an inverse call's since is in the forward log; a
  programming keeps it unless it is bad, `Inv.prog`).
- **`MultiHyb`**: the hybrids `hybRun j A` (the first `j` requests in the relation real, the rest simulated;
  `real_eq_hyb`, `ideal_eq_hyb`), the cut at the `i`-th request (`cut`, `hybRun_cut`, `cut_supp`, `qca_cutW`), a
  budget cap (`capRPO`).
- **`MultiCost`**: the calls of a proof: `Creal = 1,266,385,798` (`queryCost_pcsAnswer`), `Csim = 1,224,442,758`
  (`costPi_simFree`), the programmed edges `Pmax = 4 (2^21 + 2^23)` (`costProg_simFree`); the flattened and emulated
  distinguisher's (`costPi_flat`, `queryCost_emulRun`).
- **`MultiBudget`**: sizes along the runs (`size_liftSim`, `size_simulator5`), **`close_emulate`** (the ideal world's
  continuation against its emulation), **`prFlag_flat_le`** (the flag's budget, `Common.prEvent_run_bad_le`: at most
  `(Q + k (Csim + Pmax)) β` given one simulated proof's bound `FlagCall β N`).
- **`MultiFlag`**, `MultiFlagSeg`, `MultiFlagHT`: `FlagCall` discharged (`flag_call_le`, `βcall_le`: at most
  `(N + C + 2^32) · 2^-480`; by Hoare-style triples over the free program, `Flag.HT`) (one simulated proof's programmed edges are its opened leaves' chains: their
  first inputs from the fake table's uniform mask, their later inputs' capacities and their outputs fresh uniform chain
  answers, against the state at the mark and the simulated proof's own fresh answers).
- **`MultiStep`**, **`MultiChain`**: step `i` (`G_{i+1}` against `G_i`) is one application of `zeroKnowledge_pre`: the
  pre-proof phase is the distinguisher cut at its `i`-th request, the earlier proofs real (a computation of the model,
  `Q + i · Creal` calls); the post-proof phase is the continuation with the later requests simulated and their
  programming kept privately (`emulRun`, at most `Q + k · Csim` calls); `step_real`, `step_ideal` within `eD` of the
  hybrids; **`chain`**: the sum over `i < k`.
- **`MultiBound`**, **`MultiEnd`**: `eD ≤ 2^-111`, each step at most the pre-proof closed form at
  `N = 2 Q + k · 2^32` with `2^-108`; **`V5z.zeroKnowledge_multi`**: `ZeroKnowledgeMulti5 (realPcs …) simS₀ simulator5
  progOracle ζMulti` given `WiringCheck5`, `ζMulti k Q = k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)` for
  `N ≤ 2^64` (`1` otherwise). The order of the hybrids matters: with the earlier proofs simulated, the challenged honest
  prover would run against programmed edges it cannot see privately (and the distinguisher chooses its witness after
  the earlier proofs); with the earlier proofs real, the pre-proof phase is a computation of the model and every
  emulated programming is checked only against edges fixed before its simulated proof drew its randomness.

**Simulation-extractability** (library `SE5`, `formal/SE5`) reuses the private emulation (`layerF`, `emulF`), the
coupling `close_core` and the flag's bound `flag_call_le`: an adversary with simulated proofs of statements of its
choice (no witness, `simulator5` on every request) is run, with its record of calls (`V5z.SE.shadow`) and the verifier,
as one free program; its emulation is a knowledge-soundness adversary, and where the challenge proof's verification
calls no programmed edge the verdict is replayed on the real permutation (`V5z.End.simulationExtractable`, no
hypothesis; [`docs/membership/V5Z.md`](../../docs/membership/V5Z.md) §4.1).
