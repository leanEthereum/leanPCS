<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# formal/: Lean 4 statements and proofs of the deployed protocols

The Lean states the deployed protocols of this commit (`Spec/`: the Rust transcribed, checked against it by the
differential runners), their security statements (`Security/`) and proves them (`Proofs/`): membership v5g, π1-rec4,
π2v13 in its two folds (D8t's fold values, S32's block fold) and the recursion, every PCS claim opened by leanPCS,
every proof a proof frame of the EIP draft; and the ML-DSA-87 benchmark on v5p ("ML-DSA-87 and v5p").

## What is proved

**`EipFormal.theorems_hold (h : EipFormal.Hypotheses) : Security.EipTheorems …`** (`Proofs/all/EipFormal.lean`): every
statement below, at leanPCS's extractor and simulator, membership's extractor and simulator, π1-rec4's extractor and
π2's witness's cells. `Hypotheses` holds the evaluated checks and the named assumption listed after this section; what
else the statements rest on is under "Trusted". Its axioms are Lean's own, pinned by `#guard_msgs in #print axioms`:
`[propext, Classical.choice, Quot.sound]`, as are those of the theorems the tables below name (each package's
`Axioms.lean`); every other declaration is audited against the same three ("Maintaining the proofs").

- **Each part from its own hypotheses.** `Security.EipTheorems` has four parts, each proved on its own:
  `EipFormal.leanPcs_holds : LeanPcsTheorems …` and `pi1_holds : Pi1Theorems …` from no hypothesis,
  `membership_holds : MembershipHypotheses → MembershipTheorems …` (`wiring` for completeness and zero knowledge,
  `index` for the model), `recursion_holds : RecursionHypotheses → RecursionTheorems …` (`graph`, `instances`,
  `pi2Setups` for `pi2Model`, `pi1Setups` for itself, `contracts` for `pi2Contracts`, `witness` and `witnessUniform` for
  the recursion's two statements). `theorems_hold` joins them, `Hypotheses` being `MembershipHypotheses` and
  `RecursionHypotheses`: if `WitnessUniform` failed at some commitment, the recursion's part would say nothing, the
  others would stand.
- **The model.** Every bound is at an adversary of `Q` calls of the permutation `π`, `π⁻¹` (Keccak-f[1600] as a random
  permutation, `Security.Probability`): the transcripts' Fiat–Shamir, leanPCS's trees, the setups' commitments and
  membership's frame's `pcs_statement` are calls of it. The relations (membership's `x`'s hash, SHAKE256 with the tag
  `membership-x` read to 80 bytes, and its Merkle path and message of `h40`, SHAKE256-320 with the tags
  `membership-node`, `membership-msg`; π1's `KvHolds`),
  π2's circuit and the recursion's `pcs_statement` use the fixed Keccak-f[1600] (`Spec.Frame.keccakPermutation`):
  membership's tree is a SHAKE256-320 of the same padding as leanPCS's, but evaluated outside the games (the relation,
  the circuit, the honest prover's cells), it makes no call of `π` and no bound charges it. In the random-oracle steps
  the two sponges over `π` are one hash oracle on a message and its suffix byte (`LeanPcs.RomCalls`,
  `LeanPcs.Sponge320`): SHAKE256's `0x1F` (leanPCS's trees and claim seeds, `h40`) and the transcripts' chain's
  `0x02` (`Spec.Chain`, `LeanPcs.chainTag`; any other input is padded with `0x06`). A chain call is never a SHAKE256
  call, whatever their lengths (`LeanPcs.pcsHashWith_chain`). No game calls Keccak-256 over `π`: it is computed at the
  fixed Keccak-f[1600] only (the circuits' digests, the membership prover's key derivation).
- **The statement's hash.** `h40(tag, x)` is SHAKE256-320 of `tag32 ‖ x` (`Spec.Frame.h40With`, one sponge call,
  leanPCS's tree hash); a statement hashes its claims' hashes and their count, one byte (`Spec.Frame.statementInput`,
  which the binding peels off first: `statementRun_inj`). Over `π`, two claim lists of one `pcs_statement` computed in
  a game of `Q` calls have probability at most `Q·2Q/2^512 + Q·Q/2^320 + 2Q²/2^508` (`PcsUse.statementCollision_le`:
  a capacity collision, `capBad_le`, or a SHAKE256-320 collision, `shakeCollision_le`): 160.0 bits as
  `−log₂ sup min(1, ε)/T`, the collisions about `T²/2^320`. Membership's frame charges it at its game's calls `g`:
  `frameTerm = g²/2^320`.
- **Bits** are the worst case over every adversary and every number of calls: `−log₂ sup_T min(1, ε)/T`, `T` the
  game's calls in all (the adversary's `Q` and the honest calls the bound charges: `Q + 2^33` for membership's
  completeness and zero knowledge, `Q + 1,281,279,282 ≈ Q + 2^30.25` for its knowledge soundness, `Q + 2^41` for π1,
  `Q + 2^42` for π2). The collisions (the transcripts' 40-byte chain states, leanPCS's digests, the frame's `h40`)
  are the quadratic terms, and cost about one bit: π1 156.98 → 155.99 bits, π2 158.36 → 157.11, membership 157.98 →
  157.32 (the linear terms alone, then all). They are the Lean's charges (`(Q + 2^41)²/2^313`, `(Q + 2^42)²/2^315`),
  which reach 1 near `2^157` calls, not a 320-bit birthday bound.
- **Extractors.** Knowledge soundness states no running time: an extractor is any function of the statement, the frame
  and the log of the setup's and the adversary's queries (their coins and calls). The theorems hold at explicit
  straight-line extractors (leanPCS's takes the one table consistent with the log, membership's and π1's decode it),
  `noncomputable` (`Classical.choice`, `Nat.find`); for membership, where most messages have witnesses, the
  statement says "knowledge" only at that instance.

**Membership v5g** (`Proofs/membership`): the statement is the message `msg = h40("membership-msg", y ‖ root)`, `x`'s
hash `xh = SHAKE256(tag32("membership-x") ‖ x)` read to 80 bytes (one Keccak-f) its leaf (the first 40 bytes,
`h40("membership-x", x)`) and `y` (the last 40), the root of a depth-32 tree of the leaf and `h40("membership-node",
left ‖ right)` (`Spec.Membership.Relation`); the circuit pins its five `K`-words (eight pins, `2^22` rows, `3,899,810`
used).

| Statement (`Security.Membership`) | Theorem | Bound | Hypotheses |
|---|---|---|---|
| the contract is the verifier; the games' verifier the deployed one, the deployed index commitment the games' honest one | `Membership.Contract.contractIsVerifier`, `modelIsDeployed` | exact: `Spec.Membership.contract` is `Spec.Evm.run` of the recorded graph `Data.graph`; the model at `Data.indexCommitment`, leanPCS's commitment with Keccak-f[1600] of the index's words (`MembershipIndexIsDeployed`) | `index` for the model (the bytecode: "Trusted") |
| knowledge soundness | `Membership.Soundness.knowledgeSoundness_holds` | `ksBound Q = chainTerm + stateTerm + frameTerm + openingsTerm + indexTerm + modelTerm`, at `g = gameCalls Q = Q + 4,719,237`: `g·chainCount/2^192` (`chainCount = badAlpha·listW + (badS + badT + badR)·listW·listT`, `t` and `r` read off the last step's rate (`2^896` rate blocks a value, `PcsUse.Rate.freshRate_le`), `listW = listT = 2` words a commitment, the sole candidate of the word under its root, leanPCS's level `0` being in the unique-decoding regime, in each of the word's two readings (below); `2^27.81`, `2^-164.19` a call), `g(6g+2)/2^320`, `g²/2^320` (the frame's `h40`, SHAKE256-320), `3·extractionBound(Q + setupCalls + 2^9 + 3(2^15−2))`, `completenessBound Q + extractionBound(Q + setupCalls + indexOpenCalls) + 24/2^192`, `4g²/2^512 + 5g²/2^508`: 157.3 bits, the four extractions' `4·2^-160` (three openings and the index) the limit | none |
| simulation-extractability, for frames whose check reads nothing a simulated proof programmed | `Membership.Se.simExtractable_holds` | `seBound k Q = ksBound (Q + k·2^33) + (Q + (k+1)·2^33)²/2^508`, `k` simulated proofs | none |
| completeness | `Membership.Completeness.completeness_holds` | `(Q+2^33)/2^165 + (Q+2^33)²/2^318 + 3·Security.LeanPcs.completenessBound(Q+2^33)`: 159.0 bits | `wiringCheck` |
| zero knowledge: one proof, a proof after calls | `Membership.Zk.Compose.zeroKnowledge_holds`, `zeroKnowledgePre_holds` | `zkBound Q = 28/2^128 + (Q+2^35)/2^166 + (Q+2^90)²/2^397`: 156.2 bits, `2^-123.2` a proof, the honest proof's own degenerate challenges (`28/2^128` a proof: a level-`0` fold coordinate of a stopped opening in `K`, `s` near `sNear`, each charged once) the limit; `zkPreBound N = zkBound N` | `wiringCheck` |
| over `π`, the message binds `(y, root)`: two different pairs of a 40-byte `y` and a root of one message `h40("membership-msg", y ‖ root)`, by runs of a game's transcript | `Membership.Tree.msgCollision_le` | `collisionBound Q = Q·2Q/2^512 + Q·Q/2^320 + 2Q²/2^508`, a capacity or SHAKE256-320 collision (`capBad_le`, `shakeCollision_le`): 160.0 bits | none |
| over `π`, the tree binds the leaf at a given position: two paths of one depth and one direction bits, of 40-byte siblings, from different 40-byte leaves to one root | `Membership.Tree.treeCollision_le` (`pathRun_inj`) | `collisionBound Q`: 160.0 bits | none |
| over `π`, the leaf binds `x`: two inputs of one leaf, `x`'s hash's first 40 bytes (a SHAKE256-320 digest) | `Membership.Tree.leafCollision_le` | `collisionBound Q`: 160.0 bits | none |
| over `π`, `y` binds `x`: two inputs of one `y`, `x`'s hash's bytes 40 to 79 (lanes 5 to 9 of the permutation's answer) | `Membership.Tree.yCollision_le` (`yBad`, `PcsUse.Rate.freshRate_le`) | `yCollisionBound Q = Q·2Q/2^512 + Q·Q·2^768/2^1088 + 2Q²/2^508`, a capacity collision or a first rate answer whose bytes 40 to 79 are an earlier one's (at most `2^768` of `2^1088` rate blocks an earlier answer): 160.0 bits | none |
| over `π`, composed: a witness's message equal to a consumer's of its 40-byte `y` and its root, that root the tree's along the witness's directions from a 40-byte leaf `L`, gives the witness the consumer's root, and its `x`'s hash the leaf `L` and the consumer's `y`; the tree and message over a permutation are the relation's at Keccak-f[1600] | `Membership.Tree.consumer_binds` (off the two events `collisionBound Q` bounds), `msgWith_keccakPerm`, `root_keccakPerm` | `collisionBound Q`: 160.0 bits | none |

- **The binding theorems over `π` (`Membership.Tree`) are not part of `EipFormal.theorems_hold`**: the relation
  evaluates `x`'s hash and `h40` at the fixed Keccak-f[1600], so going from a witness of `msg` to a consumer's
  `(y, root)` (and on to a leaf at a position) rests on SHAKE256's collision resistance at the fixed Keccak-f[1600],
  which no theorem bounds; these statements, and that each hash a game computes over `π` is such a run
  (`always_recorded_msgWith`, `always_recorded_xhWith`, `always_recorded_pathWith`), are its analogue in the model. `L` must be a real leaf: an
  empty slot's filler must not be `leafOf` of a known `x`, and a path to a filler is a preimage of it, `2^320`.

- **`2^33` in these bounds is `Security.Membership.proofCalls`**: the calls of `π`, `π⁻¹` each proof is charged (the
  setup's, the honest prover's and the frame check's together are fewer, `Completeness.honestCalls_le`).
- **Simulation-extractability is weaker than the usual notion.** The adversary wins only with a frame none of whose
  check's calls is answered from what a simulated proof programmed, and that predicate is the simulator's own field
  (`Simulator.fromProof`; zero knowledge does not constrain it). For the deployed simulator (`memFromProof`: an edge a
  simulated proof added, or a path it tainted) every frame that reuses a simulated proof's commitments, Merkle paths or
  openings, such as a simulated proof under another contract address or its `W` under another `msg`, is outside the
  statement, not excluded by it. No freshness of the statement is asked.
- **Zero knowledge is statistical in the model, for uniform coins** (`uniformDraw`); the deployed prover draws them
  from ChaCha12 ("Trusted").

**leanVM by recursion, Slow-Prover/Low-Gas and Fast-Prover/High-Gas** (`Proofs/pi1`, `Proofs/pi2`,
`Proofs/recursion`; each statement for both folds: Slow-Prover/Low-Gas is D8t's `.values`, Fast-Prover/High-Gas S32's
`.block`):

| Statement | Theorem | Bound | Hypotheses |
|---|---|---|---|
| π1-rec4's knowledge soundness (`Security.Pi1`), at the two shapes (128 and 8 signatures), for programs in scope (`Deployment.Valid`), on 32-byte public inputs | `Pi1.Sound.knowledgeSoundness_holds` | `ksBound Q = (Q+2^41)/2^163 + (Q+2^41)/2^157 + (Q+2^41)²/2^313`: 155.99 bits (its rounds `2^-163` a call, each commitment read as two words: the sole candidate of the word under its root, in each of the word's two readings (below); the extraction of its claims `2^-157`) | none (the deployed program in scope: `pi1Setups`, below) |
| π1-rec4 accepted by its recorded graph, as π2's circuit runs it, same scope | `Recursion.Recorded.recordedKnowledgeSoundness` | `ksBound Q + hazardBound Q`, `hazardBound Q = (Q+2^41)/2^174 + (Q+2^41)²/2^313`: 155.64 bits | none |
| π1-rec4's completeness, every program, for a valid execution that fits the shape on a 32-byte input | `Pi1.Complete.completeness` | `(Q+2^34)/2^160 + (Q+2^34)²/2^316 + 3·Security.LeanPcs.completenessBound(Q+2^33)`: 157.8 bits | none |
| the recursion's knowledge soundness, as an explicit reduction (`Security.Recursion`), every program | `Recursion.knowledgeSoundness_of_checks` with `Pi2.Sound.checks_of` | `pi2Bound fold Q = (Q + 2^42)(pi2RoundError fold + 3/2^160) + (Q + 2^42)²/2^315`: 157.11 bits in both folds (its rounds `(2^29 + 2^15)/2^192` a call, `W` and `Q` each read as two words: the sole candidate of the word under its root, in each of the word's two readings; leanPCS's extraction of π2's own three openings, the frame's last three, and the setups' honest commitments inside its linear term); **plus two terms no theorem bounds**: π1 broken by its recorded graph with Keccak-f[1600] as its Fiat–Shamir, and an `h40` collision at Keccak-f[1600] | `witnessCheck`, `WitnessUniform` (they give `setupCheck` at every π1 setup commitment, `Pi2.Complete.setupCheck_all`) |
| the recursion's completeness, every program | `Recursion.Complete.completeness fold` (one proof, both folds) | `(Q+2^35)/2^160 + (Q+2^35)²/2^317 + ownClaims·Security.LeanPcs.completenessBound(Q+2^35)` (158.25 bits), **plus a term no theorem bounds**: π1's honest run at Keccak-f[1600] failing (`pi1Fails`) | `witnessCheck`, `WitnessUniform` |
| π2's contracts are its verifiers, at the reference (128 signatures) | `Pi2.Contract.pi2ContractIsVerifier` | exact: `Spec.Pi2.contract fold` is `Spec.Evm.run` of the recorded graph | `Pi2Deployed` |
| the games' π2 verifier is the deployed one, at the reference, and π2's deployed setup commitment the games' honest one at π1's (`Pi2ModelIsDeployed`) | `Pi2.Contract.pi2ModelIsDeployed`, `EipFormal.instanceAt_reference` | exact, at `setupReference` (π1's) and the fold's reference setup (π2's), the latter leanPCS's commitment with Keccak-f[1600] of `σ` of the circuit compiled at the former | `graph`, `instances`, `pi2Setups` |
| π1's deployed setup commitments are the games' honest ones of a program in scope (`Pi1SetupsAreDeployed`) | evaluated, not proved: the hypothesis restated (`RecursionTheorems.pi1Setups`) | exact: one program, `Deployment.Valid` at both shapes, whose setup words leanPCS commits with Keccak-f[1600] to `setupReference` and `setupBench8` | `pi1Setups` |

- **π1's scope.** `Deployment.Valid`: the program has `2^logBytecode` instructions (`logSize` the shape's) and its last
  instruction is not a `JUMP` (`SentinelSafe`): the verifier does not check it, and for a program ending in a `JUMP`
  its constraints accept runs that are not executions. leanVM's compiler pads the last slot with a `SET`; for the
  deployed program the evaluated `pi1Setups` checks it (`pi1-setup-check`, on the program of leanVM's trace, the one
  whose setup words commit to `setupReference` and `setupBench8`). Completeness is for every program, for choices in
  scope (`KvHolds`, `Fits`: the tables' heights exactly the shape's, a 32-byte input); no Lean term exhibits such a
  choice at either shape (the Rust's traces do).
- **The recursion's knowledge soundness is a reduction, not a bound.** `KnowledgeSoundnessReduction` bounds a break by
  `pi2Bound` (proved) plus the probabilities that two adversaries built explicitly from the given one (with π2's
  extractor) break π1-rec4 accepted by its recorded graph with Keccak-f[1600] as its Fiat–Shamir, and output an `h40`
  collision at Keccak-f[1600] (a SHAKE256-320 collision). Both are at a fixed function: no theorem bounds them (the
  second's analogue over `π` is `PcsUse.statementCollision_le`'s, about `T²/2^320`). The random-permutation analogue
  of the first is `recordedKnowledgeSoundness` (`ksBound + hazardBound`, 155.64 bits), but using it is not a theorem.
  It holds for programs in π1's scope, such as the deployed one (`pi1Setups`), while the reduction holds for every
  program (for a program ending in a `JUMP` the π1 term may be close to 1). Its adversary gets π1's setup commitment
  only, while `pi1Adversary` gets both setups and the setups' calls (π2's commitment would have to be recomputed, at
  its calls' cost). And the step from the random permutation to Keccak-f[1600] is the Fiat–Shamir heuristic. With
  these, the recursion is at about 155.4 bits in the Lean's terms (`pi2Bound` and `ksBound + hazardBound` summed), the
  extraction of the openings (`3 · 2^-160` for π2's, `2^-157` for π1's claims and setup) and the collisions the limit.
- **One codeword a commitment.** leanPCS's opening analyses its level `0` in the unique-decoding regime, so a word has
  at most one candidate and a commitment is its root alone. The Fiat–Shamir chains of π1 and π2 (`Pi1.Sound.Chain`)
  and membership's, on one generic chain (`PcsUse.WordChain`), charge each round over the words its commitments can be
  read as at the round's query: the sole candidate of the word under the root. **The word's two readings**: the word a
  root commits to is read from the calls the log has answered (each leaf an accepted opening's, the zero row where there
  is none) and from no call (the zero word), `LeanPcs.wordUnder`; each reading has at most one candidate, so a
  commitment counts as at most two words (`survOf`). The extracted words are that candidate (`mem_survOf`) when the
  words under known roots never change (`PcsUse.stableBad`) and no root is named before its tree (`rootBad`).
- **The recursion's completeness** leaves `Pr[pi1Fails]` free: π1's honest run at Keccak-f[1600] failing, which also
  counts π1's prover making no proof (π1's own `Completeness` bounds that in the random-permutation model only).
- **Shapes.** The statements in the model hold at both shapes (128 and 8 signatures); the links to the deployment
  (`pi2Contracts`, `pi2Model`, `RecursionHypotheses.graph`, `.instances`, `.pi2Setups`) are at the reference (128
  signatures) only (`pi1Setups` is at both): the 8-signature contracts, whose gas and code size AGENTS.md gives, are
  outside the theorem (the runners check the 8-signature graph, instances and setups). The 400-signature shape is
  outside `formal/`.

**leanPCS** (`Proofs/leanpcs`): `LeanPcs.theorems_hold : Security.LeanPcsTheorems` (extraction, completeness, and
completeness and zero knowledge in its own masked layout, `docs/leanpcs/zk_for_free.tex`), with no hypothesis:
extraction 159.0 bits (`extractionBound Q = (Q+2^15)/2^160 + (Q+2^15)²/2^319`), completeness 188.0, zero knowledge
189.0. A commitment is a root alone: the opening's level 0 is analysed in the unique-decoding regime (`udThr`, a list
of one codeword, `n_0` exceptional fold challenges by ArkLib's `ProximityGap.lineExactAgreementBound_unique`;
`LeanPcs.Protocol.Whir.Params.Unique`, its certificate `(κ, R, 0, 0)` in `Params/Table.lean`), so the extractor
returns the unique candidate of the word under the root (`LeanPcs.extractAt`).

## Hypotheses

**Evaluated checks.** Facts about the deployed data that the kernel could check in principle but that take too long
or too much memory there; each is a `Bool` (or an equation) computed by a compiled executable of `Proofs/all/Test/`
(`lake build Test`, then `lake exe NAME` from `Proofs/all`); their times and memory are under "Results".

| Hypothesis (field of `EipFormal.MembershipHypotheses`, `RecursionHypotheses`) | What it says | Evaluated by | Result |
|---|---|---|---|
| `wiring`: `Membership.Completeness.wiringCheck = true` | the `b` correction's denominator `Index.bDenominator` is not the zero polynomial | `lake exe eip-check-wiring` (it evaluates `wiringCheck`'s body, `check_eq : check deployedIndex.bDenominator = wiringCheck` by `rfl`; `wiringCheck` alone in `Membership.Completeness.Wiring`) | true (`d0, d1, d2 ≠ 0`) |
| `index`: `Security.Contracts.MembershipIndexIsDeployed` | the deployed index commitment `Data.indexCommitment` is leanPCS's commitment with Keccak-f[1600] of the index's words (`keccakCommitment indexShape indexWords`), as the game's setup commits them | `lake exe membership-data-check` (`membershipIndexCheck ()`, which is it decided: `membershipIndexCheck_iff`) | holds (with the circuit's checks) |
| `pi1Setups`: `Security.Contracts.Pi1SetupsAreDeployed`, `∃ program, Pi1SetupsHold program` | one program in scope at both shapes (`Security.Pi1.Deployment.Valid`: `2^18` instructions, the last not a `JUMP`) whose setup words leanPCS commits with Keccak-f[1600] to `setupReference` and `setupBench8` | `lake exe pi1-setup-check TRACE`: `decide (Pi1SetupsHold program)` at the program of leanVM's trace (`bytecode.bin`, the same at 8 and 128 signatures), its witness | holds: `2^18` instructions, the last a `SET`, both commitments agree (on the traces at 8 and at 128 signatures alike) |
| `pi2Setups`: `Security.Contracts.Pi2SetupHolds (reference fold)` | π2's deployed setup commitment is leanPCS's commitment with Keccak-f[1600] of its circuit's setup words (`σ`) | `lake exe pi2-setup-check` (`decide` of it, and at 8 signatures) | holds, both folds at 128 and 8 signatures |
| `graph`: `Spec.Pi1.record reference setupReference = Spec.Pi1.Data.graph` | π1's verifier recorded in Lean is the Rust's recording, node for node, at 128 signatures | `lake exe pi1-differential` (its last check) | equal, and at 8 signatures (`graph8`, not a field), with every other check of the runner |
| `instances`: `Spec.Recursion.instanceAgrees (reference fold) … = true` | the deployed π2 instances at 128 signatures are the compiler's, with π1's contract IVs | `lake exe pi2-circuit-diff deployed` | true, both folds, and at 8 signatures (not a field) |
| `contracts`: `Pi2.Contract.Pi2Deployed` | π2's verifier views (`VerifierSpec.of`) and seeds are the written-out ones the contracts' proofs replay | `lake exe pi2-contract-check` | true, both folds |
| `witness`: `Pi2.Complete.witnessCheck d s = true` at the deployed π1 setup commitments | soundness's `Pi2.Sound.setupCheck` (the compiled circuit computes π1's recorded graph, `acceptsCheck`; its layout's checks, `layoutCheck`; the block fold's view block-diagonal) and the witness plan's checks (`planCheck`: the honest witness satisfies the circuit) | `lake exe pi2-witness-check` (it evaluates `witnessCheck`'s parts, `witnessParts`, whose conjunction it is by `witnessCheck_eq_parts`; with `--skip-sound`, labels or `--points` it says `partial` and exits `2` when all it ran holds) | true at the four deployments |

**Named assumption.** It is about π1's setup commitment, which the model draws at random but the deployment fixes:

* `WitnessUniform fold` (`Pi2.Complete`): `witnessCheck` takes, at every π1 setup commitment `s`, its value at the
  deployed one. `s` ranges over every `Spec.LeanPcs.Commitment` (a root), degenerate roots included. The compiled
  circuit does depend on `s`: the setup claim's root (and π1's contract IV) enter it as constants, which the compiler
  lays out as fresh zeros and packed words, so its rows and `σ` move with their bits; only the Boolean is assumed not
  to. It is not proved. Besides the deployed `s` (the `witness` check), `pi2-witness-check --points` evaluates it at six
  other commitments a deployment (`otherSetups`: an all-zero root, a root of one bit, an all-ones root, the other
  shape's deployed commitment, two pseudo-random ones): true at all 24. The S32 plan's value count moves with `s`
  (6,326,735 to 6,327,052 at 128 signatures, 6,326,877 at the deployed one), D8t's does not. With the `witness` check it
  gives `witnessCheck`, so soundness's `setupCheck`, at every setup commitment (`Pi2.Complete.witnessCheck_all`,
  `setupCheck_all`). Why it is not proved: the check runs π2's compiler, its layout and the witness plan on π1's graph
  with the commitment's bits as constants; invariance needs a proof about the whole compiler, and charging the
  commitments where it fails instead needs the soundness and completeness proofs (which take the check at every
  commitment) restated per outcome.

**Trusted.** What the statements rest on beyond `Hypotheses`:
- Keccak-f[1600] modelled as a random permutation (every bound above is in that model); for the recursion's two
  unbounded terms, π1's Fiat–Shamir and `h40`'s (SHAKE256-320's) collision resistance at the fixed Keccak-f[1600]
  (above); for membership, from a witness of `msg` to a consumer's `(y, root)`, `h40`'s (SHAKE256-320's) collision
  resistance at the fixed Keccak-f[1600], which no theorem bounds (`Membership.Tree` its analogue over `π`).
- The deployed setup constants (membership's index, π1's two, π2's) are evaluated hypotheses (`index`, `pi1Setups`,
  `pi2Setups`) stated in the theorem (`MembershipModelIsDeployed`, `RecursionTheorems.pi1Setups`,
  `Pi2ModelIsDeployed`); π2's at 8 signatures are evaluated by `pi2-setup-check` but in no theorem. `pi1Setups` is an
  existential whose witness, the deployed program, comes from leanVM's trace (no Lean term holds its `2^18`
  instructions); that it is the program leanVM deploys rests on the commitment's binding (Keccak-f[1600]'s collision
  resistance).
- The deployed bytecode computes its recorded graph (`evm-graph-diff`, on the honest proof and mutated inputs; not
  proved).
- For membership's zero knowledge, the prover's coins uniform: the deployed prover draws them from ChaCha12 keyed by
  a Keccak-256 KDF, so its zero knowledge is computational.
- The Lean kernel and, for the evaluated checks, Lean's compiler; `Spec` as the deployed Rust, which the differential
  runners check on vectors (below).

## Layout

Definitions transcribed from the Rust in `Spec/`, games and end statements in `Security/`, proofs in `Proofs/`, one Lake
package each, dependencies one way (Spec ← Security ← Proofs).

**Provenance.** leanVM's specification (the modules `Spec.Field`, `Spec.Keccak`, `Spec.LeanIsa`, `Spec.Verifier.*`,
`Spec.Prover.*` and `Spec.Schemes.LeanPcsVerifier`, in the namespaces `LeanVM.*` and `LeanPcs`) is not copied: the
package `Spec/` requires leanVM's package `spec` by git at `179bd99f` (`formal/Spec` of
<https://github.com/leanEthereum/leanVM>). The package `Proofs/leanpcs` requires leanVM's package `lean-vm`
(`formal/Proofs/lean_vm`) at the same commit. It brings leanVM's `security` (the random-permutation model,
`Security.Probability`), its `fast` (library `Fast`, namespace `LeanVM.Fast`, the proved fast forms of Keccak and `K`'s
product and the copier the runners use, `Fast.Copy`) and its `common` (the random permutation, the sponges and the
fields' laws, namespaces `Common`, `LeanVM.Parameters`, `HashSig`). The package `Security/` requires leanVM's `security`
at the same commit. leanPCS's Lean (`Spec/LeanPcs/`, `Security/{Model,LeanPcs}.lean`, the proofs `Proofs/leanpcs`) is
derived from leanVM `3f48028f` (<https://github.com/leanEthereum/leanVM>, `formal/`; Copyright (c) 2026 leanEthereum,
MIT OR Apache-2.0, [`LICENSE-MIT`](LICENSE-MIT), [`LICENSE-APACHE`](LICENSE-APACHE)), cut to what this repository's
theorems and runners use; it is this repository's code, maintained here. The construction it proves is explained in
[`docs/leanpcs/zk_for_free.tex`](../docs/leanpcs/zk_for_free.tex).

| Directory | Lake package | Library | Contents |
|---|---|---|---|
| `Spec/` | `leanpcs-spec` | `Spec` | computable definitions, Lean core, `Std` and leanVM's `spec` only (the fields `K`, `E` in `LeanVM.Parameters`, Keccak, the ISA, leanVM's verifier and prover, leanPCS's verifier in `LeanPcs`, at the rate `1/2`): leanPCS's prover and its zero knowledge layouts (`Spec.LeanPcs`), `Spec.Bytes`, `Spec.Frame.*` (`h40`, `pcsStatement`, the proof frame), `Spec.Chacha`, `Spec.Evm.*` (recorded graphs, `run`), `Spec.Membership.*`, `Spec.KeccakVm.*`, `Spec.Pi1.*`, `Spec.Pi2.*`, `Spec.Recursion`, `Spec.Plain.*`, `Spec.Mldsa.*` |
| `Security/` | `leanpcs-security` | `Security` | the additions to leanVM's random-permutation model (`Security.Model`), leanPCS's statements (`Security.LeanPcs`), and `Security.{Frame,Membership,Pi1,Recursion,Contracts,EipTheorems}`; the ML-DSA-87 benchmark's (`Security.Plain`, `Security.Mldsa`, `Security.MldsaIndex`) |
| `Proofs/leanpcs` | `leanpcs` | `LeanPcs` | leanPCS's proofs and `LeanPcs.theorems_hold`: upstream's verifier read with the folds it returns (`LeanPcs.Verifier`), extraction (`LeanPcs.Sound`), completeness (`LeanPcs.Complete`), zero knowledge (`LeanPcs.Zk`: the chain in any masked layout and environment, `LeanPcs.Zk.Masked`, at leanPCS's own layout), on WHIR's (`LeanPcs.Protocol.Whir`, over leanVM's `LeanVM.Protocol.Whir`), the SHAKE256-320 sponge (`LeanPcs.Sponge320`), the fields' facts (`LeanPcs.Field`, …), the honest prover's (`LeanPcs.WhirProver`, on `Spec.Prover`); the axiom audit (`LeanPcs.AxiomAudit`) |
| `Proofs/base` | `eip-base` | `Base` | generic lemmas (`Base.Facts`), the Rust primitives' field and the kernel's product (`Base.Field.*`), the Cantor and novel bases and the additive transform (`Base.Ntt`), Keccak-f[1600] bit by bit (`Base.Keccak.*`), the contracts' graphs run node by node (`Base.Evm.*`), tables, the heap's tree |
| `Proofs/pcs` | `eip-pcs` | `PcsUse` | leanPCS as the protocols use it: extraction, several openings, the frame, the transcripts' Fiat–Shamir chain (`PcsUse.TranscriptChain`, `Spec.Chain`; costs, counts and births, `PcsUse.Chain`), the words under a commitment along a chain (`PcsUse.WordChain`), honest runs and staged games (`PcsUse.Honest`), membership's masked layouts' requirements (`PcsUse.Zk.Layouts`) |
| `Proofs/keccak_vm` | `eip-keccak-vm` | `KeccakVmProofs` | the Keccak VM's arithmetization |
| `Proofs/membership` | `eip-membership` | `Membership` | membership v5g |
| `Proofs/pi1` | `eip-pi1` | `Pi1` | π1-rec4, and π1 by its recorded graph |
| `Proofs/pi2` | `eip-pi2` | `Pi2` | π2v13, both folds |
| `Proofs/recursion` | `eip-recursion` | `Recursion` | the recursion's end theorems |
| `Proofs/plain` | `eip-plain` | `Plain` | v5p's knowledge soundness, any circuit (the ML-DSA-87 benchmark's) |
| `Proofs/mldsa` | `eip-mldsa` | `Mldsa` | ML-DSA-87 verification as a v5p circuit |
| `Proofs/all` | `eip-formal` | `EipFormal`, `Test` | the build root: every package, `EipFormal.theorems_hold`; the runners |

Proof packages depend as `lean-vm ← leanpcs ← base ← pcs ← membership` and
`base ← pcs, keccak_vm ← pi1 ← pi2 ← recursion` (the ML-DSA-87 benchmark: `membership ← plain ← mldsa`).
Every package has `warningAsError = true` and `autoImplicit = false`, and the module style `module`, `public import`,
`@[expose] public section`. Every git dependency is pinned at one revision (Lean and Mathlib `v4.36.0`, CompPoly
`afb9b136`, ArkLib `608f550b`, VCVio `de1c84d6`, PolyFun `7f64d8b2`, Clean `b41c196b`) and cloned once into
`formal/.packages`. No `sorry`, no `native_decide`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`: each
proof package's library has a second root, `<Package>/Axioms.lean`, which checks every declaration of the package
(`#audit_axioms`), so the build below runs the audits. leanVM's `spec`, `security` and `lean-vm` are pinned at
`179bd99f` in `Spec/lakefile.toml`, `Security/lakefile.toml` and `Proofs/leanpcs/lakefile.toml`. Keep the three pins
equal.

## Build

On a Linux machine with 64 GB of RAM for 32 threads (the build holds at most about 30 GB at once, its largest module,
`Pi2.Contract.S32`, 10 GB; with less memory, use fewer threads). Copying the repository there, leave out `.lake` and
`.packages`.

```sh
cd formal/Proofs/all
lake update && lake exe cache get          # once: clones every dependency into formal/.packages, Mathlib's cache
export LEAN_NUM_THREADS=32
systemd-run --scope -p MemoryMax=56G lake build \
  Spec Security Fast LeanPcs Base PcsUse KeccakVmProofs KeccakVmProofsTest Membership Pi1 Pi2 Recursion EipFormal \
  Plain Mldsa Test
```

From a tree with only `formal/.packages` (Mathlib from its cache) and an empty Lake cache, the list above without `Plain
Mldsa` is 12,298 jobs (12,472 with them, 12,704 with every executable of `Test/` besides), about 3 min (187 s for all
12,704) on 32 threads of an AMD EPYC 9355P (its critical path, through `Pi1.Ids` and `Pi1.Complete`, about 160 s). A
module is rebuilt when the public part of one it imports changes: an edit to a comment rebuilds its module alone; a
new statement in a low module (`Base.Facts`) rebuilds the 649 modules above it, about 2 min (110 s). Build from
`Proofs/all` only: Lake reads `packagesDir` of the root package alone.

**What CI runs.** `./check-all.sh` (from `formal/`) runs what `.github/workflows/lean.yml` runs on every pull request
and push to main: `statement` (`tools/lint.sh`, then `Spec` and `Security` each built alone), `proofs` (the list
above, from `Proofs/all`) and `vectors` (the Rust's vectors written by cargo, then the runners of "Differential
runners" that need no trace); `./check-all.sh statement proofs vectors` is all three.

**Working from a prepared tree.** A tree where the commands above ran once serves as a seed for others on the same
machine: copy its `formal/.packages` by hard links (`cp -al`), and its packages' `.lake/build` directories
(`Spec/.lake`, `Security/.lake`, `Proofs/*/.lake`) by a real copy (`cp -a`, not `-l`: Lake rewrites
files in place); then bring the sources in by `rsync` (leaving out `.lake` and `.packages`) and build. Never
`lake update` or `lake clean` in a tree whose `.packages` is linked.

## Maintaining the proofs

**One package, one module, one file.** From `Proofs/all`: `lake build Membership` builds one package and what it
imports (any of `LeanPcs`, `Base`, `PcsUse`, `KeccakVmProofs`, `Membership`, `Pi1`, `Pi2`, `Recursion`, `EipFormal`,
`Plain`, `Mldsa`),
`lake build Membership.Claims.Tau` one module; `lake env lean ../membership/Membership/Claims/Tau.lean` elaborates one
file against its built imports, and takes options (`-DwarningAsError=false`).

**After a Lean or Mathlib bump.** The pins move together: `lean-toolchain` and every `lakefile.toml`'s revisions. Build
package by package in dependency order (`Spec`, `Security`, `Fast`, `LeanPcs`, then `Base`, `PcsUse`, `KeccakVmProofs`,
`Membership`, `Pi1`, `Pi2`, `Recursion`, `Plain`, `Mldsa`, `EipFormal`, `Test`) and repair the first failing package
before the next: a failure downstream of a broken module says nothing. Within a package repair first the failing modules
none of whose imports fail. The common breakages are local by construction:
- a renamed or deprecated lemma: warnings are errors, and the deprecation names the replacement;
- a `simp only [...]` whose list lost a lemma (renamed, or its form changed): the error shows the goal left;
- a kernel evaluation (`decide +kernel` on deployed data) or a `rfl` that a changed library definition slows or breaks:
  these sit in their own theorems, next to the data they check;
- an axiom acquired: the package's audit (`<Package>/Axioms.lean`) fails, naming each declaration and its axioms
  beyond the three; the end theorems' axioms, pinned in the same files, show whether it reaches them.

**Conventions**, so that a change breaks one place, visibly:
- `simp` without `only` only where it closes the goal; elsewhere `simp only [...]` (`simp?` gives the list) or
  `suffices` with the simplified goal: Mathlib's flexible linter, on in every proof package of this repository, rejects
  the others.
- No `maxHeartbeats` override (`tools/lint.sh` rejects one that `tools/lint-allow.txt` does not list, and it lists
  none): a slow proof is split into lemmas, or a large definition is kept from unfolding (`attribute [local
  irreducible]`, an equation lemma), so that elaboration never unfolds it; `set_option diagnostics true` names what it
  unfolds.
- An option is set only where the build needs it, scoped by `in` to the declaration that needs it, with a `--` comment
  saying why: `exponentiation.threshold` where a bound's constants are powers of two past `2^256`, a linter where a
  loop of tactics runs alternatives that change nothing on some goals. `maxRecDepth` (seven declarations) and
  `import all` (core's `String` internals, for the kernel to evaluate column names) only where `tools/lint-allow.txt`
  lists them, with why; options for the whole file only for the two linters below.
- Every theorem other modules use has a docstring saying what it states; every module starts with a header
  (`/-! # … -/`) saying what it proves and where its pieces are.
- One axiom audit a package: `<Package>/Axioms.lean` imports every module of the package, runs `#audit_axioms <Package>`
  (`LeanPcs.AxiomAudit`: each declaration of the package's modules depends on `propext`, `Classical.choice` and
  `Quot.sound` alone, read from the axioms Lean records for it, no proof walked) and pins, by `#guard_msgs in #print
  axioms`, the axioms of the end theorems "What is proved" lists. `EipFormal.Axioms` audits `EipFormal`, `Spec`,
  `Security` and `Fast`. No other `#print axioms`, except the runners' (`Test/Fast/`).
- One home for each fact: a computation the kernel checks once (`Membership.Claims.Tau`, `Pi1.Ids.Functionals.Data`) is
  imported, not checked again. A lemma is stated once, in the lowest module its users import (a generic one in
  `Base.Facts`, one on the fields `K` and `E` in `LeanPcs.Field`, or in `LeanVM.Parameters.K` and `LeanVM.Parameters.E`
  for dot notation), not copied.
- Spec's definitions are read through lemmas stated once, not unfolded at each use: for π1, `Pi1.Api.Columns` (the
  stacks' column lists, entry by entry), `Pi1.Api.Constants` (the protocol's constants by value; `pi1_omega` is `omega`
  with them replaced) and `Pi1.Basic` (a valid shape, what the shape's numbers depend on, a stack's blocks, the
  channel's reads). A proof that needs a new fact of a Spec definition adds it there.
- Kernel evaluations stay cheap: arithmetic in `K` goes through `Base.KernelMul.mulNat` (`Base.Field.KernelMul`: the
  computation written over a product taken as an argument, equal to the statement's at `(· * ·)`; `Pi1.Ids.cf_eq_of`);
  the rewriting of deployed data before `decide +kernel` goes through a lemma stated for any argument
  (`Pi1.Ids.degTotal_le_of`), since the kernel re-evaluates closed terms it compares; a list read many times is read
  through a tree (`Base.Evm.checkNodesAt`).
- The linters stay on: `linter.unusedSimpArgs` and `linter.concreteInstances` everywhere; `linter.unusedSectionVars`
  off only in the files where `omit … in` would be needed more than three times (`set_option` at the top of the file,
  after a comment naming the unused variables). A masked layout (`LeanPcs.Zk.Masked.ZkLayout`) is a structure passed
  as an argument (`L`, implicit where the other arguments determine it), its facts classes on it
  (`[ZkLayoutFacts L]`), each declaration taking those it uses.
- No module imports all of Mathlib, only what it uses: each process of the build then loads about 1 s and 2.6 GB of
  imports, not 2 s and 4.2 GB.
- A module imports the modules it reads, not a package's root (`Base`, `PcsUse`, `KeccakVmProofs`, `Pi1`, `Pi2`: only
  `EipFormal` and the other roots import them) nor, on the long paths, a directory's (`Pi2.Sound`, …): a root waits for
  all it gathers, and the build's critical path with it. `lake shake --explain MODULE` (from `Proofs/all`) lists what
  each module of MODULE's package reads.
- `tools/lint.sh` checks the sources (no build): no `sorry`, `admit`, `native_decide`, `axiom` or leftover of
  interactive work (`exact?`, `simp?`, `#exit`, …); no `maxHeartbeats` or `maxRecDepth` override, option for the whole
  file, `import all` or line over 120 columns that `tools/lint-allow.txt` does not list (long lines: generated data
  only, and the files not wrapped yet); a reason beside every `set_option`; no `#print axioms` outside the audits; and
  each proof package's audit present, a root of its library, importing every module of the package; and one `rev` of
  leanVM in `Cargo.toml` and the lakefiles.

## Differential runners

`Proofs/all/Test/` holds the runners that check `Spec` against the Rust and the evaluated checks of "Hypotheses" (the
`Test` library; `lake build Test` and the executables by name, then `lake exe NAME` from `Proofs/all`). Each run's
result is below the table.

| Runner | Checks | Vectors |
|---|---|---|
| `lake exe eip-vectors` | `Spec.Frame` (`h40`, `pcsStatement`, `wellFormed`, `proofStart`, `statement`, `piopInput`, `blockProves`), leanPCS's SHAKE256-320, the elements' bytes, `Spec.Evm`'s word of an element, `FIELD_MUL` and Frobenius on it, `Spec.Chacha`'s words and KDF | checked in: `Test/EipVectors/Data.lean` (`crates/pcs_claim/tests/lean_eip_vectors.rs`, the EIP draft's test cases and more), `Test/Chacha/Data.lean` (`crates/membership/quotient/tests/lean_chacha_vectors.rs`); their `*_lean_is_current` tests fail when stale, `LEAN_WRITE=1` rewrites them |
| `lake exe evm-graph-diff FILE` | `Spec.Evm.run` of a deployed contract's graph = its bytecode's return on revm, on the honest proof, flipped bytes, random transcripts, the entry's failures | written on demand (`LEAN_EVM_GRAPH=FILE`): membership's (`crates/membership/evm/src/lean_evm.rs`, `cargo test --release -p evm -- --ignored write_lean_evm_graph`), π2's (`crates/leanvm/rec/tests/lean_evm_graph.rs`, `PI2_ROWS=32` for S32) |
| `lake exe membership-differential VECTORS [--prover] [--index] [--evm FILE]` | `Spec.Membership`: the reduction (`verify`) on random and honest streams, the PIOP contract's function (`verifyFrameAt`) on frames with broken headers, keys and lengths, whole proofs through leanPCS's verifier (honest and tampered), the index commitments and `peel` of the vectors' small circuits (`--index`: the deployed one's), ChaCha12's words, the honest prover's KDF key; `--prover`: its whole proof, transcript and three openings byte for byte (with `--full` vectors, the deployed circuit's too, its statement the witness's); `--evm FILE`: `verifyFrame` and `contract` (`Evm.run` of `Data.graph`) = the bytecode's return | written on demand: `cargo run --release -p quotient --example v5z_statement_vectors -- VECTORS [--index] [--full]`; `FILE` as for `evm-graph-diff` |
| `lake exe membership-data-check` | the deployed circuit (`membership 22`) built in Lean: its rows used, its padded wiring's digest, the pole condition (`peel`), its index commitment by leanPCS's Lean prover = `Spec/Membership/Data/{Circuit,Index}.lean` (`membershipIndexCheck ()`: `Security.Contracts.MembershipIndexIsDeployed` decided, the hypothesis `index`) | checked in, generated by `crates/membership/quotient/tests/lean_data.rs` (also `Data/Layout.lean`, the pruned layouts' lanes, checked by `decide`) and `crates/membership/evm/src/lean5.rs` (`Data/Graph.lean`, the contract's graph); `membership_lean_data_is_current` and `graph_lean_is_current` fail when stale |
| `lake exe pi1-differential VECTORS TABLES BLOCK` | `Spec.Pi1`: π1-rec4's verifier (`reduce`) on random, accepting, mutated and the committed real proofs (contract IV, errors, every challenge, the values required zero, verdict, claims; the real proofs' leanPCS claims byte for byte), `record`'s graph run on each vector = `verify`, the Keccak-f block's terminals, the Keccak VM's tables, `record` at the reference and benchmark shapes = `Data/Graph.lean`, `Data/Graph8.lean` node for node | written on demand: `KECCAK_VECTORS_OUT=VECTORS cargo test --release -p leanvm_univariate --test lean_keccak_vectors -- --ignored`; `TABLES`, `BLOCK`: the output of `cargo test --release -p leanvm_statement --test lean_keccak_tables` and `--test lean_keccak_block` (`-- --nocapture`); the graphs checked in (`crates/leanvm/rec/tests/lean_graph_keccak.rs`, `keccak_graph_lean_is_current`) |
| `lake exe pi1-prover-diff DUMP [trace\|flock\|c2\|batch\|full …]` | `Spec.Pi1.proveWith`, π1-rec4's honest prover, against the Rust's on a real trace, byte for byte: the program decoded from the stacked bytecode, the placed tables and final counts, `q_flock`, `C1`'s and the setup's words and commitments (`trace`); Flock's messages, point and slices (`flock`); the heap, `C2`'s words and commitment, the values at `t` (`c2`); the combined claims, the batching sumcheck and the three openings (`batch`); `full`: the whole proof (stream, claims, openings) from the witness (at 8 signatures: 8,672 bytes) | written on demand: `LEANVM_TRACE=<trace> LEAN_PI1_OUT=DUMP cargo test --release -p leanvm_univariate --test lean_pi1_prover -- --ignored` (it checks its own proof is `prove`'s; at 8 signatures the stream is `keccak8_rec4.txt`'s) |
| `lake exe pi2-differential Test/Pi2Vectors/*.txt` | `Spec.Pi2`: on π2's real proofs (both folds, 8 and 128 signatures, and a claim encoded by the contract) the circuit's digest, the IV, the encoded claims, the statement `verifyFrame` returns, the deployed contract's graph (`contract`) returning it too, and no statement on a cut or flipped transcript | checked in (`crates/leanvm/rec/tests/lean_statement_keccak.rs`, which also writes `Spec/Pi2/Data/*`: `pi2_data_lean_is_current`, `pi2_vectors_lean_is_current`; and `lean_evm_graph.rs`, `pi2_graph_lean_is_current`, the contracts' graphs) |
| `lake exe pi2-circuit-diff graph G C… \| sponge C… \| pad P \| deployed` | `Spec.Pi2.Compile`: the compiler's circuit of π1's recording `G` at each width = the Rust's, line for line (regions, blocks, ports, calls, `σ`'s hash, the digest); D8t's and S32's sponges; `pad_counts`; `deployed`: `Spec.Recursion.deploymentsAgree`, the circuit `Spec.Pi2.compile` makes of `Spec.Pi1.Data.graph` (and `graph8`) = the generated instances' (`Spec.Pi2.Data`), with their encoded claims, and π1's contract IVs = `Spec.Pi1.contractIv` | written on demand: `LEAN_CIRCUIT_OUT=DIR cargo test --release -p leanvm_rec --test lean_circuit_keccak -- --ignored` (and `--test lean_d8_circuit -- --ignored`, `--test lean_pad_counts`) |
| `lake exe pi2-prover-diff [--open] FILE…` | `Spec.Pi2.proveWitnessWith`, `streamWith` and the witness plan, π2's honest prover, against the Rust's byte for byte: on the example vectors (the compiler's example circuit at `2^10` and `2^11` positions: the layout, the setup's root, the IV, the stream, the claims and openings); on a real proof (`keccak8_rec4`, D8t or S32): the plan's circuit, the witness and `W`'s words against the Rust's fingerprints, the public reads, then `Q`'s words against its fingerprint and the stream, or with `--open` the stream and the openings | checked in: `Test/Pi2ProverVectors/` (`crates/leanvm/rec/tests/lean_pi2_prover.rs`: `lean_pi2_prover_vectors`, `lean_pi2_prover_real`) |
| `lake exe pi2-setup-check` | π2's setup commitments computed in Lean (`Spec.Pi2.setupWords`, leanPCS's prover) = the deployed ones (`decide` of `Security.Contracts.Pi2SetupHolds`, the hypothesis `pi2Setups` at 128 signatures) | none |
| `lake exe mldsa-soundness-check`, `mldsa-circuit-check`, `mldsa-wire-check`, `mldsa-fips204-diff`, `plain-differential VECTORS` | ML-DSA-87 and v5p: "ML-DSA-87 and v5p" below | checked in, generated by `crates/mldsa/circuit/tests/{lean_circuit_dump,lean_fips204_vectors}.rs` (`mldsa_circuit_data_is_current`, `mldsa_fips204_lean_is_current` fail when stale); `VECTORS`: `cargo run --release -p quotient --example v5z_statement_vectors -- VECTORS --plain` |
| `lake exe pi1-setup-check TRACE` | π1's setup commitments computed in Lean from the program of leanVM's trace (`Spec.Pi1.setupWords`, leanPCS's prover) = `setupReference` and `setupBench8`, the program in scope (`decide` of `Security.Contracts.Pi1SetupsHold`, the hypothesis `pi1Setups`) | leanVM's execution trace (`bytecode.bin`, `meta.txt`), written by `bench.sh` (`LEANVM_TRACE_DUMP`), at 8 or 128 signatures |

**Compiled with the fast forms.** The statement is compiled as written: `K`'s product bit by bit, the Keccak round as
loops, the prover's maps one entry at a time. Every runner compiles the statement's definitions again
(`fast_copy_modules`, `Fast.Copy`), in a module of `Test/Fast/` it imports or, for
`mldsa-fips204-diff` (FIPS 204's SHAKE on `Fast.Keccak`), in its own: each copy has the definition's value,
the kernel checks the equation, and a `@[csimp]` lemma compiles the definition as the copy. Under them, proved forms:
`K`'s product by integer products of words with holes, three by Karatsuba on halves (`Test/Fast/KMul.lean`, against the
statement's loop on naturals with `xor` for the sum: a product of words with holes holds, at its class's bits, the
parities of nibble digits that never carry), `E`'s by Karatsuba and with a factor in `K` by three
(`Test/Fast/Field.lean`, from `K`'s product distributing over `xor` and commuting), Keccak's
(`Fast.Keccak`), and the prover's long loops by tasks, each proved equal to its loop
(`Test/Fast/Par.lean`, `Sum.lean`, `Mle.lean`; the copies by hand in `Test/Fast/Base.lean` and `Test/Fast/Pi2.lean`: the
transforms' layers, the codewords' lanes, the Merkle trees, the sumchecks' rounds and folds, WHIR's tables, the
multilinear extensions, π2's `h` and `q`). The long loops read and write words packed in a `ByteArray`, eight bytes a
word of `K`, three words an element of `E` (`Test/Fast/Packed.lean`: each read proved to give the word written): no
boxed word and no reference count to change, which a task changes atomically on a shared array. On them: the additive
transforms of `K` (`Test/Fast/Transform.lean`), the stack's NTT and its codewords (`Test/Fast/Codes.lean`), π2's `h` and
`q`, each task with its own copy of the formulas it reads (`parOfFnLocal`); leanPCS's opening starts its first fold
rounds from blocks of 64 entries (`Test/Fast/Whir.lean`: an entry of the batched equality kernel at the rotated point is
the kernel of the first `n − 6` coordinates continued by the last six, the products in the statement's order), so no
table of `2^n` elements of `E` is made, and the first level's query table is computed entry by entry. Nothing is trusted
beyond the compiler; no `@[extern]`, `implemented_by` or `native_decide`. `tools/fast_check.py` reads the build's C and
checks that no runner's `main` reaches the statement's slow definitions (from `formal/`,
`python3 -I tools/fast_check.py . Proofs/all/.lake/build/ir/Test/*.c`: `0 slow leaves reached` for each runner).
These proofs use no Mathlib, and the checks `pi2-witness-check` and `eip-check-wiring` evaluate are defined apart from
their proofs (`Pi2.Eval`, `Membership.Completeness.Wiring`; `membership-differential`'s witness decoding,
`Membership.F0.Circ.Defs`), so a runner compiles only `Spec`, `Fast`, `Test/`, those modules and, for
`membership-data-check`, `pi1-setup-check` and `pi2-setup-check`, `Security.Contracts` with what it imports (`Security`
imports no Mathlib; `Test/Fast/Contracts.lean` copies it with the fast forms): no other proof module and no Mathlib. The
statement's costly constants (membership's deployed index, its words and its circuit's padded wiring, π2's four deployed
circuits with their `σ`) are functions of `()`: a compiled constant is evaluated, by the statement's code, when a
program that imports it starts. The runners compute them with the fast copies, once, when first used.

**Results** (the commit's build; the Rust's vectors written by `--locked` builds; on an AMD EPYC 9355P, 32 cores, at
most two runners at a time; the time to start (until `main`), the wall time and the peak memory):

| Runner | Result | Start | Time | Memory |
|---|---|---|---|---|
| `eip-vectors` | 94 of 94 checks pass | 0.2 s | 0.06 s | 11 MB |
| `evm-graph-diff` (membership) | 38 cases agree (membership's graph of 441 nodes) | 0.1 s | 0.05 s | 11 MB |
| `evm-graph-diff` (D8t, S32) | 52, 54 cases agree (π2's graphs at 8 signatures, `PI2_VECTOR`'s default, 1,177 and 2,430 nodes; `Data/{D8t,S32}Graph.lean` hold the 128-signature graphs, 1,232 and 2,448) | 0.03 s | 0.08 s, 0.11 s | 11 MB, 15 MB |
| `membership-differential VECTORS --prover --index --evm FILE` | 563 cases in 8 groups agree, 0 disagree | 0.2 s | 39 s | 4.1 GB |
| `membership-differential FULL --prover --index` (`--full` vectors: the deployed circuit's honest proof too) | 545 cases in 7 groups agree, 0 disagree; the 4 honest proofs of the group `Q` (the honest prover's cases) byte for byte, the deployed circuit's included | 0.2 s | 14 min | 23 GB |
| `membership-data-check` | the circuit (`3,899,810` rows used; peel: `4,194,312` terms resolved) and the index commitment agree | 0.4 s | 25 s | 2.9 GB |
| `eip-check-wiring` | `wiringCheck: true` | 0.2 s | 58 s | 5.1 GB |
| `pi1-differential` | 48 vectors, 14 terminal vectors, 261 table lines, 3 row seeds, 2 graphs: 0 failures | 0.7 s | 27 s | 113 MB |
| `pi1-prover-diff DUMP` (8 signatures) | every check holds, through the whole proof (stream, claims, openings) | 0.4 s | 7.7 min | 5.7 GB |
| `pi1-prover-diff DUMP` (128 signatures) | every check holds, through the whole proof, the `SHA3` rows in leanVM's interleaved order (`TraceState.ordered`) | 0.4 s | 71 min (`full` 35 min) | 65 GB |
| `pi2-differential` | 5 cases run, 0 failed: all checks pass (5 real proofs) | 0.5 s | 9.4 s | 1.4 GB |
| `pi2-circuit-diff graph G C…` (8, 128 signatures) | D8t and S32 equal the Rust's (259 and 618 lines; 271 and 628) | 0.6 s | 44 s, 82 s | 5.9 GB |
| `pi2-circuit-diff sponge`, `pad` | the sixteen sponges (SHAKE256 at 32, 135, 136, 137 and 288 bytes; the chain at 135, 136 and 272; both widths) equal; 202 of 202 cases | 0.6 s | 6.2 s, 5.5 s | 252 MB, 84 MB |
| `pi2-circuit-diff deployed` | the four deployed instances equal the compiler's | 0.6 s | 68 s | 6.2 GB |
| `pi2-contract-check` | D8t and S32: the verifier view is the written-out one, the seed prefix is the name and the IV | 0.6 s | 4.4 s | 1.2 GB |
| `pi2-setup-check` | `σ` and the four setup commitments agree (`Pi2SetupHolds`) | 9.3 s | 43 s | 6.8 GB |
| `pi1-setup-check TRACE` (8 or 128 signatures) | `Pi1SetupsHold: true` (the same program in both traces) | 0.4 s | 24 s, 24 s | 774 MB |
| `pi2-witness-check --points` | `witnessCheck` true at the 24 other commitments (all at once; `partial`, exit 2, as for any run that is not the whole hypothesis) | 10.6 s | 5.1 min | 42 GB |
| `pi2-witness-check` | `witnessCheck` true at the four deployments | 10.6 s | 4.9 min | 8.5 GB |
| `pi2-prover-diff Test/Pi2ProverVectors/example.txt` | 3 cases run, 0 failed: all checks pass | 0.4 s | 18 s | 155 MB |
| `pi2-prover-diff --open` on `keccak8_rec4` (D8t) | all checks pass: the plan, the witness, the public reads, `W`'s words, the stream, the three claims and openings | 0.4 s | 7.1 min | 22 GB |
| `pi2-prover-diff --open` on `keccak8_rec4_s32` (S32) | all checks pass, as for D8t | 0.4 s | 4.4 min | 11.3 GB |
| `pi2-prover-diff` on `keccak8_rec4` (D8t) | all checks pass: the plan, the witness, the public reads, `W`'s and `Q`'s words, the stream | 0.4 s | 7.3 min | 22 GB |
| `pi2-prover-diff` on `keccak8_rec4_s32` (S32) | all checks pass, as for D8t | 0.4 s | 4.1 min | 11.2 GB |

The times and memory of the π1 and π2 rows, and the time of `membership-differential FULL`, are of the build before
the merge of pull request 31 (which changed none of π1's and π2's Lean); this commit's build passes them all (but
`pi1-prover-diff` at 128 signatures, not run on it), on a machine too busy to time them (`FULL` took 17 and 20 min
there).

A runner starts in under a second: the statement's costly constants are functions of `()` (above). `pi2-setup-check`
and `pi2-witness-check` build the deployments they check when they start (about 9 to 11 s, the circuits' `σ`).

The Rust side: every `*_lean_is_current` check passes (`lean_data`, `lean_chacha_vectors`, `lean5`, `lean_eip_vectors`,
`lean_statement_keccak`, `lean_evm_graph`, `lean_graph_keccak`, `lean_circuit_dump`, `lean_fips204_vectors`; the ignored
ones included), and so does the ignored writer `lean_keccak_vectors` (its real proofs accepted, their mutations not).

## Membership v5g: knowledge soundness (`Proofs/membership`)

`knowledgeSoundness_holds` (the extractor `membershipExtractor`): from `knowledgeSoundness_of_needs` and
`needs_holds : Needs LeanPcs.pcsExtractor` (`frame_le`, `pcs_le`, `chain_le`, on `PcsUse`). Its parts:

| Module | What it proves |
|---|---|
| `Membership.F1.*` | the reduction's algebra on the half domain, generic in `K ⊂ E`: the linear copy argument (`linearCopy_residues`), the merge by `Y³ ∉ K` (`merge_Y3`), the errors forced to zero by peeling under (P5z) (`errors_zero_of_peeled`), the identity on `T'`, the conic witness claim (`wRead_conic`), the rounds' bad sets (`card_round1_le5`, `card_round2_le5`, `card_conic_le`: `E1`, `D2`, `2 \|E\|`; the states, `card_state₂_le`, `card_state₄_le`), the half domain on a Cantor basis (`Params.ofCantor`) |
| `Membership.F0.*` | the deployed circuit (`Spec.Membership.membership 22`): `beta` a Cantor basis (`isCantorBasis`, kernel evaluation), the labels (`label_eq_cellLabel`), the padded wiring (`idx_sigma`; `paddedSigma_agree`, the Rust's splice equal to the wiring of the padded rows, by reasoning on the loop), the instance `deployedParams`, its pole condition by the circuit's structure (`p5z_deployed`), cells satisfying it spelling a witness of the statement (`relation_of_sat`: SHAKE256 of a one-block message bit by bit, `Circ/Shake320Spec.lean`'s `shake320_bits` and `shakeRate_bits` (the rate's bits, `x`'s hash read to 80 bytes), `Chi/Membership.lean`'s `spec_membershipBuild`; the builder's rows at most `4,010,312`) |
| `Membership.Claims.*` | the three claims of `Spec.Membership.claimsAt` holding of `W`, the index's committed words and `T` only if F1's verifier accepts their polynomials (`accepts_of_claims`), `W` and `T` read as F1's messages (`readW`, `readT`), the committed index as F1's (`index`, the additive transform `coefficients` inverted), `Y³ ∉ K` |
| `Membership.Soundness.*` | the experiment traced (`experiment_eq`: the verifier's challenges and reads returned, its verdict a function of them; the chain's four calls (the sponge with `0x02`), five permutation calls, `PcsUse.TranscriptChain`; `t` and `r` the last call's rate, `PcsUse.Rate`), the extractor (leanPCS's at `W`'s commitment, decoded), the three events (`FrameMismatch`, `PcsBreak`, `ChainHit` at F1's bad sets) and `Needs`, their bounds `ksBound`'s terms (the game's calls `gameCalls`, the index's at leanPCS's own counts, `Honest.honest_extracted_at`); off them the extractor finds a witness (`extracts_of`); `knowledgeSoundness_of_needs`; a claim's bytes decode to the claim (`decodeClaim_claimBytes`) |

**`Needs`**, each field on `experimentT` for an adversary of at most `Q < 2^160` calls (above it `ksBound Q ≥ 1`):
`frame` (an accepted frame whose openings are of other claims than the PIOP's: an `h40` (SHAKE256-320) collision over
`π`; `FrameBound`), `pcs` (an accepted frame of the PIOP's claims that do not hold of the words leanPCS's extractor
reads at `W` and `T`, or of the index's committed words; `PcsBound`), `chain` (for bad sets of at most `badAlpha =
3·2^24 + 4` values of `α`, `badS = 2^25` of `s`, `badT = 2` of the conic's `t`, `badR = 1` of the wiring's `r`, chosen
from the words extracted under the commitments absorbed before them, `listW = listT = 2` words a commitment (`survOf`:
the sole candidate of the word under its root, in each of the word's two readings, "What is proved"): an accepted frame
whose challenges fall in them; `ChainBad`, `ChainWords`, `ChainBound` (at a chain kit, `ChainKit`: the statement a label
names, `stOfLabel`, and the shapes of `W` and `T`, `shapeW` and `shapeT`; v5g's `memKit`, v5p's too), on
`PcsUse.WordChain`: `α`'s and `s`'s answers digests (`allBad`, `PcsUse.fresh_le`), the last step's rate answer `t` or
`r` in its bad set (`wideBad`, `PcsUse.Rate.freshRate_le`, `card_wideBad_le`); a chain call and a SHAKE256 call are
distinct queries, their suffix bytes `0x02` and `0x1F`, whatever the lengths).

## Membership v5g: completeness (`Proofs/membership`, `Membership.Completeness`)

`completeness_holds : wiringCheck = true → Security.Membership.Completeness`: the honest frame, made with uniform coins
by the deployed prover of a statement it has a witness for, is rejected, or none is made, with probability at most
`completenessBound Q` (159.0 bits). Every call of the game is charged: the adversary's `Q` and `2^33` more
(`Completeness.honestCalls_le`, about `2^32.0`): the setup's and the three commitments at leanPCS's count level by level
(`PcsUse.commit_cost'`, `5 · 2^23` at `2^28` words), the three openings' (`PcsUse.prove_cost'`, about `2^30.3` to
`2^30.7` each, grinding included, none before level `0`'s fold rounds), the chain's (the label, `α`'s and `s`'s steps
one call each, the wide step of `t` and `r` two) and the frame check's (`Completeness.expG_cost`). The terms: the
chain's degenerate challenges, each a fresh answer of the chain (`α`: `alphaBad` and `0, γ, σ_u(0), σ_v(0)`, at most
`2^24 + 6`; `s`: the `5 · 2^23 + 12` roots of the reduction's denominators; `t = 1 + s`, the wide step's digest's
challenge; `r` never refused), `2^-166.2` a call, with the transcript's 40-byte state reuses and repeated answers
(`2^-319` a pair), capacity collisions and changed answers (`PcsUse.fresh_le`, `PcsUse.TranscriptChain.stateBad`,
`PcsUse.capBad_le`); leanPCS's completeness for each of the three openings, the calls before its commitment and between
it and its point (`PcsUse.honestOpening_accepted`). Its parts:

| Module | What it proves |
|---|---|
| `Completeness.Iface` | the honest prover's arrays as F1's messages (`padCells`, `msg₁`, `tData`, `msg₂`), the degenerate `α` (`alphaBad`: the labels and the roots of the `b` correction's denominator), the algebra's two halves `SatHonest`, `ConsistentHonest` |
| `Completeness.Cells` | `sat_honest`: the padded cells of a witness (`Spec.Membership.cells` of the deployed circuit, padding rows of any words) satisfy the deployed instance, directly on the deployed circuit's cells (gates, padded copies, pins by Horner's rule on the packing rows) |
| `Completeness.Quotient` | `consistentHonest`: off `alphaBad` the prover's `T` data exists (the `b` correction's denominator is `bPoly α`) and its message satisfies F1's identity: `h` interpolates the copy sum on `T'` (its top coefficient zero), the numerator vanishes on `T'`, `q = N/Z'` on the coset, the `b` correction, `A₀ + Z' X A₁ = q + b D_u D_v`, `B₀ = X h` |
| `Completeness.Tables` | the padded cells are the cells F1 reads off `msg₁` (`cells_msg₁`); `W`'s and `T`'s masked layouts read at their data positions are `msg₁` and `msg₂`, `T`'s masks weighing `1 + Y + Y³ = 0` (`readW_wWords`, `readT_tWords`) |
| `Completeness.Claims` | the revealed values are the true ones (`revealedAt_eq`, `novelEval_eq`); where `claimsAt` returns claims at the true values and `T`'s message satisfies the identity at `s`, the three claims hold of `W`, the index's words and `T` (`holds_of_consistentAt`, `accepts_of_claims` the other way) |
| `Completeness.Natural`, `Run`, `Frame`, `Accept` | the prover and the verifier through monad morphisms; the honest run at a function `g` for the permutation (`walk`); the honest frame's bytes parse back, its openings are accepted (`verifyBytes_honest`), its claims well-formed; **`honest_accepts`**: at any `g` and any coins, every proof the deployed prover makes gives a frame the frame check at `g` accepts, unless the frame's `α` is in `alphaBad` |
| `Completeness.Experiment`, `End` (on `PcsUse.Honest`) | a run against the lazily sampled permutation of a computation of coins and forward calls is its run at any function agreeing with the final edges (`PcsUse.Honest.bridge`); the experiment traced (`expT_eq`); a choice in scope rejected with a proof made and no degenerate `α` never happens (`zero`); `completeness_of_needs`, `completeness_holds` |
| `Completeness.Staged` | the deployed prover in `ExceptT`, each stop named (`Fail`: a commitment, `T`'s data, the verifier's refusal, each opening), equal to the prover with its stops forgotten (`proveCellsWith_eq`); the experiment with its stop named (`expI`, `expT_eq_expI`) |
| `Completeness.Costs`, `Games` (on `PcsUse.Opening`) | a staged game with one honest opening refuses it at most as often as `PcsUse.honestOpeningGame` (`PcsUse.Opening.openingGame_le`); the honest run's calls (`proveAll_cost`, `honestCalls_le`); the experiment guarded by the statement's form (`expG`, `Pr_expI_le`, `expG_cost`), written three ways as a game with one opening (`expG_eqW`, `expG_eqI`, `expG_eqT`): each opening refused at most `Security.LeanPcs.completenessBound (Q + 2^33)` (`Pr_wProve_le`, `Pr_iProve_le`, `Pr_tProve_le`) |
| `Completeness.BadS`, `Chain`, `Hits` | on the honest stream the reduction refuses only a degenerate `α`, `s` or `t` (`claimsAt_none`, `card_sBad_le`); the bad answers `cBad` (`card_cBad_le`), a degenerate challenge of the honest chain in the transcript a fresh bad answer or a capacity collision (`hit_bad`); the honest run's degenerate stops and the frame check's degenerate `α` are such hits of the record (`always_hit`), at most `(Q + 2^33)/2^165 + (Q + 2^33)²/2^318` (`Pr_chain_le`) |
| `Completeness.Bound` | the stops that never happen (`always_noStop`: a commitment of a valid shape, a statement in scope well-formed); `Needs` and `needs_holds`, the PCS layer's bound `needsBound` |

**`Needs`**, on `expT`, for an adversary of at most `Q < 2^200` calls: a choice in scope with no proof made (a
degenerate `α`, `s` or `t`, or an opening refused) or with the frame check's `α` in `alphaBad`, at most `needsBound Q`,
the whole bound (`zero`: a choice in scope rejected otherwise never happens); `needs_holds` proves it.

## Membership v5g: zero knowledge (`Proofs/membership`, `Membership.Zk`)

`zeroKnowledge_holds`, `zeroKnowledgePre_holds` (`Compose/Holds.lean`), by
`zeroKnowledge_both_of_steps : RealClosePre → EndClose → ZeroKnowledge simulator ∧ ZeroKnowledgePre simulator`
(`Security.Membership`, for well-formed statements, `WellFormed`: a 32-byte key with no `piop_key`, as the deployed
contract requires; the one-proof first step is the pre-proof one with no call before the choice, `realClose_of_pre`):
the simulator (`simulator`, `Compose/End/Ideal.lean`) answers every call of `π`, `π⁻¹` in leanPCS's two-oracle
random-oracle model and makes a proof from the statement alone (`fakeProof`: `W` and `T` Merkle-lazy on leanPCS's
simulator's tables, the revealed values of columns with no cell and fresh padding words, `blankColumns`, the openings at
the verifier's points and values). The chain, its errors summing to at most `zkBound` (`zkPreBound`):

| Step | From | To | Status |
|---|---|---|---|
| `RealClose` (`RealClosePre`) | the real world | `hybW1`: `W`, `T` honest in their layouts, `H` a call | proved given `wiringCheck` (`realClosePre_holds`, `Compose/Real/Assembly.lean`; the coupling `unifCoupling_holds`, the reported runs, `DeployedBad`: `α ∈ alphaBad` or `t = 1` by a union over the calls (`BadAt.lean`), every other report a flag of the masked prover's own run (`Flags.lean`, `Couple2.lean`) bounded once in the random-oracle model (`FlagsSn.lean`, `FlagsStops.lean`), `gapError = 21/2^128 + (N + 2^35)/2^167 + (N + 2^90)²/2^398`, `GapArith.lean`): the hash transfer for any game (`transferZ`), `hybW1`'s prover in any monad (`maskedProverWith`, `realGameE_envWWith`), the deployed prover against it at a fixed permutation (`DeployedClose` from the reporting prover `proveCellsHF`, `deployedClose_of`), the masked prover's calls (`maskedCost_holds`, `2^90`), the mask tables' laws (`deployedF_relTriple_unif`) |
| `layout_close` (`W`) | `hybW1` | `hybW2`: `W` simulated | proved: leanPCS's two steps (`rom_close_lazy`, `lazy_close_fake`) for an environment (`envWWith`) in `W`'s layout |
| `boundary_eq_with` | `hybW2` | `hybT1` | proved (`Compose/End/Boundary.lean`) |
| `layout_close` (`T`) | `hybT1` | `hybT2`: `W`, `T` simulated | proved, in `T`'s layout (`envTWith`) |
| `EndClose` | `hybT2` | the ideal world | proved from the evaluated `wiringCheck` (`endClose`, `Compose/EndClose/`: `alphaFresh`, `verifierAccepts`, `freshS`, `pr_preA_sBad_le`): the games flat (`hybT2_pr`, `ideal_pr`), the claimed values the verifier's off a bad run (`gameA_le`; the algebra, `claims_good`; the verifier recomputes the prover's `α`, `s`, `verifier_agrees`), the padding draw moved after `s` (`gameB_pr`), the revealed values of the witness's columns against no cell's by the padding rows (`gameLate_le`: `revealed_uniform`, at least `183,677` padding rows (the deployed circuit has `294,494`), `badX ≤ 2^-126`) |
| `envCost_holds` | | | proved: the environments make at most `2^33` calls besides the distinguisher's, for statements of at most `74` bytes (`Compose/End/Cost.lean`, the deployed shapes' counts; the label one block) |

**The Merkle hybrid** (`layout_close`, leanPCS's `rom_close_lazy`) runs after `RealClose`'s indifferentiability transfer
of SHAKE256-320 (`transferZ`, from `Common.transfer2_320`; `gapError`'s quadratic term), in the random-oracle
model where a leaf's digest is `H` of its whole row's bytes: an unopened leaf of a planted tree is hit only if `H` is
asked at those bytes, and the words `ZkLayout.rowBlock` of its row, 17 lanes `a = 0` (`W`: the data lanes `30, 32, …,
62`, `wBlock`; `T`: lanes `0, 2, …, 32`, `tBlock`), are uniform given the view (`moveBlock`: Lemmas 3′ and 6′'s stage 2
with the leaf as one more query, the basis lanes the partner lanes of `D`, `1, 3, 5, 7`): `2^31 / 2^1088` a call
(`leafProb`), within `m1Error`'s `(Q + 2^82) / 2^1000`, inside each layout's `(Q + 2^35) / 2^189`. No sponge block is
used, so the leaf's order of its lanes enters only through which word of the row a lane is
(`LeanVM.Prover.stackWordFast`); the argument of [`docs/membership.md`](../docs/membership.md) §6.5 from the leaf's
first sponge block (`2^-896` a call) is not the one proved.

The well-formed statements in the relation have resolved claims of `74` bytes (`resolvedClaim_length`,
`claimBounded`), which bounds the calls the honest prover makes hashing the statement in the transcript's chain.

**`EndClose`** (`Compose/EndClose/`) rests on three statements on the honest run of `hybT2` up to the verifier's claims,
after a first phase in scope of at most `Q` calls, all proved: **`alphaFresh`**, `α ∈ alphaBadC` but rarely (`α` the
indifferentiability simulator's answer at the chain state that absorbs `W`'s fresh planted root); **`verifierAccepts`**,
off `α ∈ alphaBadC` and `s` degenerate the verifier returns claims but rarely not; and `s` after `T`'s commitment, one
table of masks (`FreshS.lean`, `FreshSRun.lean`: `s ∈ K`, `freshS`, and `s` degenerate at `α`, `pr_preA_sBad_le`, rare;
`commit_readyG_le`, `commit_readyF_le`, within `commitBoundF`; the planted root's tree, `EndClose/PlantRoot.lean`,
`plantRun_root_le`, ported from leanVM `3f48028f`). `α`'s and `s`'s steps hash one block (`chalData`, the state and a
root, `80` bytes): a planted root makes its input new, no edge from it and no answer of `H` at its message (`ReadyF`),
so its answer is uniform (`chainOneCall_le`).
`t` and `r` come from one wide step of two blocks (`chainTwoCalls_le`, its second input new but rarely); only `t`,
the state's last `24` bytes, is used: the wide draw's `r` plays no part, so no uniformity of `r` is assumed. The
label's IV is a constant (Keccak-f[1600] of the index commitment), not a call of the permutation.
`honestAccepts`, `endClose : wiringCheck = true → EndClose`, `zeroKnowledge_both : RealClosePre → wiringCheck = true →
ZeroKnowledge simulator ∧ ZeroKnowledgePre simulator`.

The steps after the first are stated after any first phase (`envWWith`, `GoodStart`: in scope, or a constant
decision), so the pre-proof statement uses them unchanged. The ideal worlds are the simulator's games
(`idealWorld_toProbComp`, `idealPre_Pr`).

**`RealClose`** (`Compose/Real/`): **`unifCoupling_holds`**, at a fixed permutation the reporting deployed prover
(`proveCellsHF`) on uniform tables and `hybW1`'s prover couple (the deployed proof is the masked one unless reported),
proved branch by branch for a generic index; **`deployedBad_holds`** (`Assembly.lean`, given `wiringCheck`), the
reported runs within `gapError N` for well-formed statements, each charged once: `α ∈ alphaBad` or `t = 1` by a union
over the game's calls (`BadAt.atBad_le`, `2^-168` a call); every other report raises a flag of the masked prover's own
run at a fixed permutation (`Couple2.unifFlags_at`), the flags' game is carried to the random-oracle model
(`flGame_transfer`) and each flag bounded there once (`flag_sn_le`: `s ∈ sNear`; `flag_ws_le`, `flag_ts_le`: a stopped
opening at a hiding point); their sum is within `gapError` (`gapSum_le`). `realClosePre_holds`.

`SimExtractable` is stated for a frame whose check reads no answer a simulated proof programmed (`Simulator.fromProof`,
the simulator's own predicate; membership's `memFromProof`: a call that hits an edge a simulated proof added, or extends
a path a simulated proof tainted; so a frame reusing a simulated proof's commitments or openings is out of scope, "What
is proved") and is **proved with no hypothesis**, `Membership.Se.simExtractable_holds` within `seBound k Q`
(`Membership/Se/`): a reduction to knowledge soundness that reruns the setup and emulates the simulator's programming
privately, coupled step by step with the experiment (`PcsUse.Pr_interp_le`, `Se/Main.lean se_le_ideal`).

## π1-rec4: knowledge soundness (`Proofs/pi1`)

`knowledgeSoundness_holds`, for every deployment in scope (both reference shapes, 128 and 8 signatures; a program of
the shape's `2^logBytecode` instructions whose last is not a `JUMP`, `Deployment.Valid`) and 32-byte public inputs:
`C1`'s words, extracted by leanPCS's extractor under the commitment the stream names and decoded (`Pi1.Sound.decode`:
the memory read off `C1`'s columns, the halting step count), satisfy `Spec.KeccakVm.KvHolds` but with probability at
most `ksBound Q`. Its parts:

| Module | What it proves |
|---|---|
| `Pi1.Basic`, `Pi1.Api.*` | what the proofs use of `Spec.Pi1`'s definitions: the shape's facts, the column lists' entries (`mem_c1Columns`, `mem_c2Columns`), the constants' values (`pi1_omega`) |
| `Pi1.Sound.{Game,Pcs,End}` | the experiment as a game with openings, its PCS layer (`knowledgeSoundness_of`) |
| `Pi1.Stack`, `Pi1.Sound.Decode` | `C1`'s words read as the Keccak VM's stack and decoded; the arithmetization's soundness (`KeccakArith.kvSoundness`, `Proofs/keccak_vm`) gives `KvHolds` (`kvHolds_decode`) |
| `Pi1.Sound.Code`, `Pi1.Sound.Link`, `Pi1.Sound.Chain` | the reduction as a chain program (`reduce_obsEq`), the Fiat–Shamir chain theorem over `n` rounds (`Pr_lostWon_le`) and π1's instance of it |
| `Pi1.Piop.*`, `Pi1.Rounds`, `Pi1.Flock` | π1-rec4's round-by-round PIOP from its identity model: round `0`'s bus (`mainSoundSq`), Flock on the Keccak-f block, the identities at `t`, the ring switch, the batch; its errors (`piop_count`) and last link (`lostWon`) |
| `Pi1.Ids.Bus.*`, `Pi1.Ids.Polys.Main` | the bus model read off `C1` (`busModel`): the heap (`hdOf`) realizing the Keccak VM's bus, the constraint vectors' vanishing giving its constraints, counts, public lines and the lanes' copies (`cvec_ok`), the identities as polynomials giving round `0`'s state (`mainOfPolys`) |
| `Pi1.Ids.Eval.*` | the relations at `t` vanishing give the identities at `t` (`diffsEval`), the slots' points (`slotsShort`) |
| `Pi1.Ids.Functionals.*` | `coordinateFunctionals` at `SHA3`'s heights `15` and `11` checked by the kernel (about 4 min): `y_l(ω_x) = x_l` (`eval_yP_pointE`), `Z_bad ≠ 0` |
| `Pi1.Ids.Checks.*`, `Pi1.Sound.Holds` | the identities' degrees, each column at its own variables, a quotient's chunks at their sizes, a sum at its larger term (`degTotal ≤ 23,445,507` at 128 signatures, `3,915,779` at 8), the relations' number (`187`, `189`), the rounds (`rounds_rec4_of`), the chain's sum over rounds `≤ 2^925` with two words under each of `C1`'s and `C2`'s commitments (the sole candidate of the word under the root, in each of the word's two readings) (`hcs_of`): `2^-163` a call at both shapes, `ksBound`'s first term; the assembly (`knowledgeSoundness_of_ids`) |

The identities' degrees bound is evaluated by the kernel at the reference shape in about 6 minutes
(`degTotal_reference`).

## π1-rec4: completeness (`Proofs/pi1/Pi1/Complete`)

`completeness` (157.8 bits; the degenerate challenges charged on every call of the adversary, the prover and the
verifier, the commitment's binding on every pair), for the honest prover `Spec.Pi1.proveWith` (`Spec/Pi1/Prover/*`, the
Rust's byte for byte at 8 and 128 signatures: `pi1-prover-diff`), on 32-byte public inputs. Its parts:

| Module | What it proves |
|---|---|
| `Pi1.Complete.{Staged,Games,Openings,Residual,Natural*,Phase}` | the staged prover (`proveWith_eq`), the experiment as games, the three openings accepted but with leanPCS's completeness bound, the honest prover's calls (`≤ 2^33`), the residual at the final edges' function (`completeness_of_coreFacts`) |
| `Pi1.Complete.Sync`, `Glue.*` | the writer and the verifier's channel synchronised; the verifier on the honest stream phase by phase (`PrefixRun`, `coreFacts_of_rel`): the deterministic core `CoreFacts Bad` from the relations at `t` |
| `Core.Trace.*` | `traceOf`'s trace exists and satisfies `TraceFacts` (`traceFacts_honest`): the bus balanced on its rows (`busBalanced_of`), `SHA3`'s copies (Flock's rounds = Keccak-f[1600]) |
| `Core.Flock.*` | Flock's prover against `verifyWalked`: the rounds, the block witness, the skip's interpolation, the lincheck's rows, the terminal and the ring switch's relation (`FlockComplete`) |
| `Core.Rel.*` | the heap, the quotients exact (tree, leaves, `Q_W`), the reads of `C1`, `C2` and the setup at `t`, every relation at `t` holding (`Assemble.relationsAtT : RelationsAtT`): the constraint relation, the heap's, each used block's (`memory_rel`, `bytecode_rel`, `table_rel`: the numerator exact at `t`, `Z_act(t) Z_pad(t) = w_r(t)`) |
| `Core.Batch.*` | `reduce = reduceCombined >>= finish`, the weights on the cube, the batch's target, the verifier's end on the honest proof |
| `Pi1.Complete.Bad.*`, `Final` | the degenerate challenges: a vanishing bus fingerprint (`BadBetaAt`, bound through the commitment's binding: `treeFirst`, `treeUnique_keyed`, recorded queries) and `t` a root of the merge polynomial (`BadYAt`, `yEdges_exist`); `completeness_final`, `completeness_of_rel`, `completeness` |

## The recursion: π2's soundness and completeness (`Proofs/pi2`, `Proofs/recursion`)

**Knowledge soundness** (`Recursion.Main`): `Recursion.knowledgeSoundness_of_checks (Pi2.Sound.checks_of h)`, per
fold: π2's soundness (`Pi2.Sound.pi2Sound_of`: the games' bounds `Needs`, proved, and π2's algebra at the compiled
circuits, `Pi2.Sound.algebra_holds`, from `Checks`), then the reduction to π1's and the `h40` terms
(`Recursion.Reduce`, `Recursion.End`). `Checks` comes from `setupCheck` at every π1 setup commitment
(`Pi2.Sound.checks_of`), which `WitnessUniform` and `witnessCheck` at the deployed ones give
(`Pi2.Complete.setupCheck_all`).

| Module | Contents |
|---|---|
| `Pi2.Piop` | π2's PIOP at the polynomial level, both folds: the linear copy argument with virtual pushes, the rounds' bad sets |
| `Pi2.Circuit` | the compiler's circuit computes π1's recorded graph (`acceptsCheck`), the layout's checks, the ports' limbs |
| `Pi2.Eval` | the definitions of the evaluated checks (`setupCheck`, `witnessCheck` and what they call), without proofs: the modules of `Pi2.Circuit`, `Pi2.Sound` and `Pi2.Complete` that hold them import them |
| `Pi2.Sound` | the experiment traced, the chain's bad answers, leanPCS's extraction of the openings, `algebra_holds`, `checks_of`; the claim on `Q` read through its slots (`Pi2.Sound.Slots`, `quotient_claim_slots`: `H` at `(1, 1)` and limb `l` at the code `3 − l`, so the point's last four coordinates are complements) |
| `Pi2.Contract` | the deployed contracts (`Spec.Evm.run` of their graphs) are the verifiers: the verifier replayed against the graph in the kernel (`d8t_check`, `s32_check`) and simulated on every calldata |
| `Recursion.Reduce`, `End`, `Main` | the reduction (`knowledgeSoundnessReduction_of`), its instance at the checks |

**Completeness** (`Recursion.Complete.Main`): `completeness fold`, one proof for both folds, from `WitnessUniform`
and `witnessCheck` at the deployed setup commitments, π1's honest run at Keccak-f[1600] failing left as a free term
(`pi1Fails`): π1's honest prover's facts (`pi1Honest`, from π1's completeness), π2's honest prover in Lean
(`Spec.Pi2.proveWith`, byte-equal to the Rust's: `pi2-prover-diff`), its witness from the plan
(`Pi2.Complete.witnessFacts`), the fold's algebra (`algebraClaims`: `algebraFacts_values`, `algebraFactsBlock`), the
openings' refusals, the chain's degenerate challenges and the stops that never happen, each charged on the honest
run's `2^35` calls (`Recursion.Complete.Needs.*`). What differs between the folds is a `ChainFold` record (the chain's
bad answers, their number, the hits after π1's proof: `chainValues`, `chainBlock`), and one `chainNeeds` bounds both.

## The recursion: π1 by its recorded graph (`Proofs/pi1`, `Pi1.Hazard`; `Proofs/recursion`, `Recursion.Recorded`)

π2's circuit runs π1's recorded graph (`Spec.Pi1.record`), so the recursion's knowledge soundness charges one π1 term:
π1 accepted **by its recorded graph** at Keccak-f[1600] while π1's extractor finds no valid execution. Its analogue in
the random-permutation model, for programs in scope, is proved with no hypothesis:
**`Recursion.Recorded.recordedKnowledgeSoundness : Security.Pi1.RecordedKnowledgeSoundness (extractor
LeanPcs.pcsExtractor decode)`**, at `ksBound Q + hazardBound Q`, `hazardBound Q = (Q + 2^41)/2^174 + (Q + 2^41)²/2^313`.
The graph and the verifier are one code (`Spec.Pi1.reduce`) whose only scalar comparisons are `combine`'s merges of
points, by node on the recorder and by value on `E`.

| Module | Contents |
|---|---|
| `Pi1.Graph` | the recorder's run simulates the verifier on `E` (`SimG`, `Rel Nat E`: a node and its value), every function but `combine`; a read past the stream's end is the only escape (`sim_reduceRels`, `sim_batch`) |
| `Pi1.Hazard.{Split,Safe}`, `Pi1.Complete.Glue.Prefix.Form` | `reduce` = its prefix before the merges, then the merges and the batch (`reduce_eq_rels`); the prefix's normal form on `E` (`reduceRels_eq_nf`) and what its relations are (`PrefixFacts`: `MergeSafe`, the layouts) |
| `Pi1.Hazard.{CombineT,CombineRec,Weights}` | the recorder's merges read at values (`combine_record`, `combineT`); off the roots of `Z_bad = (y_0 + X)(y_0 + p_0)` they give the verifier's weights (`weightAtE_combineT`: a merge by value strictly extends a point only at `y(t)`, and only there) |
| `Pi1.Hazard.{Tail*,Main}` | **`graphOrHazard`**: wherever the graph returns claims, the verifier returns the same, or the stream is a merge hazard (`HazardRun`: `t` a root of `Z_bad`) |
| `Pi1.Hazard.{Game,Chain*,Bound}` | **`Pr_hazard_le`**: in the random-permutation model, an adversary of `Q` calls hits the hazard with probability at most `hazardBound Q` (the chain theorem, one round, `Z_bad ≠ 0` of degree `≤ 2^17`, `natDegree_zBad_le`) |
| `Recursion.Recorded` | at a fixed permutation a recorded break is π1's break or a hazard (`break_cases`), averaged over permutations |

The recursion's π1 term itself is about π1's Fiat–Shamir at the fixed Keccak-f[1600], like the `h40` collision term,
and no theorem bounds it. This random-permutation statement is its analogue, for programs in scope and an adversary
given π1's setup commitment alone (the reduction's `pi1Adversary` is given both setups); taking it as the bound is the
Fiat–Shamir heuristic, as for π1 on its own (π2's term is a proved bound). The recorded graph is also checked against
π1's Rust verifier (`pi1-differential`, `crates/leanvm/rec/tests/graph.rs`).

## ML-DSA-87 and v5p (`Proofs/plain`, `Proofs/mldsa`)

One of the EIP draft's benchmarks, but not part of `EipFormal.theorems_hold`: ML-DSA-87 verification (FIPS 204) as a
circuit of membership's gate over `K`, proven by **v5p**, membership's v5z without zero knowledge, on v5g's chain (the
label `quotient-v5p-plain ‖ IV ‖ resolved claim`, `t` and `r` of one wide step; `docs/mldsa.md`). Each package
audits its axioms (`Plain/Axioms.lean`, `Mldsa/Axioms.lean`: `[propext, Classical.choice, Quot.sound]`). `Spec.Plain`
instantiates membership's one verifier (`Spec.Membership.claimsAtWith`, `reduceBy`, `verifyBy`, `verifyFrameBy`, as
the Rust's one `reduce_with`); v5p's soundness proof applies membership's chain bad events (at its chain kit,
`Membership.Soundness.ChainKit`), F1's bad sets and state argument (`Membership.Soundness.bad₁Of` …
`state₁_of_accepts`) and the bound's arithmetic, and adapts the rest (the traced experiment, the claims at `2^22` rows)
from membership's.

| Statement | Theorem | Bound | Hypotheses |
|---|---|---|---|
| v5p's knowledge soundness, any circuit at `2^22` rows (stated in `Security.Plain`) | `Plain.Soundness.knowledgeSoundness_of_checks σ hperm hpole` | `Plain.Model.ksBound Q` (membership v5g's terms at `2^22` rows, `W` and the index `2^24`, `T` `2^27` words; `badAlpha = 3·2^24 + 4`, `badS = 2^25`, `t` and `r` on the last step's rate; `g = gameCalls Q = Q + 4,719,237`: the setup's `5·2^19` and the frame check's, membership's `checkCalls` = 2,097,797 = 5 + 2^8 + 64·(2^15 − 2) + 2^9 (the chain's 5, the contract's `pcs_statement` of 3 claims, at most 64 openings, the block's `pcs_statement` of them); `g·chainCount/2^192`, `2^27.81`, `2^-164.19` a call; `modelTerm` `4g²/2^512 + 5g²/2^508`): **157.32 bits** at `T = Q + 1,281,279,282` (157.98 the linear terms alone), the four extractions' `4·2^-160` the limit | `Plain.permCheck σ`, `Plain.poleCheck σ` (computed, proved sound) |
| cells satisfying the circuit for OpenSSL's key (`deployed ()`) at five words spell a `64`-byte `μ` and a signature (`Spec.Mldsa.Circuit.muOf`, `sigOf`: read off their wires) that FIPS 204's Verify_internal accepts on `μ`, the words `h40("mldsa87-msg", μ)`'s (`Security.Mldsa.SpellsSignature`) | `Mldsa.Soundness.relation_of_sat` | exact | `deployedOkCheck`, `deployedWireCheck`, `deployedKeyBoundCheck` |
| an accepted frame's extracted cells satisfy the circuit and spell a `64`-byte `μ` whose `h40("mldsa87-msg", μ)`'s five words are the statement's words (the frame's message's) and a signature valid on it for the circuit's key (`Security.Mldsa.BreaksWith (SpellsSignature (fipsKey key))`) | `Mldsa.Soundness.knowledgeSoundness` | `ksBound Q`, 157.32 bits | `Checks` (the three above, `permCheck`, `poleCheck` on `deployedSigma ()` computed in Lean) |
| on bytes: an accepted frame's extracted cells satisfy the circuit and spell a `64`-byte `μ` whose `h40("mldsa87-msg", μ)`'s five words are the statement's words and a signature whose encoding by FIPS 204's sigEncode (`Spec.Mldsa.Fips204.sigEncode`, Algorithm 26 with BitPack and HintBitPack) is `sigBytes` = 4,627 bytes that ML-DSA.Verify_internal on bytes (`Spec.Mldsa.Fips204.verifyInternal`) accepts for OpenSSL's public key `pk` on every `M′` with `H(H(pk, 64) ‖ M′, 64) = μ` (`Security.Mldsa.BreaksWith (SpellsSignatureBytes pk)`); from `knowledgeSoundness` by `Mldsa.Fips.verifyInternal_sigEncode` (sigDecode inverts sigEncode on signatures with `λ/4` bytes of `c̃`, `z` in `[−γ1 + 1, γ1]` and at most `ω` hint ones: `sigDecode_sigEncode`, `hintBitUnpack_hintBitPack`; `verifyMu` gives the first and the last, `zCoeffOf` the second) | `Mldsa.Soundness.knowledgeSoundness_bytes` | `ksBound Q`, 157.32 bits | `Checks`, `pkKeyCheck` (`pk`'s `2,592` bytes, and `expandKey (pkDecode pk)` the circuit's key) |
| the deployed index commitment `Spec.Mldsa.Circuit.Data.indexCommitment` is the game's honest one (`Security.Mldsa.IndexIsDeployed`: leanPCS's commitment with Keccak-f[1600] of `plainIndexWords σ`); the PIOP contract's function (`Spec.Mldsa.verifyFrame`) is by definition the model's verifier at Keccak-f[1600] and that commitment | `Mldsa.Soundness.indexIsDeployed` | exact, evaluated (`deployedIndexCheck_iff`) | `deployedIndexCheck` |

`relation_of_sat` composes, along the builder's `run` (`Mldsa.Run.spec_run`): the circuit's wiring gives a valuation
of its sources (`Mldsa.Wire`); every gadget's specification on the builder (`Mldsa.Link`) from what each piece proves
— the exponent gadgets and their bounds (`Mldsa.Exp`), the lazy NTT is Algorithm 41 mod `q` and the pointwise check
gives `w = w'_approx` (`Mldsa.Ntt`), the decomposition and UseHint, `z`'s range, the hints' weight (`Mldsa.Bits`),
SampleInBall (`Mldsa.Ball`), SHAKE256 (`Mldsa.Shake`); the sections (`Mldsa.Run.Inputs`, `Mldsa.Run.Hash`,
`Mldsa.Run.Main`); and FIPS 204's `verifyMu` (`Spec.Mldsa.Fips204`) from the parts (`Mldsa.Fips.verifyMu_of_circuit`).

**Evaluated** (`lake exe mldsa-soundness-check`, the AMD EPYC 9355P, 31 s, 2.7 GB): `pkKeyCheck` (OpenSSL's public
key, `Spec.Mldsa.Circuit.Data.pkHex`, generated from the vector file: its `2,592` bytes and its expanded key) 18 ms,
`deployedKeyBoundCheck` 0 ms, `deployedOkCheck` (the builder's value-free assertions, `build`'s flag) 0 ms,
`deployedWireCheck` (a cycle certificate of the wiring) 2.4 s, `permCheck` 0.3 s, `poleCheck` 1.0 s,
`deployedIndexCheck` (`Security.MldsaIndex`: leanPCS's commitment with Keccak-f[1600] of `plainIndexWords σ`, `2^24`
words, by the Lean's prover, is `Spec/Mldsa/Circuit/Index.lean`'s, which
`crates/mldsa/circuit/tests/lean_circuit_dump.rs` writes from the Rust's `circuit::setup`) 23.5 s: all true. The `ok`
flag is what the gadgets' specifications take (the Rust's static checks: the `2^62` bounds, the lengths); the theorems
are for the deployed key.

**Runners**: `mldsa-fips204-diff` (`Spec.Mldsa.Fips204` against the Rust and OpenSSL: 361 cases; and sigEncode inverting
sigDecode on OpenSSL's signatures and the Rust's edited ones that decode, 27 cases), `mldsa-circuit-check` (the Lean
circuit = the Rust's by digest, the pole condition: 11 s, 1.0 GB), `mldsa-wire-check` (2.4 s), `plain-differential`
(`Spec.Plain` against `verify_with(Variant::Plain, …)`: 58 cases), and `mldsa-soundness-check` above (with a control
wiring that passes `permCheck` and fails `poleCheck`).

**Not covered**: that the `μ` is a consumer's: the frame carries only `h40("mldsa87-msg", μ)`, so from the extracted
`μ` to the one a consumer computed rests on SHAKE256-320's collision resistance at the fixed Keccak-f[1600], which no
theorem bounds; the plain contract (`evm::v5z::contract_with(Variant::Plain, …)`) against its function
`Spec.Mldsa.verifyFrame` (tested against the Rust verifier: a real proof's every input bit at `2^17` rows, random and
degenerate inputs at every size to `2^23`, the honest frame at `2^22`; membership's contract is proved to be its
verifier); every key (the `ok` flag is evaluated at the deployed key, not
proved for all); the random-permutation model and Fiat–Shamir, as for membership.
