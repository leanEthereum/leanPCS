<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# formal/: Lean 4 statements and proofs of the deployed protocols

The Lean states the deployed protocols of this commit (`Spec/`: the Rust transcribed, checked against it by the
differential runners), their security statements (`Security/`) and proves them (`Proofs/`): membership v5g and
the three-layer chain that proves a leanVM execution (the stock leanVM proof U, π1 that verifies U, and
π2v13 in its two folds, D8t's fold values and S32's block fold, that verifies π1), every PCS claim opened by leanPCS,
every proof a proof frame of the EIP draft; and the ML-DSA-87 benchmark on v5p ("ML-DSA-87 and v5p").

## What is proved

**`EipFormal.theorems_hold (h : EipFormal.Hypotheses …) : Security.Pi1.EipTheorems …`**
(`Proofs/all/EipFormal.lean`): every statement below, at leanPCS's extractor and simulator, membership's extractor and
simulator, the stock leanVM extractor and prover, π1's extractor `EipFormal.pi1Extractor`, and π2's honest prover;
π1's deployment, its release and the deployment's data (`EipFormal.Class`) are parameters. `Hypotheses` holds the
evaluated checks, one named assumption and facts of the deployment, each with its exact statement ("Hypotheses",
`Proofs/all/EipFormal/Statement.lean`); what is not proved is in [LIMITATIONS.md](./LIMITATIONS.md). Its axioms are
Lean's own, pinned by `#guard_msgs in #print axioms`: `[propext, Classical.choice, Quot.sound]`, as are those of the
theorems the tables below name (each package's `Axioms.lean`); every other declaration is audited against the same
three ("Maintaining the proofs").

**`EipFormal.Xmss.theorems_hold`** (`Proofs/all/EipFormal/Xmss.lean`) states `EipFormal.Closed`
(`Proofs/all/EipFormal/Statement.lean`) at the deployment of the benchmark program, and `EipFormal.closed`
(`Proofs/all/EipFormal/Closed.lean`) proves it. The deployment has one circuit of π1 at the capacity
`LeanVM.Parameters.Whir.maxLogStack` (32), which replays each stock proof of the program that the stock verifier
accepts with a stack of at most `2^32` words, at each size and rate. The guests of 8, 128 and 400 signatures are such
proofs.
The theorem gives every statement at π1's deployment (`EipFormal.deploymentOf`, whose prover is the Spec prover with the
witness of the verifier circuit's generator) and its release (`EipFormal.releaseOf`), for each program and contract
address. Its hypotheses are the facts that the runners evaluate at the deployment (`EipFormal.Pi1Facts`, `Facts`,
`Views`, `witness`), membership's two checks and the assumption `witnessUniform`. The runners evaluate the facts at the
program whose bytecode the Rust writes, since `pi1-setup-diff capacity` decodes the bytecode words to a program whose
bytecode they are
(`Spec.Inner.programOf`). The facts fix the program by its IV (`Facts.programIv`) and π1's circuit by its digest
(`Pi1Facts.digest`), each only up to a Keccak-256 collision.

- **Each part from its own hypotheses.** `Security.Pi1.EipTheorems` has five parts, each proved on its own:
  `EipFormal.leanPcs_holds : LeanPcsTheorems …` and `stock_holds : StockTheorems …` (U's theorems, proved in
  `Proofs/stock`) from no hypothesis, `membership_holds : MembershipHypotheses → MembershipTheorems …` (`wiring` for
  completeness and zero knowledge, `index` for the model), `pi1_holds : Deployed … → Pi1Theorems …` (π1's
  circuit, its knowledge soundness at both readings and its completeness, proved in `Proofs/verifier_circuit` and
  `Proofs/pi1`) and `chain_holds : ChainHypotheses … → ChainTheorems …` (π2 on π1 in both folds, from the fields
  `model`, `views`, `deployed`, `witness`, `witnessUniform`). `theorems_hold` joins them. `Closed` has the same five
  parts as its fields. π1's part takes `Pi1Counts`, the verifier circuit at the admitted capacity, a program
  of at most `2^27` instructions and bounds on the circuit's sizes, which `Pi1Facts` gives at each deployment
  (`pi1Counts_of`), and π2's
  part on π1 takes `Facts`, `Views`, `witness` and
  `witnessUniform`. If `witnessUniform` failed at some root, π2's part would say nothing, the others would stand. No
  soundness theorem reads π1's prover (`deployed.honest`). π1 and the chain have no zero knowledge statement.
- **The model.** Every bound is at an adversary of `Q` calls of the permutation `π`, `π⁻¹` (Keccak-f[1600] as a random
  permutation, `Security.Probability`): the transcripts' Fiat–Shamir, leanPCS's trees, the setups' commitments and
  membership's frame's `pcs_statement` are calls of it. The relations (membership's `x`'s hash, SHAKE256 with the tag
  `membership-x` read to 80 bytes, and its Merkle path and message of `h40`, SHAKE256-320 with the tags
  `membership-node`, `membership-msg`), the stock verifier and π1 at Keccak-f[1600], π2's circuit and the chain's
  `pcs_statement` use the fixed Keccak-f[1600] (`Spec.Frame.keccakPermutation`):
  membership's tree is a SHAKE256-320 of the same padding as leanPCS's, but evaluated outside the games (the relation,
  the circuit, the honest prover's cells), it makes no call of `π` and no bound charges it. In the random-oracle steps
  the two sponges over `π` are one hash oracle on a message and its suffix byte (`LeanPcs.RomCalls`,
  `LeanPcs.Sponge320`): SHAKE256's `0x1F` (leanPCS's trees and claim seeds, `h40`) and the transcripts' chain's
  `0x02` (`Spec.Chain`, `LeanPcs.chainTag`; any other input is padded with `0x06`). A chain call is never a
  SHAKE256 call, whatever their lengths (`LeanPcs.pcsHashWith_chain`). No game calls Keccak-256 over `π`: it is computed
  at the fixed Keccak-f[1600] only (the circuits' digests, the membership prover's key derivation).
- **The statement's hash.** `h40(tag, x)` is SHAKE256-320 of `tag32 ‖ x` (`Spec.Frame.h40With`, one sponge call,
  leanPCS's tree hash); a statement hashes its claims' hashes and their count, one byte
  (`Spec.Frame.statementInput`, which the binding peels off first: `statementRun_inj`). Over `π`, two claim
  lists of one `pcs_statement` computed in a game of `Q` calls have probability at most `Q·2Q/2^512 + Q·Q/2^320 +
  2Q²/2^508` (`PcsUse.statementCollision_le`: a capacity collision, `capBad_le`, or a SHAKE256-320 collision,
  `shakeCollision_le`): 160.0 bits as `−log₂ sup min(1, ε)/T`, the collisions about `T²/2^320`. Membership's frame
  charges it at its game's calls `g`: `frameTerm = g²/2^320`.
- **Bits** are the worst case over every adversary and every number of calls: `−log₂ sup_T min(1, ε)/T`, `T` the
  game's calls in all (the adversary's `Q` and the honest calls the bound charges: `Q + 2^33` for membership's
  completeness and zero knowledge, `Q + 1,281,279,282 ≈ Q + 2^30.25` for its knowledge soundness, `Q + 2^41` for π1's
  target, `Q + 2^42` for π2). The collisions (the transcripts' 40-byte chain states, leanPCS's digests, the frame's
  `h40`) are the quadratic terms, and cost about one bit: π1's target 156.98 → 155.99 bits, π2 158.36 → 157.11,
  membership 157.98 → 157.32 (the linear terms alone, then all). They are the Lean's charges (`(Q + 2^41)²/2^313`,
  `(Q + 2^42)²/2^315`), which reach 1 near `2^157` calls, not a 320-bit birthday bound.
- **Extractors.** Knowledge soundness states no running time: an extractor is any function of the statement, the frame
  and the log of the setup's and the adversary's queries (their coins and calls). The theorems hold at explicit
  straight-line extractors (leanPCS's takes the one table consistent with the log, membership's decodes it),
  `noncomputable` (`Classical.choice`, `Nat.find`); for membership, where most messages have witnesses, the
  statement says "knowledge" only at that instance.

**Membership v5g** (`Proofs/membership`): the statement is the message `msg = h40("membership-msg", y ‖ root)`, `x`'s
hash `xh = SHAKE256(tag32("membership-x") ‖ x)` read to 80 bytes (one Keccak-f) its leaf (the first 40 bytes,
`h40("membership-x", x)`) and `y` (the last 40), the root of a depth-32 tree of the leaf and `h40("membership-node",
left ‖ right)` (`Spec.Membership.Relation`); the circuit pins its five `K`-words (eight pins, `2^22` rows,
`3,899,810` used).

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

- **`2^33` in these bounds is `Security.Membership.proofCalls`**: the calls of `π`, `π⁻¹` each proof is charged
  (the setup's, the honest prover's and the frame check's together are fewer, `Completeness.honestCalls_le`).
- **Simulation-extractability is weaker than the usual notion.** The adversary wins only with a frame none of whose
  check's calls is answered from what a simulated proof programmed, and that predicate is the simulator's own field
  (`Simulator.fromProof`; zero knowledge does not constrain it). For the deployed simulator (`memFromProof`: an edge a
  simulated proof added, or a path it tainted) every frame that reuses a simulated proof's commitments, Merkle paths or
  openings, such as a simulated proof under another contract address or its `W` under another `msg`, is outside the
  statement, not excluded by it. No freshness of the statement is asked.
- **Zero knowledge is statistical in the model, for uniform coins** (`uniformDraw`); the deployed prover draws them
  from ChaCha12 ("Trusted").

**The chain: the stock leanVM proof U, π1 and π2, Slow-Prover/Low-Gas and Fast-Prover/High-Gas** (`Proofs/stock`,
`Proofs/pi1`, `Proofs/verifier_circuit`, `Proofs/pi2`, `Proofs/chain`; one fixed program `d.program`, π1's
deployment `d` and release `r`; each chain statement for both folds: Slow-Prover/Low-Gas is D8t's `.values`,
Fast-Prover/High-Gas S32's `.block`). The statements are in `Security.Pi1`. Each layer has its theorems in
its own model: π2's end at an accepted run of π1's recorded verifier (`ChainTheorems`), π1's at an accepted U
(`Pi1Theorems`), and the stock system's at a valid execution (`StockTheorems`). Their composition is assumption 2 of
[LIMITATIONS.md](./LIMITATIONS.md).

| Statement | Theorem | Bound | Hypotheses |
|---|---|---|---|
| U's knowledge soundness for the fixed program, in the stock system's own model (`StockKnowledgeSoundness`) | `Stock.stockKnowledgeSoundness` | `(Q+2^14)/2^128 + (Q+2^14)²/2^255` (127.00 bits) | none |
| U's completeness, for executions in π1's scope (`StockCompleteness`) | `Stock.stockCompleteness` | `(Q+2^52)/2^320 + (Q+2^82)²/2^508` | none |
| π1's circuit is the verifier circuit of its program (`CircuitCorrect`) | `VerifierCircuit.Proof.circuitCorrectU`, `EipFormal.circuitCorrect_of` | exact | `deployed` |
| π1's knowledge soundness, scalar and recorded verifier (`KnowledgeSoundness … .verifier`, `.recorded`) | `Pi1.Proof.Knowledge.knowledgeSoundness`, `recordedKnowledgeSoundness` | `ksBound Q = (Q+2^41)/2^163 + (Q+2^41)/2^157 + (Q+2^41)²/2^313` (155.99 bits), at both readings | `deployed` (not `deployed.honest`) |
| π1's completeness (`Completeness`) | `Pi1.Proof.completeness` | `completenessBound Q = (Q+2^34)/2^160 + (Q+2^34)²/2^316 + 3·Security.LeanPcs.completenessBound(Q+2^33)` (157.8 bits) | `deployed` |
| π2 on π1: an accepted frame whose extracted stream and first three openings π1's recorded reading rejects (`OuterReduction`) | `Chain.Hypotheses.outerReduction` | `pi2Bound fold Q + Pr[Collision]`, `pi2Bound fold Q = (Q + 2^42)(pi2RoundError fold + 3/2^160) + (Q + 2^42)²/2^315` (157.11 bits in both folds) | `deployed` (not `deployed.honest`), `witness`, `witnessUniform` |
| completeness of the honest chain (`ChainCompleteness`) | `Chain.Hypotheses.completeness` | `Recursion.completenessBound fold Q + Pr[pi1Failure] + Pr[stockFailure]`, `Recursion.completenessBound fold Q = (Q+2^35)/2^160 + (Q+2^35)²/2^317 + ownClaims·Security.LeanPcs.completenessBound(Q+2^35)` (158.25 bits) | `deployed`, `witness`, `witnessUniform` |
| each fold's released contract is π2's verifier on π1 at the released roots (`ChainTheorems.contract`) | `EipFormal.contract_holds` (`Pi2.Contract.contract_is_verifier`) | exact | `model`, `views`, `deployed` |
| the games' constants are the deployed ones (`ModelIsDeployed`) | the hypothesis restated (`ChainTheorems.model`) | exact | `model` (partly evaluated) |

- **Terms no theorem bounds.** `OuterReduction` bounds a break by `pi2Bound` (proved: π2's soundness on π1's recorded
  verifier, `Chain.Target`, `Chain.Sound`) plus `Pr[Collision]`, an `h40` collision at the fixed Keccak-f[1600], which
  no theorem bounds. Its analogue over `π` is `PcsUse.statementCollision_le`'s. The step from π1's recorded reading
  accepted at Keccak-f[1600] to an accepted U is π1's `recordedKnowledgeSoundness` in π1's own model. Taking the
  analogues as the bounds is the Fiat–Shamir heuristic.
- **From U to an execution.** The stock extractor reads U's calls from the log of `π`. In the chain, π1 verifies U at
  the fixed Keccak-f[1600] (its Fiat–Shamir, its grind and its Merkle trees), so the log holds none of U's calls. The
  step from an accepted U to a valid execution is therefore not a theorem. It follows from the random-permutation
  assumption at each level ([LIMITATIONS.md](./LIMITATIONS.md), assumption 2), with the stock system's own bound.
- **The bound, term by term.** The bits below are of each level's own bound, in the measure above, with the supremum
  over `T = 2^(k/1000)`. The summed rows compose the levels by assumption 2, not by a theorem. The stock term stays a
  term of its own. U is a proof of the stock leanVM, whose bound targets 128 bits, and each other term is at 155.99
  bits or more. So the stock term sets the execution claim's bits, and a stock leanVM at 160 bits gives the execution
  claim 155.66 bits.

| Term | Bits | Stock term at 160 bits |
|---|---|---|
| π2, `pi2Bound fold Q` (proved) | 157.11 | 157.11 |
| π1 recorded at Keccak-f[1600], analogue `ksBound Q` | 155.99 | 155.99 |
| `h40` collision at Keccak-f[1600], analogue about `T²/2^320` (`PcsUse.statementCollision_le`) | 160.00 | 160.00 |
| the accepted-U step, the three terms above summed (assumption 2) | 155.71 | 155.71 |
| U at Keccak-f[1600], the stock system's bound in its own model (`StockKnowledgeSoundness`), `(Q+2^14)/2^128 + (Q+2^14)²/2^255` | 127.00 | 160.00 (`(Q+2^14)/2^160`) |
| the frame's execution claim, the four terms summed | 127.00 | 155.66 |

- **Completeness** leaves `Pr[pi1Failure]` and `Pr[stockFailure]` free: the honest runs of π1 and of the stock
  prover at Keccak-f[1600] failing.
- **One codeword a commitment.** leanPCS's opening analyses its level `0` in the unique-decoding regime, so a word has
  at most one candidate and a commitment is its root alone. The Fiat–Shamir chains of π2 (`Pi2.Chain`) and of
  membership, on one generic chain (`PcsUse.WordChain`), charge each round over the words its commitments can be read
  as at the round's query: the sole candidate of the word under the root. **The word's two readings**: the word a root
  commits to is read from the calls the log has answered (each leaf an accepted opening's, the zero row where there is
  none) and from no call (the zero word), `LeanPcs.wordUnder`; each reading has at most one candidate, so a commitment
  counts as at most two words (`survOf`). The extracted words are that candidate (`mem_survOf`) when the words under
  known roots never change (`PcsUse.stableBad`) and no root is named before its tree (`rootBad`).

**leanPCS** (`Proofs/leanpcs`): `LeanPcs.theorems_hold : Security.LeanPcsTheorems` (extraction, completeness,
and completeness and zero knowledge in its own masked layout, `docs/leanpcs/zk_for_free.tex`), with no hypothesis:
extraction 159.0 bits (`extractionBound Q = (Q+2^15)/2^160 + (Q+2^15)²/2^319`), completeness 188.0, zero knowledge
189.0. A commitment is a root alone: the opening's level 0 is analysed in the unique-decoding regime (`udThr`, a list
of one codeword, `n_0` exceptional fold challenges by ArkLib's `ProximityGap.lineExactAgreementBound_unique`;
`LeanPcs.Protocol.Whir.Params.Unique`, its certificate `(κ, R, 0, 0)` in `Params/Table.lean`), so the extractor
returns the unique candidate of the word under the root (`LeanPcs.extractAt`).

## Hypotheses

The fields of `EipFormal.Hypotheses d r k`, by kind. Each is stated in full in
`Proofs/all/EipFormal/Statement.lean`; none is discharged by another field.

**Evaluated checks.** Facts about the deployed data that the kernel could check in principle but that take too long
or too much memory there; each is a `Bool` (or an equation) computed by a compiled executable of `Proofs/all/Test/`
(`lake build Test`, then `lake exe NAME` from `Proofs/all`); their times and memory are under "Results".

| Hypothesis | What it says | Evaluated by | Result |
|---|---|---|---|
| `membership.wiring`: `Membership.Completeness.wiringCheck = true` | the `b` correction's denominator `Index.bDenominator` is not the zero polynomial | `lake exe eip-check-wiring` (it evaluates `wiringCheck`'s body, `check_eq : check deployedIndex.bDenominator = wiringCheck` by `rfl`; `wiringCheck` alone in `Membership.Completeness.Wiring`) | true (`d0, d1, d2 ≠ 0`) |
| `membership.index`: `Security.Contracts.MembershipIndexIsDeployed` | the deployed index commitment `Data.indexCommitment` is leanPCS's commitment with Keccak-f[1600] of the index's words (`keccakCommitment indexShape indexWords`), as the game's setup commits them | `lake exe membership-data-check` (`membershipIndexCheck ()`, which is it decided: `membershipIndexCheck_iff`) | holds (with the circuit's checks) |
| `witness`: `Chain.Complete.witnessCheck (target k fold) k.data.fixedRoot = true`, both folds | at π1's recorded verifier and IV at the deployed fixed root: soundness's `setupCheck` (the compiled circuit computes the recorded graph, `acceptsCheck`; its layout's checks, `layoutCheck`; the block fold's view block-diagonal) and the witness plan's checks (`planCheck`: the honest witness satisfies the circuit) | `lake exe pi1-witness-check xmss` (it evaluates `Chain.Eval.witnessCheckAt`, equal to `witnessCheck` by `rfl`: `Chain.Complete.witnessCheck_eq`; with `--points` or a fold label it says `partial` and exits `2` when all it ran holds) | true in both folds |
| `views : EipFormal.Views k`, that is `inst.spec = k.view fold ∧ (k.release.contract fold).seedPrefix = (k.view fold).fold.name ++ inst.iv` at `inst := (target k fold).instanceAt ⟨k.data.fixedRoot, k.release.sigma fold, []⟩`, both folds | π2's instance on π1 at the deployment's released roots has the deployment's written-out verifier view (`Spec.Inner.View.xmss`), and the contract's seed prefix is the fold's name and the instance's IV. With them the deployment's kernel replay (`k.contracts`, `Pi2.Contract.Xmss.isVerifier`) gives the contract's equation (`EipFormal.contract_holds`) | `lake exe pi2-release-check` (from `formal/tools`) | holds in both folds ("Results") |

**Named assumption.** It is about π1's fixed root, which the model draws at random but the deployment fixes:

* `witnessUniform`: `Chain.Complete.WitnessUniform (target k fold) k.data.fixedRoot`, both folds. The check takes,
  at every fixed root, its value at the deployed one. The compiled circuit does depend on the root: the fixed claim's
  root and π1's IV enter it as constants, so its rows and `σ` move with their bits; only the Boolean is assumed not to.
  It is not proved. `pi1-witness-check --points` evaluates the check at five other roots (an all-zero root, a
  root of one bit, an all-ones root, two pseudo-random ones), true at all ten in the two folds ("Results"). With `witness` it gives `setupCheck` at every root, which π2's soundness on π1 takes.

**Facts of the deployment.** A concrete deployment has these by its definition. `EipFormal.deploymentOf k` is π1's
deployment of `k`. There `EipFormal.closed` proves `deployed` from `EipFormal.Pi1Facts` and `model`
from `EipFormal.Facts`, which `pi1-setup-diff capacity` and `pi2-release-check` evaluate; `deployed.honest`
holds by the definition of `deploymentOf`.

* `model : ModelIsDeployed d r`: the games' constants are the deployed ones. `pi2-release-check` evaluates, in both
  folds, σ's root as leanPCS's commitment of the setup's words, the instance's fold, its inner calls and its reads.
  `pi1-setup-diff capacity` evaluates F's root as the commitment of the fixed words and `programIv`.
* `deployed : Deployed d r k`: π1's circuit is the verifier circuit of its program at the capacity `k.capacity`, which
  `Admitted` accepts (`circuit`). π1's verifier is the specification's at that circuit (`pi1`, `Pi1Is`): the circuit is well formed,
  `Setup.new` gives the deployed layout at each fixed root, the IV binds the circuit's digest, and π1 is
  `Pi1.Statement.protocolOf` with π1's own prover, so its fixed table, its IV and both readings over every
  permutation are the specification's. π1's prover is the Spec prover (`honest`, `Pi1.Statement.IsHonest`,
  `honestProve`). It makes the setup at the root, takes the witness of the verifier circuit's generator
  (`Spec.VerifierCircuit.Universal.build`, through `Pi1.Statement.buildAt`) on the input and the stock proof, and
  runs `Spec.Pi1.Prover.prove`, the transcription of `crates/leanvm/rec_1/src/prover.rs`. Only completeness reads it.
  `pi1-prover-diff` checks the Spec prover against the Rust's byte for byte on the sample circuit of π1's tests. In
  each fold π2 compiles π1's recorded verifier `k.data.graph` (`compiled`), the
  released fixed root is `k.data.fixedRoot` (`fixedRoot`), and the released roots of σ and the contracts are the
  deployment's `k.release` (`release`). `Setup.new` reads the fixed root only for the layout's `fixed` and the IV
  (`EipFormal.setup_new_root`), so its check at the deployed root gives `setup` at every root. The data are tested, not proved. `differential.py --capacity` checks that the Lean
  builder's circuit is the Rust's, wire for wire, at the capacity. `pi1-setup-diff capacity` checks the
  circuit's digest (`digest`), and `pi1-setup-diff sample` checks `Setup.new` against the Rust on two sample circuits.
  `pi1-graph-diff` checks that `Spec.Inner.graph` at the deployed root is the Rust's recording node for node,
  with the Rust's IV, and that its run on an honest stream gives the Rust's claims. `pi2-circuit-diff graph` checks that
  π2's compiler on it gives the Rust's circuits in both folds. `pi1-setup-diff capacity` also checks the circuit's
  well-formedness (`wellFormed`) and `Setup.new` at the capacity (`setup`).

**π1's prover in the chain.** What π2's completeness takes of π1 (`Chain.Complete.Pi1Honest`) is proved from
`deployed` (`EipFormal.pi1Honest`). π1's prover at Keccak-f[1600] calls the permutation forward only and at most
`9 · 2^30` times (`EipFormal.pi1Prover`, from `Pi1.Proof.Game.forward` and `cost`), the fixed table's shape is valid,
and both readings at Keccak-f[1600] are values. π1's completeness takes the generator's replay
(`Pi1.Statement.Replays`), which `EipFormal.replays` proves from `VerifierCircuit.Proof.ComposeU.buildReplays` at
each admitted program and capacity. The verifier circuit's correctness is proved
(`VerifierCircuit.Proof.circuitCorrectU`) at each admitted program and capacity, which `deployed.circuit` gives.

**Trusted.** What the statements rest on beyond `Hypotheses` is in [LIMITATIONS.md](./LIMITATIONS.md).

## Layout

Definitions transcribed from the Rust in `Spec/`, games and end statements in `Security/`, proofs in
`Proofs/`, one Lake package each, dependencies one way (Spec ← Security ← Proofs).

**Provenance.** The field, Keccak, the ISA, leanVM's verifier and honest prover and leanPCS's verifier (`Spec.Field`,
`Spec.Keccak`, `Spec.LeanIsa`, `Spec/{Verifier,Prover}/`, `Spec.Schemes.LeanPcsVerifier`) and the random-permutation
model (`Security.Probability`) are upstream leanVM's own Lean (<https://github.com/leanEthereum/leanVM>, `formal/`;
Copyright (c) 2026 leanEthereum, MIT OR Apache-2.0, [`LICENSE-MIT`](LICENSE-MIT), [`LICENSE-APACHE`](LICENSE-APACHE)),
the Lake dependencies `spec` and `security` at leanVM `179bd99f`. leanPCS's prover and zero-knowledge layout
(`Spec/LeanPcs/`), its statements (`Security/LeanPcs.lean`) and its proofs (`Proofs/leanpcs`) are derived from leanVM
`3f48028f`, cut to what this repository's theorems and runners use; they are this repository's code, maintained here.
The construction they prove is explained in [`docs/leanpcs/zk_for_free.tex`](../docs/leanpcs/zk_for_free.tex).
`Proofs/stock` and `Proofs/leanpcs` read upstream leanVM's proofs as the Lake dependency `lean-vm` at `179bd99f`, with
its packages `common` and `fast`.

| Directory | Lake package | Library | Contents |
|---|---|---|---|
| `Spec/` | `leanpcs-spec` | `Spec` | computable definitions, Lean core and `Std` only, on leanVM's `spec` (the fields `Spec.Field`: `K`, `E`, Keccak, the ISA `Spec.LeanIsa`, leanVM's verifier and prover `Spec/{Verifier,Prover}`, leanPCS's verifier `Spec.Schemes.LeanPcsVerifier`): leanPCS's prover (`Spec.LeanPcs`), `Spec.Bytes`, `Spec.Frame.*` (`h40`, `pcsStatement`, the proof frame), `Spec.Chacha`, `Spec.Evm.*` (recorded graphs, `run`), `Spec.Membership.*`, `Spec.Record` (the recorded verifier's graph and its run), `Spec.Inner` (π1's recorder and deployment data), `Spec.Pi1` (its setup and prover in `Proofs/pi1`'s `Pi1Setup`), `Spec.Pi2.*`, `Spec.Plain.*`, `Spec.Mldsa.*`, `Spec.KeccakVm.*` (the Keccak VM), `Spec.RingTower` (the ring switch in tower order); `Spec.Scalar`, `Spec.Cantor` and `Spec.Transcript` hold the channel class, the domain and the transcript helpers that `Spec.Pi1` uses |
| `Security/` | `leanpcs-security` | `Security` | the random-permutation model (leanVM's `Security.Probability`, `Security.Model`), leanPCS's statements (`Security.LeanPcs`), and `Security.{Frame,Membership,Recursion,Contracts,EipTheorems,Pi1}` (`Security.Recursion`: π2's setup and bounds; `Security.Pi1`: π1, the chain and `EipTheorems`); the ML-DSA-87 benchmark's (`Security.Plain`, `Security.Mldsa`, `Security.MldsaIndex`) |
| `Proofs/leanpcs` | `leanpcs` | `LeanPcs` | leanPCS's proofs and `LeanPcs.theorems_hold`: extraction (`LeanPcs.Sound`), completeness (`LeanPcs.Complete`), zero knowledge (`LeanPcs.Zk`: the chain in any masked layout and environment, `LeanPcs.Zk.Masked`, at leanPCS's own layout), on WHIR's (`LeanPcs.Protocol.Whir`), the random permutation and the sponges (`LeanPcs.RpmCalls`, `LeanPcs.Sponge320`, on leanVM's `Common`), the fields' facts (`LeanPcs.Field`, …), the honest prover's (`LeanPcs.WhirProver`, on `Spec.Prover`); the axiom audit (`LeanPcs.AxiomAudit`) |
| `Proofs/base` | `eip-base` | `Base` | generic lemmas (`Base.Facts`), the Rust primitives' field and the kernel's product (`Base.Field.*`), the Cantor and novel bases and the additive transform (`Base.Ntt`), Keccak-f[1600] bit by bit (`Base.Keccak.*`), the contracts' graphs run node by node (`Base.Evm.*`), tables, the heap's tree |
| `Proofs/pcs` | `eip-pcs` | `PcsUse` | leanPCS as the protocols use it: extraction, several openings, the frame, the transcripts' Fiat–Shamir chain (`PcsUse.TranscriptChain`, `Spec.Chain`; costs, counts and births, `PcsUse.Chain`), the words under a commitment along a chain (`PcsUse.WordChain`), honest runs and staged games (`PcsUse.Honest`), membership's masked layouts' requirements (`PcsUse.Zk.Layouts`) |
| `Proofs/keccak_vm` | `eip-keccak-vm` | `KeccakVmProofs` | the parts of the Keccak VM's arithmetization that `Proofs/pi1` reads |
| `Proofs/membership` | `eip-membership` | `Membership` | membership v5g |
| `Proofs/pi2` | `eip-pi2` | `Pi2` | π2v13, both folds |
| `Proofs/chain` | `eip-chain` | `Chain` | the chain's end theorems: π2 on a recorded graph (`Chain.Target`), its instance at π1, the reductions and completeness |
| `Proofs/pi1` | `eip-pi1` | `Pi1`, `Pi1Setup` | π1's setup and prover (`Spec.Pi1.Setup`, `Spec.Pi1.Prover`, in `Pi1Setup`); π1's knowledge soundness at both readings and π1's completeness; what the end statements read of π1 in `Pi1/Statement/` (`protocolOf`, `claimsWith`, `honestProve`, `IsHonest`, `WellFormed`), what the proofs take of a deployment of π1 in `Pi1/Proof/Parts/` |
| `Proofs/verifier_circuit` | `eip-verifier-circuit` | `VerifierCircuit`, `VerifierCircuitSpec` | the verifier circuit (`Spec.VerifierCircuit`, in `VerifierCircuitSpec`) and its correctness (`VerifierCircuit.Proof.circuitCorrectU`) |
| `Proofs/stock` | `eip-stock` | `Stock` | the stock leanVM theorems for the fixed program |
| `Proofs/plain` | `eip-plain` | `Plain` | v5p's knowledge soundness, any circuit (the ML-DSA-87 benchmark's) |
| `Proofs/mldsa` | `eip-mldsa` | `Mldsa` | ML-DSA-87 verification as a v5p circuit |
| `Proofs/all` | `eip-formal` | `EipFormal`, `Test` | the build root: every package, the end statements at a deployment (`EipFormal/Statement.lean`, no proof), `EipFormal.theorems_hold` and its instance `EipFormal.Xmss.theorems_hold`; the runners |
| `tools/` | `eip-tools` | | the runners that evaluate the facts of the deployment against the Rust (`pi1-setup-diff`, `pi1-prover-diff`, `pi2-release-check`), on `Proofs/all` |

Proof packages depend as `leanpcs ← base ← pcs ← membership`, `pcs ← pi2 ← chain ← stock, verifier_circuit` and
`keccak_vm, pi2, verifier_circuit ← pi1`
(the ML-DSA-87 benchmark: `membership ← plain ← mldsa`).
Every package has `warningAsError = true` and `autoImplicit = false`, and the module style `module`, `public import`,
`@[expose] public section`. Every git dependency is pinned at one revision (Lean and Mathlib `v4.36.0`, CompPoly
`afb9b136`, ArkLib `608f550b`, VCVio `de1c84d6`, PolyFun `7f64d8b2`, Clean `b41c196b`, leanVM `179bd99f`) and
cloned once into `formal/.packages`. No `sorry`, no `native_decide`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`: each
proof package's library has a second root, `<Package>/Axioms.lean`, which checks every declaration of the package
(`#audit_axioms`), so the build below runs the audits. leanVM's `spec`, `security` and `lean-vm` are pinned at
`179bd99f` in `Spec/lakefile.toml`, `Security/lakefile.toml` and `Proofs/leanpcs/lakefile.toml`. Keep the three pins
equal.

## Build

On a Linux machine with 64 GB of RAM for 32 threads (with less memory, use fewer threads). Copying the repository there, leave out `.lake` and
`.packages`.

```sh
cd formal/Proofs/all
lake update && lake exe cache get          # once: clones every dependency into formal/.packages, Mathlib's cache
export LEAN_NUM_THREADS=32
systemd-run --scope -p MemoryMax=56G lake build \
  Spec Security Fast LeanPcs Base PcsUse KeccakVmProofs Membership Pi2 Chain Pi1 VerifierCircuit Stock \
  EipFormal Plain Mldsa Test
```

`Proofs/leanpcs` and `Proofs/stock` build the modules of `lean-vm` that they import, once. A module is rebuilt when
the public part of one it imports changes: an edit to a comment rebuilds its module alone; a new statement in a low
module (`Base.Facts`) rebuilds the modules above it. Build from `Proofs/all` only: Lake reads `packagesDir` of the
root package alone.

**Working from a prepared tree.** A tree where the commands above ran once serves as a seed for others on the same
machine: copy its `formal/.packages` by hard links (`cp -al`), and its packages' `.lake/build` directories
(`Spec/.lake`, `Security/.lake`, `Proofs/*/.lake`) by a real copy (`cp -a`, not `-l`: Lake rewrites
files in place); then bring the sources in by `rsync` (leaving out `.lake` and `.packages`) and build. Never
`lake update` or `lake clean` in a tree whose `.packages` is linked.

## Maintaining the proofs

**One package, one module, one file.** From `Proofs/all`: `lake build Membership` builds one package and what it
imports (any of `LeanPcs`, `Base`, `PcsUse`, `KeccakVmProofs`, `Membership`, `Pi2`, `Chain`, `Pi1`,
`VerifierCircuit`, `Stock`, `EipFormal`, `Plain`, `Mldsa`),
`lake build Membership.Claims.Tau` one module; `lake env lean ../membership/Membership/Claims/Tau.lean` elaborates one
file against its built imports, and takes options (`-DwarningAsError=false`).

**After a Lean or Mathlib bump.** The pins move together: `lean-toolchain` and every `lakefile.toml`'s revisions. Build
package by package in dependency order (`Spec`, `Security`, `Fast`, `LeanPcs`, then `Base`,
`PcsUse`, `KeccakVmProofs`, `Membership`, `Pi2`, `Chain`, `VerifierCircuit`, `Pi1`, `Stock`, `Plain`, `Mldsa`,
`EipFormal`, `Test`) and repair the first failing package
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
- No `maxHeartbeats` override but where listed, with why, in `tools/lint-allow.txt`, which lists none. A
  slow proof is split into lemmas, or a large definition is kept from unfolding (`attribute [local irreducible]`, an
  equation lemma), so that elaboration never unfolds it; `set_option diagnostics true` names what it unfolds.
- An option is set only where the build needs it, scoped by `in` to the declaration that needs it, with a `--` comment
  saying why: `exponentiation.threshold` where a bound's constants are powers of two past `2^256`, a linter where a
  loop of tactics runs alternatives that change nothing on some goals. `maxRecDepth` and `import all` only where
  `tools/lint-allow.txt` lists them, with why; options for the whole file only for the two linters below.
- Every theorem other modules use has a docstring saying what it states; every module starts with a header
  (`/-! # … -/`) saying what it proves and where its pieces are.
- One axiom audit a package: `<Package>/Axioms.lean` imports every module of the package, runs `#audit_axioms <Package>`
  (`LeanPcs.AxiomAudit`: each declaration of the package's modules depends on `propext`, `Classical.choice` and
  `Quot.sound` alone, read from the axioms Lean records for it, no proof walked) and pins, by `#guard_msgs in #print
  axioms`, the axioms of the end theorems "What is proved" lists. `EipFormal.Axioms` audits `EipFormal`, `Spec`,
  `Security` and `Fast`. No other `#print axioms`, except the runners' (`Test/Fast/`).
- One home for each fact: a computation the kernel checks once (`Membership.Claims.Tau`) is
  imported, not checked again. A lemma is stated once, in the lowest module its users import (a generic one in
  `Base.Facts`, one on the fields `K` and `E` in `LeanPcs.Field`, or in the namespaces
  `LeanVM.Parameters.K` and `LeanVM.Parameters.E` for dot notation), not copied.
- Spec's definitions are read through lemmas stated once, not unfolded at each use. A proof that needs a new fact of
  a Spec definition adds it next to the others.
- Kernel evaluations stay cheap: arithmetic in `K` goes through `Base.KernelMul.mulNat` (`Base.Field.KernelMul`: the
  computation written over a product taken as an argument, equal to the statement's at `(· * ·)`); the rewriting of
  deployed data before `decide +kernel` goes through a lemma stated for any argument, since the kernel re-evaluates
  closed terms it compares; a list read many times is read
  through a tree (`Base.Evm.checkNodesAt`).
- The linters stay on: `linter.unusedSimpArgs` and `linter.concreteInstances` everywhere; `linter.unusedSectionVars`
  off only in the files where `omit … in` would be needed more than three times (`set_option` at the top of the file,
  after a comment naming the unused variables). A masked layout (`LeanPcs.Zk.Masked.ZkLayout`) is a structure passed
  as an argument (`L`, implicit where the other arguments determine it), its facts classes on it
  (`[ZkLayoutFacts L]`), each declaration taking those it uses.
- No module imports all of Mathlib, only what it uses: each process of the build then loads about 1 s and 2.6 GB of
  imports, not 2 s and 4.2 GB.
- A module imports the modules it reads, not a package's root (`Base`, `PcsUse`, `Pi2`, `Chain`: only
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

`Proofs/all/Test/` holds the runners that check `Spec` against the Rust and the evaluated checks of "Hypotheses"
(the `Test` library; `lake build Test` and the executables by name, then `lake exe NAME` from `Proofs/all`). `tools/`
holds the runners of the deployment's facts (`lake exe NAME` from `tools`), and
`Proofs/verifier_circuit/tools/differential.py` compares the verifier circuit's builder with the Rust's. Each run's
result is below the table.

| Runner | Checks | Vectors |
|---|---|---|
| `lake exe eip-vectors` | `Spec.Frame` (`h40`, `pcsStatement`, `wellFormed`, `proofStart`, `statement`, `piopInput`, `blockProves`), leanPCS's SHAKE256-320, the elements' bytes, `Spec.Evm`'s word of an element, `FIELD_MUL` and Frobenius on it, `Spec.Chacha`'s words and KDF | checked in: `Test/EipVectors/Data.lean` (`crates/pcs_claim/tests/lean_eip_vectors.rs`, the EIP draft's test cases and more), `Test/Chacha/Data.lean` (`crates/membership/quotient/tests/lean_chacha_vectors.rs`); their `*_lean_is_current` tests fail when stale, `LEAN_WRITE=1` rewrites them |
| `lake exe evm-graph-diff FILE` | `Spec.Evm.run` of a deployed contract's graph = its bytecode's return on revm, on the honest proof, flipped bytes, random transcripts, the entry's failures | written on demand (`LEAN_EVM_GRAPH=FILE`): membership's (`crates/membership/evm/src/lean_evm.rs`, `cargo test --release -p evm -- --ignored write_lean_evm_graph`); π2's on a guest, `DIR/d8t.evm` and `DIR/s32.evm` (`LEANVM_GUEST=…/xmssN.guest LEAN_RELEASE_OUT=DIR cargo test --release -p leanvm_rec_2 --test lean_release_data -- --ignored`) |
| `lake exe pi2-differential xmss DIR` | on a real proof of the guest and on 8 changed inputs (one bit flipped in the message, the key, π1's first claim hash, `W`'s root, `Q`'s root, the first and the last value, and the input cut by one byte), in both folds: the bytecode's return on revm = `Spec.Evm.run` of the released contract (`Spec.Inner.Release.Class.contract`) = `verifyFrame` of π2's instance on π1 at the released roots (`Test.Pi2Release.deployed`, by `rfl` the end theorems' instance: `Test/Pi2ReleaseTerm.lean`), and only the real proof gives its statement | π2's files of `evm-graph-diff` on the guest |
| `lake exe membership-differential VECTORS [--prover] [--index] [--evm FILE]` | `Spec.Membership`: the reduction (`verify`) on random and honest streams, the PIOP contract's function (`verifyFrameAt`) on frames with broken headers, keys and lengths, whole proofs through leanPCS's verifier (honest and tampered), the index commitments and `peel` of the vectors' small circuits (`--index`: the deployed one's), ChaCha12's words, the honest prover's KDF key; `--prover`: its whole proof, transcript and three openings byte for byte (with `--full` vectors, the deployed circuit's too, its statement the witness's); `--evm FILE`: `verifyFrame` and `contract` (`Evm.run` of `Data.graph`) = the bytecode's return | written on demand: `cargo run --release -p quotient --example v5z_statement_vectors -- VECTORS [--index] [--full]`; `FILE` as for `evm-graph-diff` |
| `lake exe membership-data-check` | the deployed circuit (`membership 22`) built in Lean: its rows used, its padded wiring's digest, the pole condition (`peel`), its index commitment by leanPCS's Lean prover = `Spec/Membership/Data/{Circuit,Index}.lean` (`membershipIndexCheck ()`: `Security.Contracts.MembershipIndexIsDeployed` decided, the hypothesis `index`) | checked in, generated by `crates/membership/quotient/tests/lean_data.rs` (also `Data/Layout.lean`, the pruned layouts' lanes, checked by `decide`) and `crates/membership/evm/src/lean5.rs` (`Data/Graph.lean`, the contract's graph); `membership_lean_data_is_current` and `graph_lean_is_current` fail when stale |
| `lake exe pi2-circuit-diff graph G C… \| sponge C… \| pad P` | `Spec.Pi2.Compile`: the compiler's circuit of the recording `G` at each width = the Rust's, line for line (regions, blocks, ports, calls, `σ`'s hash, the digest); D8t's and S32's sponges; `pad_counts` | checked in: `Test/Pi1Vectors/Xmss/{pi1.graph,pi1_d8t.circuit,pi1_s32.circuit}` (π1's recorded verifier and its two circuits); others written on demand: `LEAN_CIRCUIT_OUT=DIR cargo test --release -p leanvm_rec_2 --test lean_d8_circuit -- --ignored` (the sponges) and `--test lean_pad_counts` |
| `lake exe pi1-graph-diff GRAPH RUN [xmss]` | `Spec.Inner.graph Spec.Inner.fixedRoot`, π1's verifier recorded in Lean at the deployed fixed root, = the Rust's recording node for node (the zero checks, the claims' words, the stream's length, the name), `Spec.Inner.ivAt` = the Rust's IV, and the graph's run on an honest stream = the Rust's three claims | checked in: `Test/Pi1Vectors/Xmss/{pi1.graph,pi1.run}`, and `Spec/Inner/Data/Xmss.lean` (π1's layout, the range's bytes and the circuit digest), written by `crates/leanvm/rec_2/tests/lean_pi1_data.rs` on the guest of 8 signatures at rate 1/2 |
| `lake exe pi1-witness-check [xmss] [--points] [D8t\|S32]` | `Chain.Eval.witnessCheckAt` on π1's recorded verifier and IV at the deployed fixed root, both folds (the hypothesis `witness`), and in D8t on the graph with one node that reads a later node, where it must be false; `--points`: at five other roots | checked in: `Spec/Inner/Data/Xmss.lean` |
| `python3 Proofs/verifier_circuit/tools/differential.py [--class DIR]… [--capacity DIR LOG]… [--replay] [--guest DIR GUEST]…` | `Spec.VerifierCircuit.Universal.circuit`, the verifier circuit's builder, against the Rust's, the counts and the ordered wiring byte for byte, at a small class, at each class `DIR` and at the range of the capacity `LOG` with the program of `DIR`. `--replay` (a fixture) and `--guest` (a stock proof of the prepared guest at the class `DIR`): the witness of `Universal.run`, the proof bytes and the claim of `serialize` and `Circuit.Satisfied` equal the Rust's, and seven cases that the circuit rejects (one flipped byte in a sumcheck message, a Merkle sibling, a leaf row, the grind nonce and the final polynomial, each of which the stock verifier rejects; the honest proof in the range of another height class, which the stock verifier accepts; a wrong public input) give the Rust's witness and the Rust's verdicts of the reader and of `Statement.satisfied`, and no case passes both | written on demand by `LEANVM_GUEST=…/xmssN.guest LEAN_PI1_OUT=DIR cargo test --release -p leanvm_rec_2 --test lean_pi1_data -- --ignored --exact class`, on the prepared guests of 8, 128 and 400 signatures |
| `lake exe pi1-setup-diff capacity DIR… \| sample DIR` (from `tools`) | with `capacity`, it evaluates the facts of `EipFormal.Pi1Facts` and of `EipFormal.Facts` but π2's release at the deployment (`Test.Capacity`). The capacity is admitted, the class of each directory's guest is in the range of the capacity, the range's bytes are the deployment's, the Lean circuit of the range is well formed, Keccak-256 of its `Spec.Pi1.serialized` is the deployment's digest, the program's IV is the release's, the bytecode is the words of its decoded program (`Spec.Inner.programOf`, `bytecodeWords`), π1's IV is the deployment's, and `Spec.Pi1.Setup.new` at the deployed root gives the deployed layout and IV and the words of `F` whose leanPCS commitment is that root. One changed bit of the serialized circuit, one changed word of the bytecode, one changed bit of F's words and one changed bit of the range's bytes each fail. With `sample`, `Spec.Pi1.Setup.new` against the Rust's on a sample circuit (the layout, the IV, F's root) | `capacity` as for `differential.py`; `sample` written on demand by `LEAN_SETUP_OUT=DIR cargo test --release -p leanvm_rec_1 --test circuit -- --ignored --exact lean_setup_vector`, and with two tables of `B` by `LEAN_SETUP_TWO_TABLES_OUT=DIR … --exact lean_setup_vector_of_two_tables` |
| `lake exe pi1-prover-diff DIR` (from `tools`) | `Spec.Pi1.Prover.prove`, π1's prover, against the Rust's byte for byte on the sample circuit of π1's tests (the stream and the three openings), at the setup of `Spec.Pi1.Setup.new` | written on demand by `LEAN_PROVER_OUT=DIR cargo test --release -p leanvm_rec_1 --test circuit -- --ignored --exact lean_prover_vector` |
| `lake exe pi2-release-check [xmss \| print xmss]` (from `tools`) | π2's instance on π1 at the released roots in both folds, with the facts of `ModelIsDeployed` that data decides (σ's root, which a root with one changed bit fails, the fold, no inner call, three hashed claims) and the two facts the contract's replay takes (the verifier view, the seed prefix); `print xmss`: writes the module of the deployment's views | checked in: `Spec/Inner/Release/Xmss.lean` (`crates/leanvm/rec_2/tests/lean_release_data.rs`), `Spec/Inner/View/Xmss.lean` (`pi2-release-check print xmss`) |
| `lake exe pi2-prover-diff FILE…` | `Spec.Pi2.proveWitnessWith`, π2's honest prover, against the Rust's byte for byte on the example vectors (the compiler's example circuit at `2^10` and `2^11` positions: the layout, the setup's root, the IV, the stream, the claims and openings) | checked in: `Test/Pi2ProverVectors/example.txt` (`crates/leanvm/rec_2/tests/lean_pi2_prover.rs`: `lean_pi2_prover_vectors`) |
| `lake exe mldsa-soundness-check`, `mldsa-circuit-check`, `mldsa-wire-check`, `mldsa-fips204-diff`, `plain-differential VECTORS` | ML-DSA-87 and v5p: "ML-DSA-87 and v5p" below | checked in, generated by `crates/mldsa/circuit/tests/{lean_circuit_dump,lean_fips204_vectors}.rs` (`mldsa_circuit_data_is_current`, `mldsa_fips204_lean_is_current` fail when stale); `VECTORS`: `cargo run --release -p quotient --example v5z_statement_vectors -- VECTORS --plain` |

**Compiled with the fast forms.** The statement is compiled as written: `K`'s product bit by bit, the Keccak round as
loops, the prover's maps one entry at a time. Every runner imports a module of `Test/Fast/` that compiles the
statement's definitions again (`fast_copy_modules`, leanVM's `Fast.Copy`): each copy has the
definition's value, the kernel checks the equation, and a `@[csimp]` lemma compiles the definition as the copy. Under
them, proved forms: `K`'s product by integer products of words with holes, three by Karatsuba on halves
(`Test/Fast/KMul.lean`, against the statement's loop on naturals with `xor` for the sum: a product of words with holes
holds, at its class's bits, the parities of nibble digits that never carry), `E`'s by Karatsuba and with a factor in `K`
by three (`Test/Fast/Field.lean`, from `K`'s product distributing over `xor` and commuting), Keccak's
(leanVM's `Fast.Keccak`), and the prover's long loops by tasks, each proved equal to its loop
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
beyond the compiler; no `@[extern]`, `implemented_by` or `native_decide`. These proofs use no Mathlib, and the checks
`pi1-witness-check` and `eip-check-wiring` evaluate are defined apart from their proofs (`Pi2.Eval`, `Chain.Eval`,
`Membership.Completeness.Wiring`; `membership-differential`'s witness decoding, `Membership.F0.Circ.Defs`), so a runner
compiles only `Spec`, leanVM's `Fast`, `Test/`, those modules and, for `membership-data-check` and
`mldsa-soundness-check`, `Security.Contracts` with what it imports (`Security` imports no Mathlib; `Test/Fast/Contracts.lean`
copies it with the fast forms): no other proof module and no Mathlib. The statement's costly constants (membership's
deployed index, its words and its circuit's padded wiring, π1's recorded verifier) are functions of `()` or of the root: a compiled constant is evaluated, by the statement's code, when a program that imports it starts. The runners
compute them with the fast copies, once, when first used.

**Results** (the commit's build; the Rust's vectors written by `--locked` builds; on an AMD EPYC 9355P, 32 cores, at
most two runners at a time; the time to start (until `main`), the wall time and the peak memory). The rows of
`evm-graph-diff` on π2, `pi2-differential`, `pi1-graph-diff`, `pi1-witness-check`, `pi2-circuit-diff graph` on π1,
`pi2-prover-diff`, `differential.py`, `pi1-setup-diff`, `pi1-prover-diff` and `pi2-release-check` are on an Intel
Core i9-13900K, their start not measured:

| Runner | Result | Start | Time | Memory |
|---|---|---|---|---|
| `eip-vectors` | 94 of 94 checks pass | 0.2 s | 0.03 s | 9 MB |
| `evm-graph-diff` (membership) | 38 cases agree (membership's graph of 441 nodes) | 0.1 s | 0.1 s | 15 MB |
| `evm-graph-diff` (π2, both folds on the guests of 8, 128 and 400 signatures) | 9 of 9 cases agree in each file (D8t 1,284 nodes, S32 2,422 nodes) | | under 0.1 s | 15 MB |
| `pi2-differential xmss DIR` on the guests of 8, 128 and 400 signatures | 18 of 18 cases on each guest: the real proof gives its statement, 6 changed inputs give another statement and 2 a revert, on revm, `Evm.run` and `verifyFrame` alike | | 47 s each | 2.5 GB |
| `membership-differential VECTORS --prover --index --evm FILE` | 563 cases in 8 groups agree, 0 disagree | 0.2 s | 39 s | 4.1 GB |
| `membership-differential FULL --prover --index` (`--full` vectors: the deployed circuit's honest proof too) | 545 cases in 7 groups agree, 0 disagree; the 4 honest proofs of the group `Q` (the honest prover's cases) byte for byte, the deployed circuit's included | 0.2 s | 14 min | 23 GB |
| `membership-data-check` | the circuit (`3,899,810` rows used; peel: `4,194,312` terms resolved) and the index commitment agree | 0.4 s | 25 s | 2.9 GB |
| `eip-check-wiring` | `wiringCheck: true` | 0.2 s | 58 s | 5.1 GB |
| `pi1-graph-diff Test/Pi1Vectors/Xmss/pi1.graph Test/Pi1Vectors/Xmss/pi1.run` | 7 of 7 checks pass: 44,485 nodes, 3 claims, a stream of 3,080 bytes | | 2.9 s | 73 MB |
| `pi2-circuit-diff graph` on π1's recording (`Test/Pi1Vectors/Xmss`) | D8t and S32 equal the Rust's (176 and 532 lines) | | 88 s | 2.4 GB |
| `pi1-witness-check xmss` | `witnessCheck` true for D8t and S32 (two tasks); false in D8t when one node reads a later node (a third task) | | 130 s | 3.5 GB |
| `pi1-witness-check --points` | `witnessCheck` true at the five other roots, each in the two folds (10 of 10; load 8 to 16) | | 219 s | 10.7 GB |
| `pi2-circuit-diff sponge`, `pad` | the sixteen sponges (SHAKE256 at 32, 135, 136, 137 and 288 bytes; the chain at 135, 136 and 272; both widths) equal; 202 of 202 cases | 0.7 s | 4.7 s, 20 s | 252 MB |
| `pi2-prover-diff Test/Pi2ProverVectors/example.txt` | all checks pass (3 cases) | | 22 s | 80 MB |
| `differential.py --class` (8, 128 and 400 signatures) | the counts and the wiring equal at each class | | Lean 28 to 38 s a class | 1.2 GB |
| `differential.py --replay --guest` at 8 signatures | the honest replay and 7 rejected cases agree | | Rust 2 s, Lean 336 s | 1.4 GB |
| `differential.py --guest` at 128 and 400 signatures (on demand) | the honest replay and 7 rejected cases agree at each class | | Rust 3 s and 6 s, Lean 376 s and 343 s | 1.7 GB |
| `pi1-setup-diff capacity` (the guests of 8, 128 and 400 signatures) | 20 of 20 checks pass, among them a serialized circuit, words of F and the range's bytes with one changed bit, which fail; the circuit has 10,292 Keccak-f calls | | 303 s | 1.7 GB |
| `pi1-setup-diff sample` | 4 of 4 checks pass on each sample (one and two tables of `B`); with one changed layout word the layout check fails | | 1.7 s, 36 s | 72 MB, 285 MB |
| `pi1-prover-diff` (the sample) | the stream (2,192 bytes) and the three openings equal | | 399 s | 0.86 GB |
| `pi2-release-check` | every fact holds in both folds (7 of 7 each), with the views, and a root of σ with one changed bit fails | | 221 s | 2.8 GB |

A runner starts in under a second: the statement's costly constants are functions (above).

The Rust side: the `*_lean_is_current` checks (`lean_data`, `lean_chacha_vectors`, `lean5`, `lean_eip_vectors`,
`lean_circuit_dump`, `lean_fips204_vectors`) fail when the checked-in vectors are stale. `check-all.sh vectors`
compares π1's checked-in data (`Spec/Inner/Data/Xmss.lean`, `Spec/Inner/Release/Xmss.lean`, `Test/Pi1Vectors/Xmss`)
with a fresh write of the Rust.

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

`completeness_holds : wiringCheck = true → Security.Membership.Completeness`: the honest frame, made with
uniform coins by the deployed prover of a statement it has a witness for, is rejected, or none is made, with probability
at most `completenessBound Q` (159.0 bits). Every call of the game is charged: the adversary's `Q` and `2^33` more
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
(`Security.Membership`, for well-formed statements, `WellFormed`: a 32-byte key with no `piop_key`, as the
deployed contract requires; the one-proof first step is the pre-proof one with no call before the choice,
`realClose_of_pre`): the simulator (`simulator`, `Compose/End/Ideal.lean`) answers every call of `π`, `π⁻¹` in leanPCS's
two-oracle random-oracle model and makes a proof from the statement alone (`fakeProof`: `W` and `T` Merkle-lazy on
leanPCS's simulator's tables, the revealed values of columns with no cell and fresh padding words, `blankColumns`, the
openings at the verifier's points and values). The chain, its errors summing to at most `zkBound` (`zkPreBound`):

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

## The chain: π2's soundness and completeness on π1 (`Proofs/pi2`, `Proofs/chain`)

**Soundness** (`Chain.Main`, `Chain.End`): per fold, π2's soundness on π1's recorded verifier
(`Chain.Target.pi2Sound_of_checks`: the games' bounds `Needs`, proved, and π2's algebra at the compiled circuits,
`algebra_holds`, from `Checks`), then the outer reduction to π1's recorded check and the `h40` term (`Chain.Reduce`,
`Chain.Outer`). `Checks` comes from `setupCheck` at every fixed root, which `witnessUniform` and `witness` give. π1's
recorded reading at Keccak-f[1600] is a value (`EipFormal.recordedPure`, from `deployed`).

| Module | Contents |
|---|---|
| `Pi2.Piop` | π2's PIOP at the polynomial level, both folds: the linear copy argument with virtual pushes, the rounds' bad sets |
| `Pi2.Circuit` | the compiler's circuit computes the recorded graph (`acceptsCheck`), the layout's checks, the ports' limbs |
| `Pi2.Eval`, `Chain.Eval` | the definitions of the evaluated checks (`acceptsCheck`, `layoutCheck`, `planCheck`, `witnessCheckAt`), without proofs |
| `Pi2.Sound`, `Chain.Sound` | the traced experiment, the chain's bad answers, leanPCS's extraction of the openings, `algebra_holds` |
| `Pi2.Contract` | π2's verifier replayed against a contract's recorded graph |
| `Chain.Target`, `Chain.Trace`, `Chain.Bridge` | π2 on a recorded graph, and π1's deployment as such a target (`Graphed`, `outerSound_of_target`) |
| `Chain.Reduce`, `Chain.Outer`, `Chain.Compose`, `Chain.End` | the outer reduction (`outerReduction_of`), the events on one probability tree (`splitEvent`) and the end theorems at one fold (`Chain.Hypotheses`) |

**Completeness** (`Chain.Complete`): `Chain.Hypotheses.completeness`, one proof for both folds, from `witness`,
`witnessUniform` and `Chain.Complete.Pi1Honest` (`EipFormal.pi1Honest`, from `deployed`), the honest
runs of π1 and of the stock prover at Keccak-f[1600] failing left as free terms: π2's honest prover in Lean
(`Spec.Pi2.proveWith`, byte-equal to the Rust's on the example circuit: `pi2-prover-diff`), its witness from the
plan (`Pi2.Complete.witnessFacts`), the fold's algebra, the openings' refusals, the chain's degenerate challenges and
the stops that never happen, each charged on the honest run's `2^35` calls (`Chain.Complete.Needs.*`).

## ML-DSA-87 and v5p (`Proofs/plain`, `Proofs/mldsa`)

Not among the EIP draft's benchmarks and not part of `EipFormal.theorems_hold`: ML-DSA-87 verification (FIPS 204) as a circuit of
membership's gate over `K`, proven by **v5p**, membership's v5z without zero knowledge, on v5g's chain (the label
`quotient-v5p-plain ‖ IV ‖ resolved claim`, `t` and `r` of one wide step; `docs/mldsa.md`). Each package
audits its axioms (`Plain/Axioms.lean`, `Mldsa/Axioms.lean`: `[propext, Classical.choice, Quot.sound]`).
`Spec.Plain` instantiates membership's one verifier (`Spec.Membership.claimsAtWith`, `reduceBy`,
`verifyBy`, `verifyFrameBy`, as the Rust's one `reduce_with`); v5p's soundness proof applies membership's chain bad
events (at its chain kit, `Membership.Soundness.ChainKit`), F1's bad sets and state argument
(`Membership.Soundness.bad₁Of` … `state₁_of_accepts`) and the bound's arithmetic, and adapts the rest (the traced
experiment, the claims at `2^22` rows) from membership's.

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
`Mldsa.Run.Main`); and FIPS 204's `verifyMu` (`Spec.Mldsa.Fips204`) from the parts
(`Mldsa.Fips.verifyMu_of_circuit`).

**Evaluated** (`lake exe mldsa-soundness-check`, the AMD EPYC 9355P, 59 s, 4.8 GB): `pkKeyCheck` (OpenSSL's public
key, `Spec.Mldsa.Circuit.Data.pkHex`, generated from the vector file: its `2,592` bytes and its expanded key) 18
ms, `deployedKeyBoundCheck` 0 ms, `deployedOkCheck` (the builder's value-free assertions, `build`'s flag) 0.2 s,
`deployedWireCheck` (a cycle certificate of the wiring) 3.0 s, `permCheck` 0.6 s, `poleCheck` 2.1 s,
`deployedIndexCheck` (`Security.MldsaIndex`: leanPCS's commitment with Keccak-f[1600] of `plainIndexWords σ`,
`2^24` words, by the Lean's prover, is `Spec/Mldsa/Circuit/Index.lean`'s, which
`crates/mldsa/circuit/tests/lean_circuit_dump.rs` writes from the Rust's `circuit::setup`) 47.9 s: all true. The `ok`
flag is what the gadgets' specifications take (the Rust's static checks: the `2^62` bounds, the lengths); the theorems
are for the deployed key.

**Runners**: `mldsa-fips204-diff` (`Spec.Mldsa.Fips204` against the Rust and OpenSSL: 361 cases; and sigEncode
inverting sigDecode on OpenSSL's signatures and the Rust's edited ones that decode, 27 cases), `mldsa-circuit-check`
(the Lean circuit = the Rust's by digest, the pole condition: 22 s, 1.8 GB), `mldsa-wire-check` (3 s),
`plain-differential` (`Spec.Plain` against `verify_with(Variant::Plain, …)`: 58 cases), and
`mldsa-soundness-check` above (with a control wiring that passes `permCheck` and fails `poleCheck`).

**Not covered**: that the `μ` is a consumer's: the frame carries only `h40("mldsa87-msg", μ)`, so from the extracted
`μ` to the one a consumer computed rests on SHAKE256-320's collision resistance at the fixed Keccak-f[1600], which no
theorem bounds; the plain contract (`evm::v5z::contract_with(Variant::Plain, …)`) against its function
`Spec.Mldsa.verifyFrame` (tested against the Rust verifier: a real proof's every input bit at `2^17` rows,
random and degenerate inputs at every size to `2^23`, the honest frame at `2^22`; membership's contract is proved to be
its verifier); every key (the `ok` flag is evaluated at the deployed key, not
proved for all); the random-permutation model and Fiat–Shamir, as for membership.
