<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# formal/: Lean 4 statements and proofs of the deployed protocols

**Status: port in progress** (since 2026-12-23). `formal/` is being rewritten to state and prove the deployed
protocols on leanPCS: membership v5d, π1-rec4, π2v10 in its two folds (D8t's fold values, S32's block fold) and the
recursion, each PCS claim opened by leanPCS, each proof a proof frame of the EIP draft. The Lean states the Rust of the
same commit (the differential tests check it). The previous tree, on the previous PCS, is in git
(`b928045d:formal/legacy`); files ported from it say so in their headers.

## Layout

The layout is leanVM's `formal/`: definitions transcribed from the Rust in `Spec/`, games and end statements in
`Security/`, proofs in `Proofs/`, one Lake package each. Dependencies point one way: Spec ← Security ← Proofs. leanPCS's
own statements and proofs are vendored from leanVM `3f48028f` ([`VENDORED.md`](VENDORED.md)).

| Directory | Lake package | Library | Contents |
|---|---|---|---|
| `Spec/` | `spec` | `Spec` | computable definitions, Lean core and `Std` only: leanVM's (vendored: fields, Keccak, leanPCS's verifier and prover) and this repository's: `Spec.Bytes`, `Spec.Frame.*` (`h40`, `pcsStatement`, the proof frame), `Spec.Chacha`, `Spec.Evm.*` (recorded graphs, `run`), `Spec.Membership.*`, `Spec.KeccakVm.*`, `Spec.Pi1.*`, `Spec.Pi2.*`, `Spec.Recursion` |
| `Security/` | `security` | `Security` | the random-permutation model and leanPCS's statements (vendored), and `Security.{Frame,Membership,Pi1,Recursion,Contracts,EipTheorems}` |
| `Proofs/common`, `fast`, `lean_vm` | `common`, `fast`, `lean-vm` | `Common`, `Fast`, `LeanVM` | vendored: leanPCS's proofs, `LeanPcs.theorems_hold` |
| `Proofs/base` | `eip-base` | `Base` | generic lemmas the proofs share |
| `Proofs/pcs` | `eip-pcs` | `PcsUse` | leanPCS as the protocols use it (extraction, several openings, the frame, zero knowledge on masked layouts) |
| `Proofs/keccak_vm` | `eip-keccak-vm` | `KeccakVmProofs` | the Keccak VM's arithmetization |
| `Proofs/membership` | `eip-membership` | `Membership` | membership v5d |
| `Proofs/pi1` | `eip-pi1` | `Pi1` | π1-rec4 |
| `Proofs/pi2` | `eip-pi2` | `Pi2` | π2v10, both folds |
| `Proofs/recursion` | `eip-recursion` | `Recursion` | the recursion's end theorems |
| `Proofs/all` | `eip-formal` | `EipFormal` | the build root: every package; the end theorem `Security.EipTheorems` (to come) |

Proof packages depend as `base ← pcs ← membership`, `base ← keccak_vm ← pi1 ← pi2 ← recursion`, `pcs ← pi1`. Every
package has `warningAsError = true` and `autoImplicit = false`, and the module style of leanVM's files (`module`,
`public import`, `@[expose] public section`). Every git dependency is pinned at leanVM `3f48028f`'s revision (Lean and
Mathlib `v4.36.0`, CompPoly `afb9b136`, ArkLib `608f550b`, VCVio `de1c84d6`, PolyFun `7f64d8b2`, Clean `b41c196b`) and
cloned once into `formal/.packages`.

**Stubs.** The names of `Spec` and `Security` are fixed; what is not yet transcribed is a placeholder marked
`STUB(WP-…)`: an `opaque` constant (which no proof can unfold) or a placeholder body, with the work package that fills
it. No `sorry`, no `native_decide`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

The stubs left in `Spec`: `Spec.Pi2.setupWords` and `Spec.Pi2.proveWith`
(`Spec/Pi2/Prover.lean`, WP-RC: `σ`'s interpolation and π2's prover), `Spec.Pi2.pi1StreamOf` (`Spec/Pi2/Prover.lean`,
WP-R: where π2's witness holds π1's stream, `circuit::plan`).

## Build

On a Linux machine with at least 48 GB of RAM. Copying the repository there, leave out `.lake` and `.packages`.

```sh
cd formal/Proofs/all
lake update && lake exe cache get          # once: clones every dependency into formal/.packages, Mathlib's cache
export LEAN_NUM_THREADS=16
systemd-run --scope -p MemoryMax=48G lake build \
  Spec Security Fast Common LeanVM Base PcsUse KeccakVmProofs Membership Pi1 Pi2 Recursion EipFormal Test
```

`lake build LeanVM` alone builds the vendored closure and checks `LeanPcs.theorems_hold`'s axioms (10,075 jobs from
scratch, Mathlib from its cache); the whole list is 10,204 jobs. Build from `Proofs/all` only: Lake reads `packagesDir`
of the root package alone.

**Working from a prepared tree.** A tree where the commands above ran once serves as a seed for others on the same
machine: copy its `formal/.packages` by hard links (`cp -al`), and its packages' `.lake/build` directories
(`Spec/.lake`, `Security/.lake`, `Proofs/{common,fast,lean_vm}/.lake`) by a real copy (`cp -a`, not `-l`: Lake rewrites
files in place); then bring the sources in by `rsync` (leaving out `.lake` and `.packages`) and build. Never
`lake update` or `lake clean` in a tree whose `.packages` is linked.

## Differential runners

`Proofs/all/Test/` holds runners that check `Spec` against the Rust (the `Test` library, `lake build Test`):

| Runner | Checks | Vectors |
|---|---|---|
| `lake exe eip-vectors` | `Spec.Frame` (`h40`, `pcsStatement`, `wellFormed`, `proofStart`, `statement`, `piopInput`, `blockProves`), leanPCS's SHAKE256-320 and out-of-domain point, the elements' bytes, `Spec.Evm`'s word of an element, `FIELD_MUL` and Frobenius on it, `Spec.Chacha`'s words and KDF | checked in: `Test/EipVectors/Data.lean` (`crates/pcs_claim/tests/lean_eip_vectors.rs`, the EIP draft's test cases and more), `Test/Chacha/Data.lean` (`crates/membership/quotient/tests/lean_chacha_vectors.rs`); their `*_lean_is_current` tests fail when stale, `LEAN_WRITE=1` rewrites them |
| `lake exe evm-graph-diff FILE` | `Spec.Evm.run` of a deployed contract's graph = its bytecode's return on revm, on the honest proof, flipped bytes, random transcripts, the entry's failures | written on demand (`LEAN_EVM_GRAPH=FILE`): membership's (`crates/membership/evm/src/lean_evm.rs`, `cargo test --release -p evm -- --ignored write_lean_evm_graph`), π2's (`crates/leanvm/rec/tests/lean_evm_graph.rs`, `PI2_ROWS=32` for S32) |
| `lake exe membership-differential VECTORS [--prover] [--index] [--evm FILE]` | `Spec.Membership`: the reduction (`verify`) on random and honest streams, the PIOP contract's function (`verifyFrameAt`) on frames with broken headers, keys and lengths, whole proofs through leanPCS's verifier (honest and tampered), the index commitments and `peel` of the vectors' small circuits (`--index`: the deployed one's), ChaCha12's words, the honest prover's KDF key; `--prover`: its whole proof, transcript and three openings byte for byte; `--evm FILE`: `verifyFrame` and `contract` (`Evm.run` of `Data.graph`) = the bytecode's return | written on demand: `cargo run --release -p quotient --example v5z_statement_vectors -- VECTORS [--index]`; `FILE` as for `evm-graph-diff` |
| `lake exe membership-data-check` | the deployed circuit (`membership 22`) built in Lean: its rows used, its padded wiring's digest, the pole condition (`peel`), its index commitment by leanPCS's Lean prover = `Spec/Membership/Data/{Circuit,Index}.lean` (about 4 min) | checked in, generated by `crates/membership/quotient/tests/lean_data.rs` (also `Data/Layout.lean`, the pruned layouts' lanes, checked by `decide`) and `crates/membership/evm/src/lean5.rs` (`Data/Graph.lean`, the contract's graph); `membership_lean_data_is_current` and `graph_lean_is_current` fail when stale |
| `lake exe pi1-differential VECTORS TABLES BLOCK` | `Spec.Pi1`: π1-rec4's verifier (`reduce`) on random, accepting, mutated and the committed real proofs (contract IV, errors, every challenge, the values required zero, verdict, claims; the real proofs' leanPCS claims byte for byte), `record`'s graph run on each vector = `verify`, the Keccak-f block's terminals, the Keccak VM's tables, `record` at the reference and benchmark shapes = `Data/Graph.lean`, `Data/Graph8.lean` node for node | written on demand: `KECCAK_VECTORS_OUT=VECTORS cargo test --release -p leanvm_univariate --test lean_keccak_vectors -- --ignored`; `TABLES`, `BLOCK`: the output of `cargo test --release -p leanvm_statement --test lean_keccak_tables` and `--test lean_keccak_block` (`-- --nocapture`); the graphs checked in (`crates/leanvm/rec/tests/lean_graph_keccak.rs`, `keccak_graph_lean_is_current`) |
| `lake exe pi1-prover-diff DUMP [trace\|flock\|c2\|batch\|full …]` | `Spec.Pi1.proveWith`, π1-rec4's honest prover, against the Rust's on a real trace, byte for byte: the program decoded from the stacked bytecode, the placed tables and final counts, `q_flock`, `C1`'s and the setup's words and commitments (`trace`); Flock's messages, point and slices (`flock`); the heap, `C2`'s words and commitment, the values at `t` (`c2`); the combined claims, the batching sumcheck and the three openings (`batch`); `full`: the whole proof (stream, claims, openings) from the witness (at 8 signatures: 8,720 bytes, about 25 min, 4.5 GB) | written on demand: `LEANVM_TRACE=<trace> LEAN_PI1_OUT=DUMP cargo test --release -p leanvm_univariate --test lean_pi1_prover -- --ignored` (it checks its own proof is `prove`'s; at 8 signatures the stream is `keccak8_rec4.txt`'s) |
| `lake exe pi2-differential Test/Pi2Vectors/*.txt` | `Spec.Pi2`: on π2's real proofs (both folds, 8 and 128 signatures, and a claim encoded by the contract) the circuit's digest, the IV, the encoded claims, the statement `verifyFrame` returns, the deployed contract's graph (`contract`) returning it too, and no statement on a cut or flipped transcript | checked in (`crates/leanvm/rec/tests/lean_statement_keccak.rs`, which also writes `Spec/Pi2/Data/*`: `pi2_data_lean_is_current`, `pi2_vectors_lean_is_current`; and `lean_evm_graph.rs`, `pi2_graph_lean_is_current`, the contracts' graphs) |
| `lake exe pi2-circuit-diff graph G C… \| sponge C… \| pad P \| deployed` | `Spec.Pi2.Compile`: the compiler's circuit of π1's recording `G` at each width = the Rust's, line for line (regions, blocks, ports, calls, `σ`'s hash, the digest); D8t's and S32's sponges; `pad_counts`; `deployed`: `Spec.Recursion.deploymentsAgree`, the circuit `Spec.Pi2.compile` makes of `Spec.Pi1.Data.graph` (and `graph8`) = the generated instances' (`Spec.Pi2.Data`), with their encoded claims, and π1's contract IVs = `Spec.Pi1.contractIv` | written on demand: `LEAN_CIRCUIT_OUT=DIR cargo test --release -p leanvm_rec --test lean_circuit_keccak -- --ignored` (and `--test lean_d8_circuit -- --ignored`, `--test lean_pad_counts`) |
| `lake exe pi2-circuit-check [LABEL…]` | `Pi2.Circuit.circuitCheck`, the evaluated hypothesis of `Pi2.Circuit.{placements_sound, keccak8_sound, keccak32_sound}`, on the four deployed circuits (D8t and S32, 8 and 128 signatures): the flow of the compiler's run (`Pi2.Circuit.Flow.ok`: every placement reached by `σ` from its value's producer) and every Keccak-f instance of the run (`d8InstOk`, `s32InstOk`) | none: it runs the compiler (`Spec.Pi2.compileLayout`) on `Spec.Pi1.Data.graph`, `graph8` |

## Membership v5d: knowledge soundness (`Proofs/membership`)

**`Membership.Soundness.knowledgeSoundness_holds : Security.Membership.KnowledgeSoundness membershipExtractor`**, with
no hypothesis, at `ksBound Q = (Q+2^33)/2^126 + (Q+2^33)²/2^255 + 3·extractionBound(Q+2^33)` (about 126 bits as
`Q/ε`): from `knowledgeSoundness_of_needs` and `needs_holds : Needs LeanPcs.pcsExtractor` (`frame_le`, `pcs_le`,
`chain_le`, on `PcsUse`). Its parts:

| Module | What it proves |
|---|---|
| `Membership.F1.*` | the reduction's algebra on the half domain, generic in `K ⊂ E`: the linear copy argument (`linearCopyResidues`), the merge by `Y³ ∉ K` (`mergeY3`), the errors forced to zero by peeling under (P5z) (`errorsZero`), the identity on `T'`, the conic witness claim (`wRead_conic`), the rounds' bad sets (`card_state₂_le`, `card_state₄_le`, `card_state₆_le`: `E1`, `D2`, `2 \|E\|`), the half domain on a Cantor basis (`Params.ofCantor5`) |
| `Membership.F0.*` | the deployed circuit (`Spec.Membership.membership 22`): `beta` a Cantor basis (`isCantorBasis`, kernel evaluation), the labels (`label_eq_cellLabel`), the padded wiring (`idx_sigma`; `paddedSigma_agree`, the Rust's splice equal to the wiring of the padded rows, by reasoning on the loop), the instance `deployedParams`, its pole condition by the circuit's structure (`p5z_deployed`), cells satisfying it spelling a witness of the statement (`relation_of_sat`, Keccak-256 bit by bit) |
| `Membership.Claims.*` | the three claims of `Spec.Membership.claimsAt` holding of `W`, the index's committed words and `T` only if F1's verifier accepts their polynomials (`accepts_of_claims`), `W` and `T` read as F1's messages (`readW`, `readT`), the committed index as F1's (`index`, the additive transform `coefficients` inverted), `Y³ ∉ K` |
| `Membership.Soundness.*` | the experiment traced (`experiment_eq`: the verifier's challenges and reads returned, its verdict a function of them), the extractor (leanPCS's at `W`'s commitment, decoded), the three events (`FrameMismatch`, `PcsBreak`, `ChainHit` at F1's bad sets) and `Needs`, their bounds `ksBound`'s three terms; off them the extractor finds a witness (`extracts_of`); `knowledgeSoundness_of_needs`; a claim's bytes decode to the claim (`decodeClaim_claimBytes`) |

**`Needs`**, each field on `experimentT` for an adversary of at most `Q < 2^126` calls (above it `ksBound Q ≥ 1`):
`frame` (an accepted frame whose openings are of other claims than the PIOP's: an `h40` collision over `π`;
`FrameBound`), `pcs` (an accepted frame of the PIOP's claims that do not hold of the words leanPCS's extractor reads at
`W` and `T`, or of the index's committed words; `PcsBound`), `chain` (for bad sets of at most `2^27` challenges each,
the third challenge's split into the conic's `t` and the wiring's `r`, chosen from the words extracted at the roots
absorbed before them: an accepted frame whose challenges fall in them; `ChainBad`, `ChainWords`, `ChainBound`).

## Membership v5d: completeness (`Proofs/membership`, `Membership.Completeness`)

`Membership.Completeness.completeness_holds : wiringCheck = true → Security.Membership.Completeness`: the honest frame,
made with uniform coins by the deployed prover of a statement it has a witness for, is rejected, or none is made, with
probability at most `completenessBound Q = (Q + 2^33)/2^160 + (Q + 2^33)²/2^250 + 3 · LeanPcs.completenessBound (Q + 2^33)`
(about `2^-127` at `Q = 0`), given the evaluated `wiringCheck` (`lake exe eip-check-wiring`, about 3.5 min: the `b`
correction's denominator `Index.bDenominator` is not the zero polynomial; it is not). Every call of the game is
charged: the adversary's `Q` and `2^33` more (`Games.honestCalls_le`, about `2^32.4`): the setup's and the three
commitments at leanPCS's count level by level (`PcsUse.commit_cost'`, about `5 · 2^23` at `2^28` words), the three
openings' (`PcsUse.prove_cost'`, about `2^31` each, grinding included), the chain's and the frame check's
(`Games.expG_cost`). The terms:
the chain's degenerate challenges, each a fresh Keccak-256 answer (`α`: `alphaBad` and `0, γ, σ_u(0), σ_v(0)`, at most
`2^24 + 6`; `s`: the `5 · 2^23 + 12` roots of the reduction's denominators; `t = 1 + s`), `2^-166` a call, with the
transcript's state reuses, Keccak-256 collisions, capacity collisions and changed answers (`PcsUse.fresh_le`,
`PcsUse.capBad_le`); leanPCS's completeness for each of the three openings, the calls before its commitment and between
it and its point (`PcsUse.honestOpening_accepted`). Its parts:

| Module | What it proves |
|---|---|
| `Completeness.Iface` | the honest prover's arrays as F1's messages (`padCells`, `msg₁`, `tData`, `msg₂`), the degenerate `α` (`alphaBad`: the labels and the roots of the `b` correction's denominator), the algebra's two halves `SatHonest`, `ConsistentHonest` |
| `Completeness.Cells` | `sat_honest`: the padded cells of a witness (`Spec.Membership.cells` of the deployed circuit, padding rows of any words) satisfy the deployed instance, directly on the deployed circuit's cells (gates, padded copies, pins by Horner's rule on the packing rows) |
| `Completeness.Quotient` | `consistentHonest`: off `alphaBad` the prover's `T` data exists (the `b` correction's denominator is `bPoly α`) and its message satisfies F1's identity: `h` interpolates the copy sum on `T'` (its top coefficient zero), the numerator vanishes on `T'`, `q = N/Z'` on the coset, the `b` correction, `A₀ + Z' X A₁ = q + b D_u D_v`, `B₀ = X h` |
| `Completeness.Tables` | the padded cells are the cells F1 reads off `msg₁` (`cells_msg₁`); `W`'s and `T`'s masked layouts read at their data positions are `msg₁` and `msg₂`, `T`'s masks weighing `1 + Y + Y³ = 0` (`readW_wWords`, `readT_tWords`) |
| `Completeness.Claims` | the revealed values are the true ones (`revealedAt_eq`, `novelEval_eq`); where `claimsAt` returns claims at the true values and `T`'s message satisfies the identity at `s`, the three claims hold of `W`, the index's words and `T` (`holds_of_consistentAt`, WP-M1's `accepts_of_claims` the other way) |
| `Completeness.Natural`, `Run`, `Frame`, `Accept` | the prover and the verifier through monad morphisms; the honest run at a function `g` for the permutation (`walk`); the honest frame's bytes parse back, its openings are accepted (`verifyBytes_honest`), its claims well-formed; **`honest_accepts`**: at any `g` and any coins, every proof the deployed prover makes gives a frame the frame check at `g` accepts, unless the frame's `α` is in `alphaBad` |
| `Completeness.Bridge`, `Experiment`, `End` | a run against the lazily sampled permutation of a computation of coins and forward calls is its run at any function agreeing with the final edges (`bridge`); the experiment traced (`expT_eq`); a choice in scope rejected with a proof made and no degenerate `α` never happens (`zero`); `completeness_of_needs`, `completeness_holds` |
| `Completeness.Staged` | the deployed prover in `ExceptT`, each stop named (`Fail`: a commitment, `T`'s data, the verifier's refusal, each opening), equal to the prover with its stops forgotten (`proveCellsWith_eq`); the experiment with its stop named (`expI`, `expT_eq_expI`) |
| `Completeness.Opening`, `Costs`, `Games` | a staged game with one honest opening refuses it at most as often as `PcsUse.honestOpeningGame` (`openingGame_le`); the honest run's calls (`proveAll_cost`, `honestCalls_le`); the experiment guarded by the statement's form (`expG`, `Pr_expI_le`, `expG_cost`), written three ways as a game with one opening (`expG_eqW`, `expG_eqI`, `expG_eqT`): each opening refused at most `LeanPcs.completenessBound (Q + 2^33)` (`Pr_wProve_le`, `Pr_iProve_le`, `Pr_tProve_le`) |
| `Completeness.BadS`, `Chain`, `Hits` | on the honest stream the reduction refuses only a degenerate `α`, `s` or `t` (`claimsAt_none`, `card_sBad_le`); the bad answers `cBad` (`card_cBad_le`), a degenerate challenge of the honest chain in the transcript a fresh bad answer or a capacity collision (`hit_bad`); the honest run's degenerate stops and the frame check's degenerate `α` are such hits of the record (`always_hit`), at most `(Q + 2^33)/2^160 + (Q + 2^33)²/2^250` (`Pr_chain_le`) |
| `Completeness.Bound` | the stops that never happen (`always_noStop`: a commitment of a valid shape, a statement in scope well-formed); `Needs` and `needs_holds`, the PCS layer's bound `needsBound` |

**`Needs`**, on `expT`, for an adversary of at most `Q < 2^200` calls: a choice in scope with no proof made (a
degenerate `α`, `s` or `t`, or an opening refused) or with the frame check's `α` in `alphaBad`, at most `needsBound Q`,
the whole bound (`zero`: a choice in scope rejected otherwise never happens); `needs_holds` proves it.

## Membership v5d: zero knowledge (`Proofs/membership`, `Membership.Zk`)

**Proved, given the evaluated `wiringCheck`**: `Membership.Zk.Compose.zeroKnowledge_holds`,
`zeroKnowledgePre_holds`, `zeroKnowledgeMulti_holds : wiringCheck = true → ZeroKnowledge simulator`
(resp. `ZeroKnowledgePre`, `ZeroKnowledgeMulti`; `Compose/Holds.lean`), by `zeroKnowledge_both_of_steps : RealClosePre →
EndClose → ZeroKnowledge simulator ∧ ZeroKnowledgePre simulator` (`Security.Membership`, for well-formed statements,
`WellFormed`: a 32-byte key with no `piop_key`, as the deployed contract requires; the one-proof first step is the
pre-proof one with no call before the choice, `realClose_of_pre`): the simulator
(`simulator`, `End/Ideal.lean`) answers every call of `π`, `π⁻¹` in leanPCS's two-oracle random-oracle model and makes
a proof from the statement alone (`fakeProof`: `W` and `T` Merkle-lazy on leanPCS's simulator's tables, the revealed
values of columns with no cell and fresh padding words, `blankColumns`, the openings at the verifier's points and
values). The chain, its errors summing to at most `zkBound`
(`zkPreBound`):

| Step | From | To | Status |
|---|---|---|---|
| `RealClose` (`RealClosePre`) | the real world | `hybW1`: `W`, `T` honest in their layouts, `H` a call | proved given `wiringCheck` (`realClosePre_holds`, `Compose/Real/`; the coupling `unifCoupling_holds`, the reported runs `deployedBad_holds`): the hash transfer for any game (`transferZ`), `hybW1`'s prover in any monad (`maskedProverWith`, `realGameE_envWWith`), the deployed prover against it at a fixed permutation (`DeployedClose` from the reporting prover `proveCellsHF`, `deployedClose_of`), the masked prover's calls (`maskedCost_holds`, `2^90`), the mask tables' laws (`deployedF_relTriple_unif`) |
| `layout_close` (`W`) | `hybW1` | `hybW2`: `W` simulated | proved: leanPCS's three steps for an environment (`envWWith`) in `W`'s layout |
| `boundary_eq_with` | `hybW2` | `hybT1` | proved (`End/Boundary.lean`) |
| `layout_close` (`T`) | `hybT1` | `hybT2`: `W`, `T` simulated | proved, in `T`'s layout (`envTWith`) |
| `EndClose` | `hybT2` | the ideal world | proved from the evaluated `wiringCheck` (`endClose`, `Compose/EndClose/`: `alphaFresh`, `verifierAccepts`, `freshS`, `pr_preA_sBad_le`): the games flat (`hybT2_pr`, `ideal_pr`), the claimed values the verifier's off a bad run (`gameA_le`; the algebra, `claims_good`; the verifier recomputes the prover's `α`, `s`, `verifier_agrees`), the padding draw moved after `s` (`gameB_pr`), the revealed values of the witness's columns against no cell's by the padding rows (`gameLate_le`: `revealed_uniform`, at least `191,677` padding rows, `badX ≤ 2^-126`) |
| `envCost_holds` | | | proved: the environments make at most `2^84` calls besides the distinguisher's, for statements of at most `2^80` bytes (`End/Cost.lean`) |

The well-formed statements in the relation have resolved claims of `98` bytes (`resolvedClaim_length`,
`claimBounded`), which bounds the calls the honest prover makes hashing the statement in the transcript's chain.

**`EndClose`** (`Compose/EndClose/`) rests on three statements on the honest run of `hybT2` up to the verifier's claims,
after a first phase in scope of at most `Q` calls, all proved: **`alphaFresh`**, `α ∈ alphaBadC` but rarely (`α` the
indifferentiability simulator's answer at the chain state that absorbs `W`'s fresh planted root); **`verifierAccepts`**,
off `α ∈ alphaBadC` and `s` degenerate the verifier returns claims but rarely not; and `s` after `T`'s two commitment
attempts (`FreshS.lean`, `FreshSRun.lean`: `s ∈ K`, `freshS`, and `s` degenerate at `α`, `pr_preA_sBad_le`, rare).
`honestAccepts`, `endClose : wiringCheck = true → EndClose`, `zeroKnowledge_both : RealClosePre → wiringCheck = true →
ZeroKnowledge simulator ∧ ZeroKnowledgePre simulator`.

The steps after the first are stated after any first phase (`envWWith`, `GoodStart`: in scope, or a constant
decision), so the pre-proof statement uses them unchanged. The ideal worlds are the simulator's games
(`idealWorld_toProbComp`, `idealPre_Pr`).

**`RealClose`** (`Compose/Real/`): **`unifCoupling_holds`**, at a fixed permutation the reporting deployed prover
(`proveCellsHF`) on uniform tables and `hybW1`'s prover couple (the deployed proof is the masked one unless reported),
proved branch by branch for a generic index; **`deployedBad_holds`** (`Bad.lean`, given `wiringCheck`), the reported
runs within `gapError N` for well-formed statements: on every recorded run a report is a degenerate event of the
transcript (`always_recorded_deployedGameF`, `good_proveCellsHFG`): a commitment not made or an honest opening
rejected, which no function agreeing with the transcript allows (`PcsUse.Agree`); a Keccak-256 answer of the chain or
of an out-of-domain point whose challenge is in `fixedSet` (`T`'s data missing at `α ∈ alphaBad`, `tData_none_mem`; a
data point not hiding at `s ∈ sNear` or `t = 1`, `hides_of_claimsAt`; a coordinate in `K`), a fresh answer
(`kRun_bad`, `PcsUse.fresh_le`); or a level-`0` fold challenge in `K`, the challenge of a duplex run
(`PcsUse.FoldChal`), a fresh duplex answer (`PcsUse.rawFresh_le`). The game makes at most `N + 2^33` calls
(`deployedGameF_cost`). `deployedClose_holds`, `realClosePre_holds`.

**Several proofs** (`Compose/Multi/`, `zeroKnowledgeMulti_of`, `zeroKnowledgeMulti_holds`): `ZeroKnowledgeMulti
simulator` from `DeployedClose`, `EndClose` and the provers' calls (`ProofCost maskedE C` in an environment's calls, `ProofCostR Cd` in the model's,
`maskedZ` within `Cz`), when the errors fit `zkMultiBound`:

| Step | Statement | Status |
|---|---|---|
| every deployed proof to `hybW1`'s prover, in the model | `chainR` (`hybR`, `cutR`, `stepR`: `DeployedClose` at each cut, `hybW1`'s refusal charged) | proved from `DeployedClose` |
| the refusals at the cuts | `abortBound_of_end` (the cut moved to the random-oracle model, `abort_le`: the one-proof chain at the constant decision `true`) | proved from `EndClose` |
| the hash transfer, once | `multiTransfer_of` (`transferZ`) | proved |
| the hybrid over the requests in the random-oracle model | `zeroKnowledgeMulti_of` (`Multi/Chain.lean`: `hyb`, `cut`, `cut_honest`, `cut_fake`; `stepClose_of_end`: one request is the one-proof chain after a first phase holding the earlier simulated proofs) | proved from `EndClose` |

The errors fit `zkMultiBound k Q` for every `k` (`multi_arith`; the bound charges the transfer's
`(Q + k · 2^33)²/2^508`): a proof's calls are at most `2^33` (`Multi/Cost.lean`: `proofCost_holds`,
`proofCostR_holds`, `maskedZ_cost`, from leanPCS's counts level by level in `PcsUse.Cost`; about `2^32.4`, the
openings' 81 grinds of `2^25` nonces nearly all of it). So `zeroKnowledgeMulti_holds` takes only the evaluated
`wiringCheck`. `SimExtractable` is stated for a frame whose check reads no
answer a simulated proof programmed (`Simulator.fromProof`; membership's `memFromProof`: a call that hits an edge a
simulated proof added, or extends a path a simulated proof tainted) and is **proved with no hypothesis**,
`Membership.Se.simExtractable_holds` within `seBound k Q` (`Membership/Se/`): a reduction to knowledge soundness that
reruns the setup and emulates the simulator's programming privately, coupled step by step with the experiment
(`PcsUse.Couple.Pr_interp_le`, `Se/Main.lean se_le_ideal`).

## π1-rec4: knowledge soundness (`Proofs/pi1`)

**`Pi1.Sound.knowledgeSoundness_holds : Security.Pi1.KnowledgeSoundness (extractor LeanPcs.pcsExtractor decode)`**,
with no hypothesis, at `ksBound Q` (about 136 bits as `Q/ε`), for every deployment in scope (both reference shapes,
128 and 8 signatures; a valid program): `C1`'s words, extracted by leanPCS's extractor under the commitment the
stream names and decoded (`Pi1.Sound.decode`: the memory read off `C1`'s columns, the halting step count), satisfy
`Spec.KeccakVm.KvHolds` but with probability at most `ksBound Q`. Its parts:

| Module | What it proves |
|---|---|
| `Pi1.Sound.{Game,Pcs,End}` | the experiment as a game with openings, its PCS layer (`knowledgeSoundness_of`) |
| `Pi1.Stack`, `Pi1.Sound.Decode` | `C1`'s words read as the Keccak VM's stack and decoded; the arithmetization's soundness (`KeccakArith.kvSoundness`, `Proofs/keccak_vm`) gives `KvHolds` (`kvHolds_decode`) |
| `Pi1.Sound.Code`, `Pi1.Sound.Link`, `Pi1.Sound.Chain` | the reduction as a chain program (`reduce_obsEq`), the Fiat–Shamir chain theorem over `n` rounds (`Pr_lostWon_le`) and π1's instance of it |
| `Pi1.Piop`, `Pi1.Rounds`, `Pi1.Flock` | π1-rec4's round-by-round PIOP from its identity model: round `0`'s bus (`mainSoundSq`), Flock on the Keccak-f block, the identities at `t`, the ring switch, the batch; its errors (`piop_count`) and last link (`lostWon`) |
| `Pi1.Ids.{HeapRead,Realize*,MainOk,Cvec,BusModel}` | the bus model read off `C1` (`busModel`): the heap (`hdOf`) realizing the Keccak VM's bus, the constraint vectors' vanishing giving its constraints, counts, public lines and the lanes' copies (`cvec_ok`), the identities as polynomials giving round `0`'s state (`mainOfPolys`) |
| `Pi1.Ids.Eval*`, `Pi1.Ids.Slots` | the relations at `t` vanishing give the identities at `t` (`diffsEval`), the slots' points (`slotsShort`) |
| `Pi1.Ids.{FunctionalsData,Functionals,ZbNe}` | `coordinateFunctionals` at `SHA3`'s heights `15` and `11` checked by the kernel (about 4 min): `y_l(ω_x) = x_l` (`eval_yP_pointE`), `Z_bad ≠ 0` |
| `Pi1.Ids.{DegBound,RelCount,Nums}`, `Pi1.Sound.Holds` | the identities' degrees (`degTotal ≤ 2^31`), the relations' number (`187`, `189`), the rounds (`rounds_rec4_of`), the chain's sum over rounds `≤ 3 · 2^950` with leanPCS's level-0 lists `86` (`C1`, `C2` at 128 signatures) and `171` (8 signatures) (`hcs_of`), the assembly (`knowledgeSoundness_of_ids`) |

The identities' degrees bound is evaluated by the kernel at the reference shape in about 6 minutes
(`degTotal_reference`).

## π1-rec4: completeness (`Proofs/pi1/Pi1/Complete`)

**`Pi1.Complete.completeness : Security.Pi1.Completeness`**, no hypothesis left, at
`completenessBound Q = (Q + 2^34)/2^160 + (Q + 2^34)²/2^316 + 3 · LeanPcs.completenessBound (Q + 2^33)` (its first two terms about
`2^-96` at `Q = 2^64`; the degenerate challenges charged on every call of the adversary, the prover and the verifier,
the commitment's binding on every pair), for the honest prover `Spec.Pi1.proveWith` (`Spec/Pi1/Prover/*`, the
Rust's byte for byte: `pi1-prover-diff`), on 32-byte public inputs. Its parts:

| Module | What it proves |
|---|---|
| `Pi1.Complete.{Staged,Games,Opening,Openings,Residual,Natural*,Phase}` | the staged prover (`proveWith_eq`), the experiment as games, the three openings accepted but with leanPCS's completeness bound, the honest prover's calls (`≤ 2^33`), the residual at the final edges' function (`completeness_of_coreFacts`) |
| `Pi1.Complete.Sync`, `Glue.*` | the writer and the verifier's channel synchronised; the verifier on the honest stream phase by phase (`PrefixRun`, `coreFacts_of_rel`): the deterministic core `CoreFacts Bad` from the relations at `t` |
| `Core.Trace.*` | `traceOf`'s trace exists and satisfies `TraceFacts` (`traceFacts_honest`): the bus balanced on its rows (`busBalanced_of`), `SHA3`'s copies (Flock's rounds = Keccak-f[1600]) |
| `Core.Flock.*` | Flock's prover against `verifyWalked`: the rounds, the block witness, the skip's interpolation, the lincheck's rows, the terminal and the ring switch's relation (`FlockComplete`) |
| `Core.Rel.*` | the heap, the quotients exact (tree, leaves, `Q_W`), the reads of `C1`, `C2` and the setup at `t`, every relation at `t` holding (`Assemble.relationsAtT : RelationsAtT`): the constraint relation, the heap's, each used block's (`memory_rel`, `bytecode_rel`, `table_rel`: the numerator exact at `t`, `Z_act(t) Z_pad(t) = w_r(t)`) |
| `Core.Batch.*` | `reduce = reduceCombined >>= finish`, the weights on the cube, the batch's target, the verifier's end on the honest proof |
| `Pi1.Complete.Bad.*`, `Final` | the degenerate challenges: a vanishing bus fingerprint (`BadBetaAt`, bound through the commitment's binding: `treeFirst`, `treeUnique_keyed`, recorded queries) and `t` a root of the merge polynomial (`BadYAt`, `yEdges_exist`); `completeness_final`, `completeness_of_rel`, `completeness` |

## The recursion: π1 by its recorded graph (`Proofs/pi1`, `Pi1.Hazard`; `Proofs/recursion`, `Recursion.Recorded`)

π2's circuit runs π1's recorded graph (`Spec.Pi1.record`), so the recursion's knowledge soundness charges one π1 term:
π1 accepted **by its recorded graph** at Keccak-f[1600] while π1's extractor finds no valid execution. Its analogue in
the random-permutation model is proved with no hypothesis: **`Recursion.Recorded.recordedKnowledgeSoundness :
Security.Pi1.RecordedKnowledgeSoundness (extractor LeanPcs.pcsExtractor decode)`**, at `ksBound Q + hazardBound Q`,
`hazardBound Q = (Q + 2^41)/2^174 + (Q + 2^41)²/2^250`. The graph and the verifier are one code (`Spec.Pi1.reduce`)
whose only scalar comparisons are `combine`'s merges of points, by node on the recorder and by value on `E`.

| Module | Contents |
|---|---|
| `Pi1.Graph` | the recorder's run simulates the verifier on `E` (`SimG`, `Rel Nat E`: a node and its value), every function but `combine`; a read past the stream's end is the only escape (`sim_reduceRels`, `sim_batch`) |
| `Pi1.Hazard.{Split,Nf,NfProof,Safe}` | `reduce` = its prefix before the merges, then the merges and the batch (`reduce_eq_rels`); the prefix's normal form on `E` and what its relations are (`PrefixFacts`: `MergeSafe`, the layouts) |
| `Pi1.Hazard.{CombineT,CombineRec,Weights}` | the recorder's merges read at values (`combine_record`, `combineT`); off the roots of `Z_bad = (y_0 + X)(y_0 + p_0)` they give the verifier's weights (`weightAtE_combineT`: a merge by value strictly extends a point only at `y(t)`, and only there) |
| `Pi1.Hazard.{Tail*,Main}` | **`graphOrHazard`**: wherever the graph returns claims, the verifier returns the same, or the stream is a merge hazard (`HazardRun`: `t` a root of `Z_bad`) |
| `Pi1.Hazard.{Game,Chain*,Bound}` | **`Pr_hazard_le`**: in the random-permutation model, an adversary of `Q` calls hits the hazard with probability at most `hazardBound Q` (the chain theorem, one round, `Z_bad ≠ 0` of degree `≤ 2^16`) |
| `Recursion.Recorded` | at a fixed permutation a recorded break is π1's break or a hazard (`break_cases`), averaged over permutations |

Like the π2 term beside it, the recursion's π1 term is about π1's Fiat–Shamir at the fixed Keccak-f[1600]. The
recorded graph is also checked against π1's Rust verifier (`pi1-differential`, `crates/leanvm/rec/tests/graph.rs`).
