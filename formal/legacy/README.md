> **The pre-port tree** (the old `formal/`, on the previous PCS; unbuilt, read-only, the port's source): deleted when the port to `formal/{Spec,Security,Proofs}` is done.

<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# formal/: Lean 4 proofs of the membership proof and of the leanVM recursion

## Status

Both lines state and prove the protocols' PIOPs and contracts **as deployed on the previous PCS** (PCS claim
version 1), not the deployed code, which opens with leanPCS since 2026-12-18 and rests on tests (see below):

- **membership**: the protocol **v5z** ([`docs/membership/V5Z.md`](../docs/membership/V5Z.md), transcript
  `membership-v5z`: the half domain, three one-point claims on two commitments `W`, `T` and the circuit's, zero
  knowledge over **plain WHIR** by the masked layouts and the padding rows): knowledge soundness with no hypothesis
  (about 126 bits as `Q/ε`), the contract = the verifier, the pole condition and the row count by the circuit's
  structure; completeness (`≤ 2^-166`) and zero knowledge over plain WHIR with no `PcsZeroKnowledge` hypothesis
  (`V5z.End.zeroKnowledge_plainWhir`, one proof: about `2^-89 + Q · 2^-119`, 119 bits as `Q/ε`), both under one hypothesis, the
  evaluated `WiringCheck5` (`lake exe membership-v5z-wiring-check`) ("Membership (v5z): the end theorems";
  `formal/V5z` restates them as `V5z.End.*`). The superseded protocol's
  (`pcs-quotient-kc3`, [`docs/membership/PROTOCOL.md`](../docs/membership/PROTOCOL.md), its Rust removed) end theorems
  stay proved and built ("Membership, superseded"): v5z's layers reuse its F0, F1 and composition, and its
  differential runners' inputs come from its removed Rust (not committed; regenerate them at main `7e6d353c`). The
  protocol before it (`f96a7938`, six claims on four commitments: [`docs/HISTORY.md`](../docs/HISTORY.md)) keeps the
  layers the leanVM line imports
  (`QuotientSecurity`'s old F1 and F0, `Compose`, `formal/Circuit`, `WhirBridge`'s layout openings).
- **recursion**: **π2v4 over π1-rec4 as deployed on version 1** (not the deployed π2v5 on leanPCS: `k4` rows, fused
  bit+XOR units, five-limb ports, the `K320` fork, 40-byte roots; π1's three claims declared in the frame of PCS claims and hashed
  in π2's circuit, [`docs/leanvm/rec/SPEC-REC.md`](../docs/leanvm/rec/SPEC-REC.md)): π1-rec4's verifier
  (`UniKeccak.reduceWithK4`, tested against the Rust on the real π1-rec4 proofs of the previous PCS), its recorded
  graph and graph = verifier at every setup commitment, its knowledge soundness (`UniKeccakSound.uniKnowledgeSoundnessKeccakRec4_closed`),
  its completeness (`UniKeccakComplete.uniCompletenessKeccakRec4_closed`), π2v4's statement, PIOP, circuit compiler and
  contract model, and the recursion's knowledge soundness at the real deployment
  (`RecCompose.recKnowledgeSoundness_reduction_real`) and completeness (`RecCompose.Pi1K.recCompleteness_real`, under
  two premises at Keccak-f[1600]).

**The Lean states both lines on the previous PCS.** Every theorem here is about the protocols over PCS claim
version 1 (leanVM `c445e3d5`'s WHIR at 128 bits, the level of mumbai's proofs; Keccak-256 trees, 32-byte roots,
`keccak256` frame payloads; v5z's calldata 321 bytes, `T`'s masks at `r = 8`). Since 2026-12-18 the Rust opens every
claim with **leanPCS** (leanVM `7ded2a60`: 160 bits, SHAKE256-320 trees, 40-byte roots, fold grinds, `K320`
payloads; [`docs/membership/V5Z160.md`](../docs/membership/V5Z160.md) §9,
[`docs/leanvm/rec/LEANPCS.md`](../docs/leanvm/rec/LEANPCS.md)), and version 1's Rust is removed. So, until the Lean is
adapted:

- `Evm5` and `V5z` build (2026-12-18): `Evm5/Evm5/Graph.lean` is the previous PCS's contract's graph (32-byte
  roots, 321 B of calldata), on which its proofs stand; the Rust's check of it against the deployed contract's graph
  (`graph5_lean_is_current`, `crates/membership/evm/src/lean5.rs`) is ignored until `Evm5` is adapted to leanPCS's
  (each root two words, calldata 64/96 and 104/136).
- The Lean-facing outputs the Rust writes (AGENTS.md, "Lean-facing outputs") are leanPCS's, which the differential
  runners (`membership-v5z-differential`, the leanVM line's runners) do not read; the leanVM line's generated Lean
  files (`RecGraphKeccak/Emitted.lean`, `RecStatement/Data.lean`) are still the previous PCS's, and the Rust's check
  of the graph (`keccak_graph_lean_is_current`) is ignored. "Tested against the Rust" below means the last runs
  against the previous PCS's Rust (git history), not the current code.
- `WhirBridge`'s PCS claim is version 1, its executed check frozen (its generators removed, its inputs not
  committed); leanPCS's openings are checked by `lean_pcs_verifier` (leanVM's Rust), not by this Lean.
- The checks independent of the PCS stay current: `kc5-dump-circuit`, `membership-p5z-check`,
  `membership-sigma-agree`, `membership-v5z-wiring-check`.

What the port leaves is [`docs/LEAN_PORT.md`](../docs/LEAN_PORT.md). Lean comments still cite the design notes by their
names at `f96a7938` (`docs/HISTORY.md` maps them).

Every end theorem below is sorry-free, without `native_decide`, on `propext`, `Classical.choice` and `Quot.sound` only
(`#guard_msgs` in each library, `Evm5` and `V5z` included, rebuilt from scratch on 2026-12-18).

## leanPCS (vendored from leanVM)

[`formal/LeanPcs`](LeanPcs/README.md) holds leanVM `3f48028f`'s Lean statements and proofs of leanPCS (extraction,
completeness, zero-knowledge completeness, zero knowledge: `LeanPcs.theorems_hold`), a separate Lake project on Lean
`v4.36.0`, built on its own; its explanation is [`docs/leanpcs/zk_for_free.tex`](../docs/leanpcs/zk_for_free.tex).

## Provenance

Toolchain and dependencies: Lean `v4.36.0`, Mathlib `v4.36.0`, and the revisions pinned in
[`leanervm/lakefile.toml`](leanervm/lakefile.toml) (CompPoly `afb9b136`, ArkLib `608f550b`, VCVio `f1e63c78`, PolyFun
`528b3b1f`, the revisions ArkLib `608f550b` itself pins), the same toolchain as [`LeanPcs`](LeanPcs). The results of
leanerVM `mumbai` (commit `6175f1a0`) are imported rather than reproved: Keccak-256 and Keccak-f[1600], the
random-permutation model, the WHIR verifier `verifyStackedOpening` and its soundness, the prover's pieces, the list
decoder. What `formal/` uses of leanerVM is **vendored** in [`leanervm/`](leanervm/README.md) (the import closure, 377 files, each
with its origin in its header, ported from Lean `v4.34.1` to `v4.36.0`), together with the revision of Clean it was built
against, [`clean/`](clean/README.md) (169 files); no external checkout is linked. `QuotientSecurity` starts from
leanVM's `formal/quotient` (branch `PCS-openings-aggregation`, `651453c6`); `Lv42` is adapted from leanerVM `f0393df4`.
Each adapted file says so in its header. The port to Lean `v4.36.0` changed proofs, imports and build options only, no
statement but the two that follow ArkLib's interface (`QuotientSecurity.extractor`'s `extractIn` for the old `eqIn`, the
knowledge state function's `toFun_empty` as an implication, and `rbrKnowledgeSoundness` now unfolding to the extractor,
state function and error bound directly).

## Membership (v5z): the end theorems

`Statement5` (`PcsQuotient5`) states v5z transcribed from `crates/membership/quotient/src/v5z` (the half-domain
circuit's wiring and its peeling, the index, the masked layouts, the reduction to three claims, the verifier
`verifyWith5`, the honest prover `proveWithPcs5` and its ChaCha12 randomness), differential-tested against the Rust
of the previous PCS (its openings and roots version 1's; the Rust's vectors are now leanPCS's, which it does not
read); the libraries below prove it. `formal/V5z` (`import V5z`) restates each end theorem under a stable name with its axiom
check (`V5z/End.lean`).

- **Knowledge soundness, no hypothesis.** `V5z.knowledgeSoundness : PcsQuotient5.KnowledgeSoundness5
  Soundness5.ksBound5` (`Soundness5/End.lean`; `V5z.End.knowledgeSoundness`): the setup commits the deployed index
  (`halfCircuit22.wiringTable5`) over one random permutation, the adversary makes at most `Q` calls of `π`, `π⁻¹`, the
  verifier `verifyWith5 … 22` runs over `π`, the extractor `extractor5` is explicit and computable. `ksBound5_le`: for
  `Q ≤ 2^64`, `ksBound5 Q ≤ (Q + 2^22) · 2^-126 + 2^-378` (about `2^-104` at `Q = 0`, `2^-62` at `2^64`; 126 bits as
  `Q/ε`), at the Statement's index (`V5z.End.index_eq`: the padded wiring the pole condition is proved on is the
  Statement's, `paddedSigma_agree` in the kernel), from `SoundPcs5.deployedBound5` (three WHIR openings at 26, 24 and 28 variables, `2^-128` a query each,
  under mumbai's soundness; the binding of `W`'s and `T`'s lists by their out-of-domain answers; the chain
  `ComposePcs5.chainWith5` at `2^-164` a query) and the random-permutation transfer. The layers:
  - **F1** (`Kc5`, `Kc5Cantor`): v5z's identity, the linear copy argument's residues, the merge by `Y³ ∉ K`, the
    peeling (P5z)'s theorem ([`V5Z_POLES.md`](../docs/membership/V5Z_POLES.md)), the sum by the layout, the rounds and
    `roundError_ofCantor5 ≤ 2^-166` on `T'`.
  - **F0** (`Kc5Circuit`): the padded wiring (`paddedSigma`), the half-domain labels, the relation from v5z's cells
    (`relation_of_sat5`) and the honest cells; **(P5z) proved from the circuit's structure** (`Kc5Deployed.p5z_deployed`,
    nothing evaluated) and the used rows counted in the kernel (`Kc5Circuit.usedR_eq_count : usedR = 3,878,615`).
  - **The claims** (`PcsBridge5`: the tables read as F1's messages, `W`'s data, `T`'s limbs through the fixed weights,
    the index's `σ_u, σ_v`; `accepts_of_claims5`), **the composition** (`ComposePcs5`, `SoundPcs5`) and the transfer
    and extraction (`Soundness5`).
- **Zero knowledge over plain WHIR, no `PcsZeroKnowledge` hypothesis, given only `WiringCheck5`.**
  `V5z.End.zeroKnowledge_plainWhir` (`V5z/End.lean`, from `ZK5End`; `zeroKnowledge_unconditional'` is the same theorem
  with instance arguments that do not occur in its statement; `zeroKnowledge_plainWhir_exists` packs the closed-form
  bound): `ZeroKnowledgeWith5 (realPcs …) simS₀ simulator5 progOracle ζ`, the deployed prover (mumbai's plain WHIR prover on the masked layouts, the masks and
  padding words uniform) against the explicit simulator `simulator5` (a function of the statement only,
  `simulator5_eq_with`) in the programmable random-permutation model, by the hybrid chain real → `T` simulated → `W`
  simulated → revealed scalars uniform ([`ZK5End/README.md`](ZK5End/README.md)), `ζ Q = ζWT εOneW Q + (εOneT (4 Q +
  QrTWT) + δT) + εReveal`. Its one hypothesis is the evaluated `WiringCheck5` (completeness's too). **In numbers**
  (`V5z.End.zkBound_le'`): for `Q ≤ 2^64`, `ζ Q ≤ (Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123`, about
  `2^-89 + Q · 2^-119` (`2^-55` at `Q = 2^64`; 119 bits as `Q/ε`, against knowledge soundness's 126); the floor is
  the grinding of `λ` charged on the reductions' calls, `W`'s and the index's openings among them, each WHIR operation
  counted at its own blocks (`QrTWT`, `QrWTT < 2^31`, `V5z.End.tightCalls`). The earlier count
  (`zeroKnowledge_unconditional`, `zkBound_le`: `2^46` in place of `2^30`, floor `2^-73`) charged every operation a
  full tree ([`ZK5End/README.md`](ZK5End/README.md), "The theorem"). The steps: the revealed scalars (`V5z.End.stepReveal`: `X, C, Y, V` within `|K|^11/|K|^315,689` of
  uniform, `W`'s and `T`'s out-of-domain answers uniform over their masks at the good points, the simulator's
  challenge phase; `εReveal ≤ 2^-124`); `T`'s opening (`V5z.Assemble.stepT_final`) and `W`'s
  (`V5z.StepWT.GlueW.stepW_final`), each from the single-table statement `AdaptOne` (Theorems 1 and 5 of
  [`ZK_PLAIN_WHIR.md`](../docs/ZK_PLAIN_WHIR.md) with the claim point chosen after the commitment,
  `V5z.Assemble.adaptOne_W`, `adaptOne_T`). **Scope** (`ZeroKnowledgeWith5`, `ZK5End/Defs.lean`): one proof, made
  from an empty permutation, the distinguisher's queries all after it, the statement and witness quantified over all
  but fixed before `π` is sampled. **With a pre-proof phase** (`ZeroKnowledgeWith5Pre`, `ZK5End/PreDefs.lean`;
  `V5z.End.zeroKnowledge_plainWhir_pre`, `zeroKnowledge_plainWhir_pre_exists`, the same one hypothesis): the distinguisher first makes `Qpre` calls of `π`, `π⁻¹`, then chooses the statement and witness from their answers (a pair outside the relation gives `false` in both worlds), receives the proof and makes `Q` more calls;
  within `ζPre Qpre Q ≤ (N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-109`, `N = Q + Qpre ≤ 2^64`
  (`V5z.Assemble.ζPre_expr_le`): the pre-proof calls count like the post-proof ones. It contains the one-proof
  statement (`V5z.zeroKnowledgeWith5_of_pre`, at `Qpre = 0`). **For several proofs under one `π`** (`V5z.End.zeroKnowledge_plainWhir_multi`, `ZeroKnowledgeMulti5`, `ZK5End/MultiDefs.lean`, the same one hypothesis): the distinguisher interleaves its calls of `π`, `π⁻¹` with up to `k` requests for proofs of statements and witnesses of its choice (a pair outside the relation answered `none` in both worlds), each answered by the deployed prover with fresh coins, or in the ideal world by `simulator5`, all simulations sharing one `progOracle` state; within `k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)`, `N = 2 Q + k · 2^32 ≤ 2^64` (`V5z.Multi.ζMulti`; a hybrid over the proofs, each step the pre-proof theorem, the later simulated proofs' programming kept privately in its post-proof phase): about `k² · 2^-87 + k · Q · 2^-118`, meaningful for moderate `k` only (about `2^-38` at `k = 2^20`, `Q = 2^60`), vacuous past `k = 2^32`; the 119 bits as `Q/ε` are for one proof. **Simulation-extractability, the challenge proof verified without the simulator's programmed edges** (`V5z.End.simulationExtractable`, `simulationExtractable_exists`, `formal/SE5`, **no hypothesis**): an adversary given the index commitment interleaves at most `Q` calls of `π`, `π⁻¹` with at most `k` requests for simulated proofs of statements of its choice (any statement, no witness, answered by `simulator5`; every call answered by `progOracle` from one state); it wins if the verifier accepts its statement and proof, **none of the verifier's calls is answered by a programmed edge**, and the straight-line extractor `extractor5` finds no witness from the setup's evaluations and the record of the experiment's calls of `π`, `π⁻¹` (the adversary's, the simulator's own and the verifier's, without those a programmed edge answered; no programmed edge, coin or fake table of the simulator); no freshness is asked; within `(Q + k · 2^31 + 2^23) · 2^-126 + 2^-234` for `Q + k · 2^32 ≤ 2^63` (the private emulation of the programming is a knowledge-soundness adversary of `Q + k · Csim + QV` calls). Not covered: the fully programmable notion, where the challenge proof may verify through a programmed edge: strong simulation-extractability fails there (a simulated proof's index opening can be re-proved), weak is not proved ([`V5Z.md`](../docs/membership/V5Z.md), §4.1).
  The model is one lazily sampled uniform permutation of Keccak-f[1600] (`π`, `π⁻¹`),
  programmed by the simulator (`progOracle`); the relation uses the real Keccak-256. **One sampler** (`V5z/Coins.lean`):
  completeness's coins (`PcsQuotient5.sampleCoins5`: one list of uniform words, the padding rows interleaved) and zero
  knowledge's (`V5z.sampleCoins5`: `X`, `Y`, `C`, then the masks) are equal in law (`V5z.End.samplers_eqd`: both
  uniform on `Coins5`, proved at generic sizes), interchangeable in any run against the lazy permutation
  (`V5z.Coins.sampler_swap`); zero knowledge's real experiment is one prover run `V5z.Coins.realProof5` then the
  distinguisher (`V5z.End.realExperiment5_eq`), and `V5z.End.completeness_shared` states completeness (`≤ 2^-166`,
  under `WiringCheck5`) for that same run followed by the verifier. **The deployed coins** (`V5z/Stream.lean`): the
  Rust derives the masks and padding words with ChaCha12 keyed by a Keccak-256 KDF (`Randomness::derive`;
  `RunCoins.ofKey`). `V5z.End.deployed_coins`: `RunCoins.ofKey key` is `RunCoins.ofStream (chachaStream key)`, the
  coins read from the keystream as a function of (stream, word index) (`chachaWord`: block `⌊i/8⌋`'s little-endian
  word `i mod 8`, proved equal to the bytes the prover computes, `PcsQuotient5.wordLE_keystreamWords`); coin `j` is read
  at position `V5z.Stream.enc j`, distinct coins at distinct positions (`V5z.End.enc_injective`, by a left inverse
  `dec`); the prover reads its coins only there, so the deployed proof is the theorems' proof of the words read
  (`V5z.End.deployed_prove`). With an ideal stream (uniform words at the positions read, any elsewhere;
  `V5z.Stream.idealStream` meets it) the deployed prover is zero knowledge at `zeroKnowledge_plainWhir`'s bound
  (`V5z.End.zeroKnowledge_plainWhir_stream`, `zeroKnowledge_idealStream`). The one step outside the model is
  computational: ChaCha12 as a pseudorandom function of its key, the key the KDF's Keccak-256 of a fresh secret seed
  (which also calls the Keccak-f the model idealises).
- **The EVM contract is the verifier.** `Evm5.evm_accepts_iff_verifyWith` (`Evm5/Contract.lean`;
  `V5z.End.contract_iff_verifier`): on a statement's and proof's calldata (321 bytes, no selector), the contract's
  recorded graph (`Evm5/Graph.lean`, written by `crates/membership/evm/src/lean5.rs`), with the stored index commitment
  and what the block proves of a declared claim modelled by `pcsOpen`, accepts exactly when `verifyWith5` accepts at
  π = Keccak-f[1600]; `evm_accepts_iff_exists` over all calldata; `revert_of_degenerate`. Proved for the previous
  PCS's contract (32-byte roots and payloads), whose graph `Graph.lean` holds; the deployed leanPCS contract (337
  bytes, 40-byte roots, `K320` payloads) is not covered, and the Rust's check of `Graph.lean`
  (`graph5_lean_is_current`) is ignored until `Evm5` is adapted.
- **Completeness, under one evaluated check.** `PcsQuotient5.completeness5_end (hW : C5.WiringCheck5) : Completeness5
  2^-166` (`Completeness5`; `V5z.End.completeness`, `completenessBound`): for every statement and witness of the
  relation, the honest prover with uniform coins over the deployed index's commitment is rejected with probability
  at most `deltaV5 ≤ 2^-166` (degenerate `α` and `s`, a repeated chain state, the openings' proofs of work, the
  permutation against two random oracles). **`WiringCheck5`** (`Completeness5/Bad.lean`: `wiringCheck5B hc5 = true`)
  says that the `b` correction's denominator, `D_u D_v`'s coefficient at `n'` as a polynomial `Σ_k c_k α^k` in `α`,
  has `c₄ = c₃ = 0` and is a nonzero quadratic. It is evaluated by `lake exe membership-v5z-wiring-check` (it holds:
  `c₀ … c₄ = 12547470161698479193, 5287901263603474502, 1088465089426765114, 0, 0`, `wiringCheck5B = true`, exit 0;
  about 20 minutes single-threaded; run on an AMD EPYC 9575F and again on an AMD EPYC 9355P, 2026-12-18); the kernel
  cannot run the transforms of
  `2^24` points it takes. It is also zero knowledge's one hypothesis.

## Membership, superseded (`pcs-quotient-kc3`): the end theorems

The protocol v5z replaced ([`docs/membership/PROTOCOL.md`](../docs/membership/PROTOCOL.md); its Rust is removed, its
figures are in [`docs/HISTORY.md`](../docs/HISTORY.md)). Its theorems stay proved and built.

[`Statement/`](Statement/README.md) states the relation (Keccak-256 Merkle membership over the deployed Keccak-256),
the proof format, the verifier (computable, differential-tested against its Rust, now removed), the honest prover, the explicit
straight-line extractor and the simulator, in one random permutation; `EndToEnd/` proves them.

- **Knowledge soundness, no hypotheses.** `Soundness.knowledgeSoundness : PcsQuotient.KnowledgeSoundness
  Soundness.ksBound` (`EndToEnd/Soundness/PcsDeployed.lean`). `ksBound Q = deployedBound (2^20 + 24 + Q) +
  (5·2^19 + 24 + Q + 8 + 3·121480)^2/2^508`: about `2^-105.4` at `Q = 0`, `2^-86.4` at `2^40`, `2^-62.4` at `2^64`
  (126.4 bits as `Q/ε`). `deployedBound` (`SoundPcs`) is the three openings (`WhirBridge.Pcs.pcs_sound_oracle`, the
  out-of-domain point read off Keccak-256: the witness on `W`, 24 variables; the wiring on the circuit's commitment,
  24; the copy claim on `T`, 28; `2^-128` a query each, which dominate), the binding of the two roots' lists at their
  points (`ood_binding_coords` at 24 and 28 variables: `δc 24 ≤ 2^-165`, `δc 28 ≤ 2^-169`) and the two-root chain
  (`ComposePcs/Chain2.lean`, each challenge bounded for the one candidate pair the out-of-domain answers pin:
  `2^-164` a query, from F1's round error `2^-165`). The extractor `PcsQuotient.extractor` is explicit and computable.
  Stand-alone, not simulation-extractability. The layers:
  - **F1** (`formal/Kc3`, the reduction as polynomials, ideal commitments): `Kc3.Params.card_round1_le` (a first
    message whose cells fail the relation admits a consistent second message for at most `8 n q²` triples
    `(α, β, μ)`: the cells' denominators, `d d'(0) = 0`, the sum forced by the layout (`consistent_sum`: `I(0) = d
    d'(0) B₀(0)`, then `h = P / x` of degree `≤ n − 2` sums to zero over the cells, `Params.hSum`), the pole lemma
    (`Kc3.card_pole_le`: an error at a cell whose predecessor carries none has a pole of its own, by the circuit's
    `PoleCondition`), then the logarithmic derivatives), `card_round2_le` (the identity's degree, `≤ 4n − 1`),
    `card_round3_le` (`Conic.lean`: the witness claim's conic spans its plane, so a wrong value passes at most two `ρ`),
    `roundError_deployed` (`2^-165`), and the instance `Params.ofCantor` (`hSum` proved from the Cantor basis).
  - **F0** (`formal/Kc3Circuit`): the deployed circuit `PcsQuotient.membership 22` as `Kc3Deployed.deployedParams`;
    `poleCondition_deployed` (proved from the rows and the wiring, not evaluated); `relation_of_sat_deployed` (cells
    satisfying the gates, copies and pins spell a secret of the statement: Keccak's gadget on the swapped roles, the
    Horner packing of the public words, the anchors).
  - **The claims** (`EndToEnd/PcsBridge`: `Kc3Claims.claimsAt_spec`, `Kc3Accepts.accepts_of_claims`,
    `Kc3Deployed.matches_ofCantor`): the three claims hold of tables only if F1's verifier accepts their polynomials.
  - **The composition**: `ComposePcs/Chain2.lean` (two roots, `roundsSound_of`), `SoundPcs` (the deployed run, three
    openings), `Soundness/Pcs*.lean` (the random-permutation transfer, the extraction, `knowledgeSoundness_of_matches`).
- **Completeness, under one evaluated check.** `E2ECompleteness.completeness_end (hW : Pcs.H.WiringCheck) :
  PcsQuotient.Completeness Pcs.deltaPcs` (`EndToEnd/Completeness/E2ECompleteness/PcsDone.lean`), `deltaPcs =
  (7·2^24 + 3)/2^192 + 2/2^256 + 2^-304 + rpmError 2^48`, `deltaPcs_lt : deltaPcs < 2^-163` (about `2^-165`): the
  degenerate challenges (`β = 0`, a cell's denominator, `γ = 0` for `b₂`, `t` a root of `claimsAt`'s denominators,
  `ρ` the conic's), the openings' proofs of work, the permutation as two random oracles. `WiringCheck` is the wiring's
  coefficient `n − 2` nonzero (`Index::new`'s assert; `γ = 0` then holds for at most one `α` a `β`), evaluated by
  `lake exe membership-wiring-check` (it holds: coefficient `2^24 − 2` is `17280478925055366306`); the kernel cannot
  run a transform of `2^24` points. The honest prover's tables are proved to hold F1's honest messages (the quotient
  `q = q₀ + b₂ E` on the coset of `4 n` points, `mulX`/`divX` the products and quotients by `x` in the novel basis,
  `Kc3Deployed.sat_honest` for the randomized cells). For the Statement's prover; the deployed Rust prover is trusted
  for completeness.
- **Zero knowledge of the protocol over any zero-knowledge PCS, with `PcsZeroKnowledge` its only hypothesis.**
  `PcsQuotient.EndToEnd.zeroKnowledge_of_pcs (pcs : PcsOps (OracleComp RandomPermutationOracles) Hd)
  (sim : PcsSimulator) : PcsZeroKnowledge pcs sim εpcs → ZeroKnowledgeWith pcs sim.s₀ (zkSimulator sim) sim.oracle
  (fun Q ↦ εpcs Q + εgroup1 + εslack + εfs₀)` (`EndToEnd/ZK/PcsGroup1Prob.lean`; the experiment
  `pcsExperiment pcs` and `ZeroKnowledgeWith pcs` in `Statement/PcsQuotient/Security.lean`, the simulator and
  `PcsZeroKnowledge` in `Statement/PcsQuotient/Zk.lean`), `εgroup1 = (9·2^64 + 42)·2^-192 ≤ 2^-124`,
  `εslack = 2^-127 + 27·2^-192 ≤ 2^-126` and `εfs₀ = 58 · δq L ≤ 2^-163` proved (`Group1.εgroup1_le`, `spanFail_le`,
  `εfs₀_le`, `fiatShamirUniform_closed`). The theorem is for the
  protocol whose two secret tables are committed and opened by the PCS `pcs`, any program of the model (coins and
  `π`, `π⁻¹`, no programming of `π`); `PcsZeroKnowledge pcs sim εpcs` says that protocol is within `εpcs Q` of its
  hybrid over the ideal PCS (roots uniform and independent of the tables, the tables' out-of-domain answers, the
  openings `sim.simOpen`'s, which see only the commitment and the claim and may program `π`): the EIP's ZK-WHIR
  assumption in the prover's use of the PCS, not a stand-alone PCS game. It is satisfiable:
  `PcsParam.pcsZeroKnowledge_idealOf` proves it with `εpcs = 0` for the model's ideal PCS `PcsOps.idealOf simO` (uniform
  roots, any opening program `simO` of the commitment and the claim) and `PcsSimulator.ofOpen simO`, the protocol's
  experiment over it being its hybrid (`pcsExperiment_idealOf`), so `zeroKnowledge_ideal simO` is zero knowledge over
  that PCS within `εgroup1 + εslack + εfs₀`, with no hypothesis (`EndToEnd/ZK/PcsIdeal.lean`,
  `EndToEnd/ZK/PcsGroup1Prob.lean`). That ideal PCS is hiding but not binding: it
  shows the hypothesis consistent, so the theorem has content; that a sound ZK-WHIR satisfies it is not proved
  ([`docs/LEAN_PORT.md`](../docs/LEAN_PORT.md)). **The deployed PCS is not an instance**:
  `realPcs` (leanVM's WHIR: Merkle roots of the tables' words, opened leaves in the clear) is not zero knowledge, and no
  theorem states zero knowledge for the deployed prover (`realExperiment = pcsExperiment (realPcs …)`); soundness,
  completeness and the EVM theorem are about `realPcs`. The revealed scalars are proved uniform off
  `εgroup1 + εslack` of the challenges (`Group1.revealedUniform_closed : RevealedUniform (εgroup1 + εslack) 0`), in two
  groups ([`PROTOCOL.md`](../docs/membership/PROTOCOL.md), "Zero knowledge"):
  - **group 1** (`Group1.group1Uniform : Group1Uniform εgroup1`, `EndToEnd/ZK/PcsGroup1*.lean`): `W`'s answer and `X`,
    `C`, `V + Y` are a constant plus a `K`-linear map of the 32 random words (`group1_eq`: each a sum over the cells,
    `W`'s weights `Π_b (1 + (1 + z_b) B(⌊i/2^b⌋))` and the values' the Lagrange weights `w₂₄(t)/(t + δ + B(i))`, from the
    novel basis by an interpolation identity on the grid of digits), uniform where that map is onto `E⁴`
    (`group1At_of_surj`). It is onto (`onto_of_good`) when `w₂(t) ∉ K`, `t² + θt ∉ K` (then the select/pass rows'
    `s`-words reach `X + C + (V + Y)`, the sum rows' `V + Y`, the `r`-words `C`, through `1/(s + γᵢ)`, `γᵢ ∈ K`
    distinct, three of which span `E` over `K` as `[E : K] = 3`) and `W`'s point avoids one value of each of 42
    coordinates' events and `|K|` values of three (each quarter's `C`-blind combination of `r`-words reaches `W`'s
    answer through a nonzero product of affine factors in `z₀ … z₅`; the halves' planes, then the two halves, are
    separated by `z₄`, `z₅`: a plane mapped into itself by `ρ ∉ K` would be an `E`-line). Each event fixes one
    coordinate given the others (`prEvent_hit`, resampling it), or makes `t` a root of a degree-4 or degree-2
    polynomial.
  - **group 2**: `T`'s answer, uniform given everything else through the quotient table's four slack words, whose
    weights depend on `T`'s out-of-domain point alone (`revealedUniform_slack`, `εslack`).
  The general `zeroKnowledge_pcs_closed` takes `RevealedUniform εr δr` itself, `zeroKnowledge_pcs_slack`
  `Group1Uniform ε1`. Single proof, the distinguisher's queries after it.
- **The EVM contract is the verifier.** `Evm.evm_accepts_iff_verifyWith` (`EndToEnd/Evm/Contract.lean`): on a
  statement's and proof's calldata (273 bytes, no selector), the contract's recorded graph (`Implementation/Graph.lean`:
  537 nodes, 39 output words, three claims checked declared), with the stored index commitment and what the block
  proves of a declared claim modelled by `pcsOpen` (`Evm/PcsOpen.lean`), accepts exactly when `PcsQuotient.verifyWith`
  accepts at π = Keccak-f[1600]; `Evm.evm_accepts_iff_exists`: over all calldata, the contract accepts exactly the
  calldata of an accepted proof. `Implementation/` proves the graph computes `reduce` (`run_calldata`).

## leanVM by recursion: the end theorems

The Keccak VM is leanVM `42422001` with leanVM `9d50c92a3`'s `SHA3` (one Keccak-f[1600] step a row). π1 is the
univariate PIOP for its statement, π1-rec4 its variant for the recursion (wide Fiat–Shamir draws); π2 (π2v4) proves that
π1-rec4's recorded verifier graph at π1's setup commitment accepts and that its three claims hash to the words the
transaction's frame of PCS claims declares; the contract runs π2's verifier (its seed over the three frame words) and
checks seven claims (π1's `C1`, `C2`, setup `F` as declared; π2's `W`, setup, and `Q`'s identity and pushes' claims),
each the EIP draft's PCS claim, opened alone by `WhirBridge.Pcs`'s transcription of `verify_claim`. The reference is
128 signatures: `UniKeccakSound.keccakRefShape` = `RecGraphKeccak.Pi1.keccak128`: heights `15 16 15 16 14 15`, memory
`2^20`, bytecode `2^18`; `C1` `2^27` words, `C2` `2^26`, the setup `2^23`; π2's `W` `2^24`, its setup `2^25`, `Q`
`2^28`.

- **The statement.** `KeccakArith.kvSoundness` (under `Admissible prog s` and `SentinelSafe prog`, a stack satisfying
  `KvHolds F prog s input q` represents a `KeccakVm.ValidExecution`), `KeccakArith.kvCompleteness` (an execution with
  at most `2^32` instructions of every opcode has an honest stack), `KeccakFlushes.flushesSha3_eq`; the block
  `KeccakFlock.keccakFlockSpec` (`step_of_holds`, `holds_gen`, `in_gen`) and its structured terminal
  (`Core.structuredTerminal_eq_bilinear`).
- **π1, knowledge soundness**, in one random permutation, for the explicit extractor `uniExtractorK`:
  `UniKeccakSound.uniKnowledgeSoundnessKeccak_closed` (at `keccakRefShape` and the deployed program IV; `≤ 2^-64` for
  `Q ≤ 2^64`, `2^-64.87` at `2^64`, 128.87 bits as `Q/ε`), `uniKnowledgeSoundnessKeccakRec3_closed` (π1-rec3,
  128.49 bits) and `uniKnowledgeSoundnessKeccakRec4_closed` (π1-rec4, the recursion's: `uniBound128 (2^35/|E|)`, at most
  `2^-64` at `Q ≤ 2^64`). The three openings are charged once at `269 · 2^-137` (`WhirBridge.Pcs.pcs_union_sound`).
- **π1, completeness**: `UniKeccakComplete.uniCompletenessKeccak_closed`, `uniCompletenessKeccakRec3_closed` and
  `uniCompletenessKeccakRec4_closed` (π1-rec4, the prover `Rec4.uniProverRec4RP`), for an explicit Lean honest prover, error `Prob.deltaK < 2^-169` (`deltaK_lt`), under `D.shape = keccakRefShape`,
  `D.programIv.length ≤ 2^16` and **`32 ≤ D.programIv.length`** (the deployed IV has 32 bytes).
- **π1-rec4's graph.** `RecGraphKeccak/Emitted.lean` is the π1-rec4 graph the Rust recorded (10,840 nodes, 59
  Keccak-256 calls, 10 `wide` nodes, 3 claims); `RecGraphKeccak.Sim.pi1GraphIsVerifierK4`, no hypothesis: for every
  permutation, the Lean recording `pi1GraphK4` computes π1-rec4's verifier (`UniKeccak.runWithK4`) off the merge
  hazard (`MergeHazardK4`: challenges 45 and 46); `GraphsAgreeK4` (`pi1GraphK4 = Emitted.graph`) evaluated;
  `hazard_probK`: at most `2^16` hazardous `t` per `p_0` (`2^-176`); `graphAtSetup` and
  `pi1GraphIsVerifierK4At`: the graph at every π1 setup commitment. π1-rec3's program and `pi1GraphIsVerifierK` are
  kept.
- **π2's circuit.** `RecCircuit.Compiled.compile_sound_end` (`EndStatement`: the statement port, the zero ports, and
  each `ClaimHash` port carrying the Keccak-256 of its claim's encoding); `RecGraphKeccak.pi1rec4K_end`,
  `pi1rec4K_claimHashes` at the emitted graph, π1's three claims hashed; the Lean compiler's circuit is the Rust's byte
  for byte (`rec-circuit-diff`, `rec-circuit-keccak`).
- **π2's PIOP** (`RecPiop`, π2v4): the copy argument, the identity's claim `I(t) = 0` with `I = D²H + xZDq + x²Z³G +
  xDR` and the layout lemma (`I = 0`, `D(0) ≠ 0` give `H = x h`, `Σ_V h = 0`, `h D + R = 0` on `V_m`), the pushes'
  claim, round-by-round sound (`Rounds.lean`).
- **π2v7's PIOP** (`RecPiop/{Pole,LZero,LinearCopy,Layout7,Rounds7,Numbers7}`, the night's LC-VP, `docs/night/rlcvp.md`;
  not yet wired into `RecStatement`/`RecCompose`, which state π2v4): the linear copy argument `Σ_V h = c(α)` with
  poles at the tags (`LinearCopy`: `residue_zero_iff`, `card_lcOK_le`: `(2N + 2 nP − 1 + Σ d_j)/|F|` over `(α, γ)`;
  the relation `Satisfies7` = π2v4's plus the holes zero), the layout lemma (`Layout7.lcOK_of_iPoly7`: `I = D²H + xZDA +
  x²Z³G + xDR = 0` forces `H(0) = 0`, `D h' = R` on `V_m`, `Σ_V h = c` with `h = h' + c L_0`, `L_0 = Z_V/x`, `LZero`;
  `I` of degree at most `4N + 1`), the rounds (`Rounds7.piop7`: errors `(2N + 2nP − 1 + Σd_j)/|F|`, `(4N + 1)/|F|`,
  `2^r/|F|`) and the bits (`Numbers7`: leanPCS's lists 157 / 148 / 170, the previous PCS's 153 / 140 / 162).
  In the recursion's composition: `RecStatement/Lemmas/{Push7,Verify7}` (π2v7's verifier arithmetic: `push_side7`, `cFrac7`,
  `CoreSpec.run7`, `checks_claims_iff7`, `checks_claims_iff_post27`; `RecPiop/Verifier7` the field algebra `claim7_iff`) and
  `RecCompose/Pi2V7` (`pi2Bound7`, `pi2Bound7_le_bits`, `pi2_rounds_le7`, `Pi2Facts7`, `Pi2Tables7`, `hbind7_of`,
  `pi2Piop7_post`, **`pi2Extraction7_of_layers`**), conditional on the Fiat–Shamir layer `Pi2FsLayer7` (not ported:
  `recSoundnessExperiment2` runs π2v4's verifier).
  Then the contract and experiment of π2v7 in `RecStatement` (`Verifier7`: the transcript `leanvm-rec-pi2v7`, `α, γ`, `κ', σ'`,
  `CoreSpec.claims7`; `Security7`: `contract7With` with six claims, `recSoundnessExperiment7`, `RecKnowledgeSoundness27`) and in
  `RecCompose` (`Pi2Run7`, `CallsPure7`: `declaredClaims7` proved; `Layers7`: `Pi2Layers7`, `pi2Exp7`, `pi2Extraction7_concrete`,
  **`recKnowledgeSoundness27_final`**: `RecKnowledgeSoundness27 D pi2Bound7` from `Pi2FsLayer7` at the concrete experiment,
  `Pi2Facts7`, `Pi2Tables7` and `Pi2CircuitAccepts7`). The Fiat–Shamir layer is ported (`Fs*7.lean`, namespace `RecCompose.V7`: `pi2FsLayer7_real_acc`), and the end-to-end reduction
  (`Reduction7`, `Part27`, `Couplings7`, `End7`, `Final7`): **`RealEnd7.recKnowledgeSoundnessReduction_end_fs7`**:
  `RecKnowledgeSoundnessReduction7 D pi2Bound7 ∧ pi2Bound7 Q ≤ 2^-64` at `D.Real`, from `Pi2Facts7` (rows of 16, `core`/`terms` =
  `Spec7.of cc`), `Pi2Tables7` at `V7.Pi2ClaimsHold7 D`, `Pi2CircuitAccepts7` and `GraphsAgreeK4`. Remaining: those three concrete
  instances for the compiled circuit (as `RealCircuit.lean` does for π2v4), the real deployment's data (`Data.lean` is D16v at π2v4:
  no π2v7/π2v8 or D8t constants; the end theorem is at `r = 4` because `Fs*7` hardcode D16v's `24`-byte/`2^24`/`16`-fold shapes), the
  evaluated checks at the new circuit, π2v7's completeness, and the Prop-premise corollaries.
  **π2v8** (`docs/night/rgas2.md`, deployed: π2v7 minus the setup constant `κ`) has its own chain, same shape: `RecPiop/Rounds8`
  (`pi2Rounds8`, `Post28`, `piop8`: `σ' = σ(t)` deterministic, `κ(t)` the verifier's), `RecStatement/{Verifier8,Security8}`
  (`kappaAt`, `Spec8`, `run8`, `claims8`, `stackVars8`, the σ-alone setup `setupStack8`/`setupTreesWith8`, `contract8With`,
  `recSoundnessExperiment8`), `RecCompose/{Pi2V8,Fs*8}` (`Pi2Facts8`, `Pi2Tables8`, `Pi2Acc8`, `pi2Exp8`; the Fiat–Shamir layer
  `V8.pi2FsLayer8_real_acc`, at the deployed D16v data and `hk : kentsOf = []`). The effective constants (formula constants folded
  into `κ` on the PIOP side, `Checked.constFree` at width 4) enter only through `Pi2Tables8.kappa_eq`; `Pi2Facts8` has no
  `Pi2SetupColumns` (the setup no longer holds `κ`). Known model issue: `RecStatement.oodRead 24 = true` makes the contract read
  the 24-variable setup's out-of-domain point off Keccak-256, while `setupOod8` computes the answer at `WhirBridge.Pcs.oodPoint`
  (soundness unaffected; the setup commitment's completeness in the model would need `setupOod8` at the Keccak-derived point).
  **Rows of 8 and the constants**: `RecStatement/Data8.lean` (generated by `lean_statement_keccak.rs`'s `keccak_statement_data8_is_current`:
  D8t, π2v8, formulas with their constants), `Real8`, `Fs*83` (`RecCompose.V83`), `Final83`, **`RealEnd83.recKnowledgeSoundnessReduction_end_fs83`**
  (the π2v8 end theorem at `r = 3`, `D.Real8`). The model of the verifier is on the **effective κ**: `Spec8.of` strips the
  formulas' constants (`Circuit.stripConst`) into `effKents = kentsOf ++ pairConsts` (the sum `w_m(t) Σ_i c_i/(t + ω_i)` is the
  Rust's `Σ_p I_p(t) c_p`: not a Lean-checked identity but the model's definition, the effective-κ view `toPiop.kappa i = κ_i +
  formula constant at i`); `kappaAt_eq` (`Lemmas/Kappa8`) proves `kappaAt = κP(t)` from the entries, `Pi2V8c.kappa_eq_of_entries`.
  **`RealEnd83.recKnowledgeSoundnessReduction_end_fs83'`** (`Pi2Facts83`: `Pi2Facts8` with `core`, `terms`, `kents` fixed to
  `sp8`'s, so `hcore`, `hterms`, `hkents` hold by definition; `hk` in the form `kentsOf (D.circuitAt r) = []`). Remaining there: `hk`,
  `Pi2Facts83` (spec, pub7, scale_ne, valid, shape, public limbs), `Pi2Tables8`, `Pi2CircuitAccepts8`, `GraphsAgreeK4`.
  **Why the rest is not discharged** (`rec-view-check8`). The first run (lean-facts83) compiled at the default `logWidth := 4`
  (D16v; `ViewCheck8` omitted the argument), hence 63 formulas, 176 pairs and 22,050 `κ` entries. **Corrected** (lean-compiler8,
  AMD EPYC 9575F, 2026-12-19, `ViewCheck8` passes `3`; compile 955 s, every `validB` part true): the Lean compiler at
  `lw := 3` on π1-rec4's
  graph gives `logN` and `logRow` equal to `Data8`'s, reads 3/3, calls and `hashed` equal, **0 `κ` entries (the Rust's D8t has
  none: step 1, constants from ones, was already ported by `konst`/`Constants`)**, 40 formulas against 42, 85 pairs against 119, 99
  public terms against 99 but not equal. The remaining distance is the leanPCS layer (`k4` rows are not in D8t: they went with
  D16v): (a) the `bit+xor` region (`units::Bools::bit_fused`, `Sponge::fused`/`close_fused`: a later block's free bit XORs at its
  own slot, 2 positions a bit instead of 4) is one more formula-set and its selector pairs; (b) `K320` payloads
  (`Sponge::k320`: two Keccak-256 sharing the claim's whole blocks, the second reading `copies` of the shared state) and
  five-limb `claimHash` ports (`PAYLOAD_WORDS`, `Source::ClaimHash` limbs at tags `4 + 5i ..`) in place of one Keccak-256 and four
  limbs (`Compile.lean`'s claims loop, `limbs4`); also the claim encoding itself is version 1's (a 32-byte root, length `8 * (82 + 24 n)` in
  `Compile.lean`) against leanPCS's 40-byte root (`pcs_claim::lean_pcs::claim_len(n)`). Porting (b) touches `Templates.keccak256Lanes` (a state-sharing
  `absorb`), `Sponge.lean`'s `sponge_out`/`sponge_digest` (a K320 record: two chained sponges), `ClaimHash.lean`'s `claimHash_port`
  (Keccak-256 of the encoding becomes `K320`), and downstream the four-limb views (`ViewDefs`, `Facts`, `FsDefs*8`'s
  `length_claimHash = 32`, `Pi2Witness`); (a) touches `Check`'s region checks and the XOR lemmas of `Gates`. None of it was
  done: each step needs its soundness lemmas and a 16-minute view-check run (955 s compile now).
  Not done: discharging `Pi2Facts8`/`Pi2Tables8`/`Pi2CircuitAccepts8` for the compiled D8t circuit from `compile_sound_end {lw := 3}`
  (the view check at the new circuit and `pubOfC`-style facts), the `setupOod8` model issue, completeness.
  The earlier note on π2v8 (π2v7's statements cover it):  the circuit has
  `κ = 0` (or `κ(t)` computed by the verifier from `κ`'s sparse entries, equal to `κP(t)`), the setup commits `σ` alone, and its
  claim is `σ' = σ(t)` at `t`'s digits with no setup `ρ` round; that implies `Pi2Tables7.claims`'s setup conjunct
  `κ' + ρσ' = κ(t) + ρσ(t)` (given `κ' = κ(t)`), so `piop7`, `sound_two7` (whose setup case then disappears) and the bound are
  unchanged; only `Verifier7`'s transcript name, the setup claim's point and value, and the stack variables would change.

### The recursion's end theorems

Statements in `RecStatement/Security.lean` and `Reduction.lean`, proofs in [`RecCompose/`](RecCompose/README.md).
π2's circuit computes π1-rec4's Fiat–Shamir with the real Keccak-f[1600], while π1-rec4's theorems are in the
random-permutation model, so the end theorems meet at Keccak-f[1600].

```lean
theorem RecCompose.recKnowledgeSoundness_reduction_real (prog : KeccakVm.Program)
    (hprog : RecGraphKeccak.Pi1.keccak128.logBytecode = prog.logSize) (hg : RecGraphKeccak.GraphsAgreeK4)
    (hd : DigestChecked) (hs : SetupRootChecked) (hiv : IvChecked) :
    RecKnowledgeSoundnessReduction (realDeployment prog hprog) pi2Bound ∧
      ∀ Q ≤ 2 ^ 64, pi2Bound Q ≤ (2 : ℝ≥0∞)⁻¹ ^ 64
```

- **Knowledge soundness as an explicit reduction, no Fiat–Shamir or collision-resistance premise**: Pr[the contract
  accepts ∧ `recExtractor` finds no `KvHolds` witness] ≤ `pi2Bound Q` + Pr[`pi1Adversary` breaks π1-rec4 at
  Keccak-f[1600]] + Pr[`hazardAdversary` hits the merge hazard] + Pr[`collisionAdversary` outputs a Keccak-256
  collision], the three adversaries explicit (the adversary, then π2's extractor; same query count). `pi2Bound`:
  π2's Fiat–Shamir and the seven openings, charged once (`WhirBridge.Pcs.UnionO.pcs_union_sound_oracle`), `Q`'s two
  claims bound to one table by its out-of-domain answer (`RecCompose.qOodBinding`, `2^-156` a query): `2^-64.93` at
  `2^64`, 128.93 bits as `Q/ε`. `recExtractor` decodes `W`, reads π1's stream off the first candidate on which
  π1-rec4's graph at the setup commitment accepts with claims hashing to the declared ones, then runs `uniExtractorK`;
  π1's claims being named by their hashes, a candidate whose claims differ from the declared ones is a Keccak-256
  collision (`collisionCoupling`).
- **Completeness**: `RecCompose.recCompleteness_end` (`CompleteCouplings`): `RecCompletenessWith D (composeProver D P1
  P2) (δ1 + δh + δ2)` from π2's part `RecCompleteness2 D P1 P2 δ2`, `Pi1CompletenessKeccak δ1`,
  `Pi1HazardKeccakHonest δh`. Proved for it: π1's prover in the recursion, `RecCompose.Pi1K.pi1Rec4ProverK` (π1-rec4's
  Lean prover, its Fiat–Shamir over Keccak-f[1600], its trees and openings over `π`), and the four facts π2's part takes
  of it (`pi1ProverFactsK4`: over `π` it is its two-call program, disciplined, at most `2^47` blocks, every hash input
  shorter than `2^26` bytes); `pi1CompletenessKeccak_iff4` and the random-permutation reading of `Pi1CompletenessKeccak`
  (`pi1CompletenessFs4_rpm`, `deltaK < 2^-169`, from `uniCompletenessKeccakRec4_closed`); π2's Lean prover agrees with
  the Rust's on 3/3 vectors and the contract accepts its proof off `BadCopy`, `BadT`, `BadRho` at the real deployment
  (`RecCompose.Pi2E.pi2_accepts_real`, its witness and π1's openings from π1-rec4's graph verifier accepting); π2's
  error (`Pi2Sim.recCompleteness2_pi2_closed`: `RecCompleteness2` for π2's Lean prover, `delta2Closed ≤ 2^-164`, about
  `2^-164.4`; the copy argument's `2N|E|²` bad triples, `t`'s `10N + 1` bad points, `ρ`'s one, `α`'s and `t`'s inputs
  fresh, the proofs of work, the permutation as random oracles). **The end theorem**:

  ```lean
  theorem RecCompose.Pi1K.recCompleteness_real (prog) (hprog) (hg : GraphsAgreeK4) (hd : DigestChecked)
      (hs : SetupRootChecked) (hiv : IvChecked) (δ1 δh : ℝ≥0∞)
      (h1 : Pi1CompletenessKeccak (realDeployment prog hprog) (pi1Rec4ProverK _) δ1)
      (hh : Pi1HazardKeccakHonest (realDeployment prog hprog) (pi1Rec4ProverK _) δh) :
      RecCompletenessWith (realDeployment prog hprog)
        (composeProver _ (pi1Rec4ProverK _) (realPi2Prover prog hprog hg hd hs hiv)) (δ1 + δh + 2⁻¹ ^ 164)
  ```

  for the composed Lean provers (the deployed Rust provers are trusted for completeness); `h1` and `hh` are about the
  honest π1-rec4 run at the real Keccak-f[1600] (the Fiat–Shamir heuristic for one fixed honest prover; `h1`'s
  random-permutation reading is proved at `deltaK < 2^-169`).
- Also `recKnowledgeSoundness2_final` (π2's part alone) and the Prop-premise corollary `recKnowledgeSoundness_final`,
  whose premises `Pi1FsKeccak`, `Pi1HazardKeccak`, `Keccak256CR` are **false as stated** for unbounded adversaries
  (they grind Keccak-f[1600] offline): read them as the Fiat–Shamir heuristic and collision resistance.
- **Evaluated, not proved** (the hypotheses of `recKnowledgeSoundness_reduction_real`): `GraphsAgreeK4`
  (`RecGraphKeccakTest/Pi1Check.lean`), `DigestChecked`, `SetupRootChecked` (`rec-real-check`), `IvChecked` over
  `(roots, iv)` at the reference setup commitment and the reference, zero and all-ones IVs (`rec-real-check`,
  `rec-view-check`), assumed elsewhere.

**What the recursion's hypotheses and model amount to.** (a) `IvChecked` is in effect an **assumption** where the
theorems use it: they apply it at π1's setup commitment as the honest setup computes it over `π`, which is almost never
the reference commitment `realRoots`, and `ivCheck` is evaluated only at `realRoots` × three IVs (reference, zero,
all-ones); its uniformity in the IV and in the setup commitment is assumed (plausible: the commitment enters the
compiled circuit only through π1's contract IV and the hashed `F` claim's root and answer words; `PatchChecked`, not
proved, would give the IV half). (b) **The frame of PCS claims is modelled as the declared claims themselves**: the
contract model reads the claims, not Keccak-256 payloads it would match against them, so Keccak-256's collision
resistance on the frame's payloads (π2's four claims included) is built into the model; the reduction's
`collisionAdversary` covers only the in-circuit hash of π1's three claims. (c) `DigestChecked` and `SetupRootChecked`
pin the model's `σ`, `κ` to the deployed contract's constants; they carry no proof weight. (d) There is no Lean
differential run of π2's verifier against the Rust's (its outputs, the claims' points and values and `all`, on the real
proof): π2's Lean prover is tested against the Rust's (3/3 vectors), and the contract's bytecode equals the Rust
verifier by the Rust's tests, but the Lean verifier's agreement with the Rust verifier rests on the transcription and
on `RecStatement/Data.lean` being the Rust's data.

## Trusted, tested, not covered

| | Membership | Recursion |
|---|---|---|
| Trusted | the Lean kernel and three axioms; Keccak-f[1600] a random permutation, Keccak-256 its sponge; mumbai's definitions (Keccak, the model, `verifyStackedOpening`, the decoders, its plain WHIR prover); for v5z's deployed zero knowledge, ChaCha12's pseudorandomness under the KDF's key (the deployed coins are proved read from the keystream at distinct positions and zero knowledge proved with an ideal stream: `V5z.End.deployed_coins`, `zeroKnowledge_plainWhir_stream`; computational ZK) | the same; the deployed Rust provers for completeness |
| Tested against the Rust (the previous PCS's Rust: the last runs, before 2026-12-18; the runners do not read leanPCS's outputs) | v5z: `Statement5` (`membership-v5z-differential`: 143 reductions, 36 honest and tampered proofs at `2^13` rows, the small13 and toy circuits' commitments, 4 peelings, 50 ChaCha12 streams; the honest prover at `2^13` and `2^17` rows on 3 vectors, its KDF key, stream and proof accepted, and its three openings the Rust's `open` exactly, every scalar, row word and digest of their raw form, 9/9; all agreeing, 11 min 46 s on an AMD EPYC 9355P, the `2^17` prover 10 min of it; with `--full`, the membership circuit's commitment, peelings and 18 proofs at `2^22` rows too, 257 vectors without the prover's line in 4 min 30 s; and the honest prover at `2^22` rows, the membership circuit's size, on one vector: its stream, its proof accepted and its three openings the Rust's exactly, agreeing, 5 h 51 min on the EPYC, 2026-12-18), the padded wiring's two transcriptions (`membership-sigma-agree`), bytecode = graph (`graph5_lean_is_current`, which now writes leanPCS's graph: `Evm5` to adapt); the superseded protocol (main `7e6d353c`, now frozen vectors): the Statement (`membership-differential`: 121 reductions, 18 honest and tampered proofs at `2^17` rows, the small, toy and membership circuits' commitments, all agreeing); the Statement's prover (the reduction's stream at `2^17` rows, and its proof accepted); the circuit's rows and σ (`kc3-dump-circuit`, SHA-256 `7b73dc3b…`); bytecode = graph (`graph_lean_is_current`, `Implementation/Diff.lean` on 1000 calldata); `FIELD_MUL` = `mulE` by vectors; version 1's `pcs_claim::verify` (removed) = `pcsOpening` (`WhirBridge/Test/CheckPcs.lean`, frozen) | π1's verifier (`UniKeccakTest/Runner.lean`: 134/134 verifier and 14/14 terminal vectors, the real π1-rec4 proofs among them); the verifier's tables, the block's rows and terminal, `sha3Step`; the circuit compiler on π1-rec4's graph (`rec-circuit-diff`, `rec-circuit-keccak`: the Rust's circuit byte for byte; `padCounts` on 202 cases); π2's Lean prover on 3/3 vectors (roots, IV, stream); `RecStatement/Data.lean` is what the Rust emits (`keccak_statement_data_is_current`); the bytecode is π2's Rust verifier by the Rust's tests (`parity`) |
| Evaluated, not proved | v5z: `WiringCheck5` (completeness's and zero knowledge's one hypothesis, `membership-v5z-wiring-check`; (P5z) and the row count are proved, `membership-p5z-check` evaluates (P5z) too); the superseded protocol: `WiringCheck` (completeness's hypothesis, `membership-wiring-check`) | `GraphsAgreeK4`, `DigestChecked`, `SetupRootChecked`, `IvChecked` (at the reference setup commitment and three IVs) |
| Not covered | both lines: leanPCS, the deployed PCS (the theorems are over PCS claim version 1); v5z: zero knowledge's bound below `2^-89` (the grinding of `λ` on the reductions' calls); simulation-extractability in the fully programmable notion (a challenge proof verified through programmed edges: weak not proved, strong false; `SE5` proves it with the challenge proof verified without them); the RPM theorems and the EVM one do not formally compose; `StatementBinds` (immediate, not proved); pruned Merkle paths | the model gap (π1-rec4 in the RPM, π2's circuit at Keccak-f[1600]); `PatchChecked` and `IvChecked` at other setup commitments; other shapes than the reference; no Lean differential run of π2's verifier |

## Libraries

| Library | What |
|---|---|
| [`Statement`](Statement/README.md) (`PcsQuotient`) | the superseded membership protocol: definitions and end statements only |
| `EndToEnd` | the Lake workspace; libraries `Soundness`, `E2ECompleteness`, `ZK`, `Evm` (membership end theorems), `PcsBridge` (the claims as F1's verifier), `Bridge`, `Shared` (shared with the leanVM line) |
| [`Kc3`](Kc3/) | F1 of the superseded protocol: the reduction as polynomials, its three rounds, the Cantor instance |
| `Kc3Circuit` | F0 of the superseded protocol's circuit: its rows and wiring, the pole condition, the relation, the honest cells, the dump test |
| `Circuit`, `Field` | the previous protocol's circuit (its Keccak definitions are the leanVM line's); `F192` |
| [`QuotientSecurity`](QuotientSecurity/README.md) | the previous protocol's F1 and F0 (their generic parts serve `Kc3`; the leanVM line imports them) |
| `QuotientRpm` | F4a: the reduction's Keccak-256 chain, ROM then RPM |
| [`WhirBridge`](WhirBridge/README.md) | F2: the PCS claim (version 1) and the layout openings, under mumbai's WHIR soundness |
| [`Compose`](Compose/README.md), `ComposePcs`, `SoundPcs` | F4b: the composition with real commitments; the deployed protocol's two-root chain (`ComposePcs/Chain2.lean`) and run (`SoundPcs`) |
| `Completeness` | the previous protocol's completeness layers the leanVM line imports |
| `Implementation` | F5: the contract's recorded graph and its interpreter |
| `Lv42` | leanVM `42422001`'s instruction set, machine, tables and M3 instance (from leanerVM `f0393df4`) |
| [`KeccakVm`](KeccakVm/README.md) | the Keccak VM's instruction set and relation `KvHolds` |
| [`KeccakArith`](KeccakArith/README.md), `KeccakFlushes` | the arithmetization's soundness and completeness; the `SHA3` flushes |
| [`KeccakFlock`](KeccakFlock/README.md) | the Keccak-f block `keccakFlockSpec` and its terminal |
| [`UniStatement`](UniStatement/README.md), `UniSound`, [`UniComplete`](UniComplete/README.md) | the univariate verifier's generic layers: statement, soundness, honest prover |
| `FlockSound` (`FlockSoundUni`), `Heap` | Flock's verifier soundness; the product heap |
| [`UniKeccak`](UniKeccak/README.md) | π1's verifier at the Keccak VM, and its statements |
| [`UniKeccakSound`](UniKeccakSound/README.md), [`UniKeccakComplete`](UniKeccakComplete/README.md) | π1's knowledge soundness; its honest prover and completeness |
| [`RecGraph`](RecGraph/README.md), [`RecGraphKeccak`](RecGraphKeccak/README.md) | recorded graphs (π1-rec4's `wide` nodes); π1-rec4's and π1-rec3's graph = verifier, the hazard |
| [`RecCircuit`](RecCircuit/README.md), `RecPiop` | π2's circuit compiler (π1-rec4's `wide` nodes, hashed claims); π2's PIOP (π2v4) |
| [`RecStatement`](RecStatement/README.md) | π2's verifier (π2v4), the contract's seven claims, the recursion's end statements |
| [`RecCompose`](RecCompose/README.md) | their proofs |
| `V5z` | v5z's end theorems restated (`V5z.End.*`) with their axiom checks |
| `V5zCore` | v5z's shared interfaces: abstract `K ⊂ E`, the level-0 view of a plain WHIR opening, the masked layouts, Theorems 1 and 5 as statements, `Kc5`'s wiring and (P5z), the transcript order, the prover's randomness |
| `Kc5`, `Kc5Cantor` | v5z's F1: cleared numerators, the linear copy argument, the merge by `Y³ ∉ K`, the peeling (P5z), the rounds; on the Cantor basis at the deployed size |
| `Kc5Circuit` | v5z's F0: the padded wiring, the half-domain labels, the relation, the honest cells, (P5z) by structure, the row count; the dump test `kc5-dump-circuit` |
| `ComposePcs5`, `PcsBridge5`, `SoundPcs5`, `Soundness5` | v5z's two-root chain, its claims as F1's decision, the deployed composition, knowledge soundness end to end |
| `ZkAlg`, `PlainView`, `WhirView`, `MerkleHide`, `Coupling` | plain WHIR's view: the Frobenius and trace, Lemma 4; the level-0 view linear; what one honest opening shows; level 0's Merkle data in the RPM; the coupling of two masked views |
| `MaskHA`, `MaskKer`, `MaskBad`, `N2Claims` | Lemma 3 (`W`'s `h, a` layout), Lemma 6 (`T`'s kernel layout), the bad coins' share, (N2) at v5z's claim points |
| [`PlainZkTable`](PlainZkTable/README.md) | Theorems 1 and 5: one plain WHIR opening of a masked layout hides the data beyond the claim |
| `Zk5Reveal`, `Zk5FS` | the revealed values uniform by the padding rows; v5z's Fiat–Shamir phase |
| [`ZK5End`](ZK5End/README.md) | zero knowledge over plain WHIR: the simulator, the hybrid chain and its three steps, the bound; with a pre-proof phase; for several proofs |
| `SE5` | simulation-extractability, the challenge proof verified without programmed edges: the experiment (`SE5/Defs.lean`), the record of the calls, the coupling of the private emulation (`ZK5End`'s `close_core`), the reduction to knowledge soundness (`V5z.SE.simulationExtractable`) |
| `Evm5` | the v5z contract is v5z's verifier (on the previous PCS's graph; not yet adapted to leanPCS's) |
| `Statement5` (`PcsQuotient5`) | v5z (`docs/membership/V5Z.md`) transcribed from `crates/membership/quotient/src/v5z`: the half-domain wiring and `peel`, the index, the masked layouts (proved equal to `V5zCore`'s `haLayout`, `kerLayout` and their points: `Bridge.lean`), the reduction to three claims (`reduceWith5`, transcript `membership-v5z` in `V5zCore.transcript5`'s order), the verifier, the honest prover (`proveWithPcs5`) and its randomness (ChaCha12 under a Keccak-256 KDF, `Random.lean`); differential-tested (`membership-v5z-differential`) against the previous PCS's Rust |

## Building

**v5z**: `sh formal/v5z-build.sh` builds every v5z library by name, the v5z executables and `V5z`
(the end theorems, `#guard_msgs` on their axioms; `Evm5` and `V5z` on the previous PCS's graph); then the runners: `lake exe membership-v5z-differential v5z.txt`
(the vectors of `crates/membership/quotient/examples/v5z_statement_vectors.rs`, which now writes leanPCS's openings and
roots: the runner reads the previous PCS's, from git history, until adapted), `lake exe kc5-dump-circuit OUT`
(against `examples/dump_v5z_circuit.rs`), `lake exe membership-p5z-check`, `lake exe membership-sigma-agree`,
`lake exe membership-v5z-wiring-check` (`WiringCheck5`, about 20 minutes; `RUN_CHECKS=1 sh formal/v5z-build.sh` runs
it after the build).

On a Linux machine with at least 48 GB of RAM (AGENTS.md, "Lean builds"; copying the repository there, leave out
`.lake` and `.packages`), once per project, `lake update && lake exe cache get` (the dependencies are cloned into
`formal/.packages`, shared by every project of `formal/`; nothing is linked):

```sh
cd formal/EndToEnd
systemd-run --scope -p MemoryMax=12G lake build Soundness E2ECompleteness Evm ZK      # membership end theorems
systemd-run --scope -p MemoryMax=12G lake build Kc3 Kc3Circuit PcsBridge SoundPcs ComposePcs Implementation \
  PcsQuotient                                                                          # their layers
systemd-run --scope -p MemoryMax=12G lake exe membership-wiring-check                 # WiringCheck
systemd-run --scope -p MemoryMax=32G lake exe membership-differential vectors.txt     # statement_vectors (removed): from git history
systemd-run --scope -p MemoryMax=12G lake exe kc3-dump-circuit OUT                    # against dump_circuit's
systemd-run --scope -p MemoryMax=48G lake exe membership-v5z-differential v5z.txt     # v5z: vectors of the previous PCS (git history)
systemd-run --scope -p MemoryMax=12G lake exe membership-v5z-wiring-check             # v5z's WiringCheck5 (about 20 min)
systemd-run --scope -p MemoryMax=12G lake build KeccakVm KeccakArith KeccakFlushes KeccakFlock UniKeccak UniKeccak.Fits \
  UniStatement.KeccakTables UniKeccakSound UniKeccakComplete RecGraphKeccak RecCircuit rec-circuit-keccak RecStatement \
  RecPiop RecCompose                                                                   # the leanVM line
systemd-run --scope -p MemoryMax=12G lake env lean ../RecGraphKeccak/RecGraphKeccakTest/Pi1Check.lean   # GraphsAgreeK4
systemd-run --scope -p MemoryMax=16G lake exe rec-real-check               # DigestChecked, ivCheck at three IVs
systemd-run --scope -p MemoryMax=16G lake exe rec-real-check --setup-only  # SetupRootChecked
systemd-run --scope -p MemoryMax=12G lake exe rec-view-check               # viewCheck
```

A build of many libraries at once runs many `lean` processes, each mapping several GB of imported `.olean`s; under a
memory cap, limit lake's workers (`LEAN_NUM_THREADS=3 lake build …`).

`#guard_msgs` in each library checks the axioms. The differential tests' commands are in the package READMEs. Their
inputs are the Rust's outputs: now leanPCS's, which the runners read only once the Lean is adapted (Status); the
superseded protocol's generators are removed (their last outputs come from git history).

## Remaining

0. **leanPCS.** Both lines on the deployed PCS: WHIR's proofs at 160 bits with fold grinds and 40-byte digests,
   leanPCS's tables, the claim's bytes and seed (`WhirBridge`), the roots' two scalars and `K320` payloads
   (`Statement5`, `ComposePcs5`, `Evm5`, the leanVM line's contract model and circuit), `T`'s masks at `r = 9`
   (`MaskBad`, `MaskKer`, `N2Claims`), the fold grinds' calls in `ZK5End`, π2v5's circuit (`k4` rows, fused bit+XOR
   units, five-limb ports, the `K320` fork); then `Evm5` on leanPCS's graph (`graph5_lean_is_current` and
   `keccak_graph_lean_is_current` restored) and the differential runners reading the Rust's current outputs ([`docs/membership/V5Z160.md`](../docs/membership/V5Z160.md)
   §9, [`docs/leanvm/rec/LEANPCS.md`](../docs/leanvm/rec/LEANPCS.md) §3).
1. **The model gap.** π2's circuit computes π1-rec4's Fiat–Shamir with the real Keccak-f[1600]; π1-rec4's theorems are
   in the random-permutation model, so the soundness reduction's π1 and hazard terms and the two completeness premises
   are left to the Fiat–Shamir heuristic for Keccak-f[1600], its collision term to Keccak-256's collision resistance.
2. **The evaluated checks** are Props checked by running Lean, not kernel proofs: membership's `WiringCheck5` (v5z)
   and `WiringCheck` (superseded); the
   recursion's `GraphsAgreeK4`, `DigestChecked`, `SetupRootChecked`, `IvChecked`. `IvChecked` (over π1's setup
   commitment and IV) is evaluated at the reference commitment's three IVs and assumed at the others:
   `IvUniform.ivChecked_of_patchChecked` reduces it, at each commitment, to `PatchChecked`, not proved (a relational
   simulation of about 1,200 lines of the builder).
3. **Other shapes**: π1's closed bounds are at the reference shape.
4. **Membership (v5z)**: `WiringCheck5` by a kernel proof; zero knowledge's floor `2^-89` (`V5z.End.zkBound_le'`:
   the grinding of `λ` charged on the reductions' calls after the tested table's commitment;
   [`ZK5End/README.md`](ZK5End/README.md), "The theorem"); zero knowledge for many proofs (`ζMulti` is vacuous past
   `k = 2^32`); simulation-extractability in the fully programmable notion (`docs/membership/V5Z.md` §4.1). The
   superseded protocol: `WiringCheck` by a kernel proof, zero knowledge with a pre-proof phase or for several proofs,
   simulation-extractability. Both: a few lemmas duplicated between the soundness and completeness lines
   (`Soundness/PcsVH*.lean`, `tableEval_eq_mle`, `tau_systemL`).
5. Declarations in the shared libraries that no end theorem uses (the previous protocol's F1 and F0 in
   `QuotientSecurity`, its layout openings in `WhirBridge`, `Compose`'s `knowledgeSoundness_deployed_rust`,
   `ComposePcs`'s four-root chain, `formal/Circuit`): still built, as the leanVM line imports them.
