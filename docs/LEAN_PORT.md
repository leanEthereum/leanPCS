# The Lean port

Both lines are ported **as they were deployed on the previous PCS**. `formal/` states and proves the **membership**
protocol, v5z ([`membership/V5Z.md`](membership/V5Z.md): three claims on two commitments and the circuit's, zero
knowledge over plain WHIR; [`../formal/README.md`](../formal/README.md), "Membership (v5z): the end theorems"; the plan
and its work packages: [`LEAN_V5Z_PLAN.md`](LEAN_V5Z_PLAN.md)) and the **recursion**
([`leanvm/rec/SPEC-REC.md`](leanvm/rec/SPEC-REC.md): π2v4 over π1-rec4, π1's three claims hashed in π2's circuit, the
copy sum forced by `Q`'s layout; "leanVM by recursion: the end theorems"), both on PCS claim version 1. The deployed
code (membership v5d and π2v10 on leanPCS, each the PIOP contract of a leanPCS proof frame returning `pcs_statement`,
[`night/eipfaithful.md`](night/eipfaithful.md)) has no end-to-end Lean theorem: it rests on tests. This is what each port leaves; the
intermediate protocols of `866ba889` were never ported.

**Both ports are over the previous PCS.** The theorems are about PCS claim version 1 (leanVM `c445e3d5`'s WHIR at 128
bits, Keccak-256 trees, 32-byte roots, `keccak256` payloads). Since 2026-12-18 the Rust opens with leanPCS (leanVM
`10a632c8`, vendored in `crates/upstream`: 160 bits, SHAKE256-320 trees, 40-byte roots, fold grinds) and version 1's
Rust is removed. Until the Lean is adapted ([`membership/V5Z160.md`](membership/V5Z160.md) §9,
[`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md) §3): everything builds, `Evm5` and `V5z` on the previous PCS's
contract graph (restored 2026-12-18), and the Rust's checks of the checked-in graphs against the deployed ones are
ignored (`graph5_lean_is_current`, `keccak_graph_lean_is_current`); the differential runners do not read the Rust's
current outputs; `WhirBridge`'s executed check is frozen with version 1.

## Membership (v5z)

Ported (`zk-with-basic-WHIR`, over the previous PCS), gathered in `formal/V5z` (`V5z.End.*`, `formal/v5z-build.sh`
builds every v5z library):
knowledge soundness with no hypothesis (`V5z.knowledgeSoundness`, `ksBound5_le`: 126 bits as `Q/ε`), the contract =
the verifier (`Evm5.evm_accepts_iff_verifyWith`), (P5z) and the row count proved from the circuit's structure
(`Kc5Deployed.p5z_deployed`, `Kc5Circuit.usedR_eq_count`), completeness (`V5z.End.completeness`, `≤ 2^-166`) and
zero knowledge of the deployed prover over plain WHIR with no `PcsZeroKnowledge` hypothesis
(`V5z.End.zeroKnowledge_plainWhir`: within `(Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123` for `Q ≤ 2^64`,
about `2^-89 + Q · 2^-119`, 119 bits as `Q/ε`; all three steps of its hybrid chain proved), both under one
hypothesis, `WiringCheck5` (the `b` correction's denominator a nonzero quadratic in `α`), evaluated by
`lake exe membership-v5z-wiring-check` (it holds). Zero knowledge is about one proof, the distinguisher's queries
after it, and with a pre-proof phase (`V5z.End.zeroKnowledge_plainWhir_pre`: `Qpre` calls before the proof, the
statement and witness chosen from them; the bound at `N = Q + Qpre`, constant `2^-109`), and for several proofs
under one `π` (`V5z.End.zeroKnowledge_plainWhir_multi`: up to `k` proof requests interleaved with the calls, the
simulations sharing one state; `k` times the pre-proof bound at `N = 2 Q + k · 2^32`, constant `2^-108`: about
`k² · 2^-87 + k · Q · 2^-118`, `2^-38` at `k = 2^20`, `Q = 2^60`, vacuous past `k = 2^32`; the 119 bits as `Q/ε` are for
one proof).
Simulation-extractability is proved with no hypothesis, the challenge proof verified without the simulator's
programmed edges (`V5z.End.simulationExtractable`: `(Q + k · 2^31 + 2^23) · 2^-126 + 2^-234`, `k` simulated proofs).
Completeness and zero
knowledge are stated for one coin sampler and one prover run (`V5z.End.samplers_eqd`,
`completeness_shared`); the deployed coins (ChaCha12 under a Keccak-256 KDF, `RunCoins.ofKey`) are proved read from the
keystream at distinct positions (`deployed_coins`, `enc_injective`, `deployed_prove`) and the deployed prover zero
knowledge with an ideal stream (`zeroKnowledge_plainWhir_stream`), so deployed zero knowledge rests only on ChaCha12's
pseudorandomness under the KDF's key (computational, outside the model).
What remains:

- **leanPCS**: WHIR's proofs at 160 bits with fold grinds and 40-byte digests, leanPCS's tables, the claim's bytes
  and seed, the roots' two scalars (`Statement5`, `ComposePcs5`, `Evm5`), `T`'s masks at `r = 9` (`MaskBad`,
  `MaskKer`, `N2Claims`), the fold grinds' calls in `ZK5End`; then `Evm5` on leanPCS's graph (`graph5_lean_is_current`
  restored) and the differential runner.
- **`WiringCheck5`** by a kernel proof (the kernel cannot run the transforms of `2^24` points it takes).
- **Zero knowledge's floor** `2^-89`: the grinding of `λ` charged on the reductions' calls after the tested table's
  commitment (`formal/ZK5End/README.md`, "The theorem").
- Simulation-extractability in the fully programmable notion: a challenge proof verified through the simulator's
  programmed edges (weak not proved, strong false; [`membership/V5Z.md`](membership/V5Z.md) §4.1). With the challenge
  proof verified without them it is proved, with no hypothesis (`V5z.End.simulationExtractable`, `formal/SE5`). The
  superseded protocol lacks a pre-proof phase, several proofs and simulation-extractability.

## Membership, superseded (`pcs-quotient-kc3`)

Ported (`lean/membership`); its Rust is removed ([`HISTORY.md`](HISTORY.md)), its theorems stay built. What remained:

- **The PCS's zero knowledge.** Zero knowledge is proved for the protocol over any PCS `pcs` with
  `PcsZeroKnowledge pcs sim εpcs` its only hypothesis (`zeroKnowledge_of_pcs`; the revealed scalars' uniformity,
  `Group1Uniform` included, is proved: [`membership/PROTOCOL.md`](membership/PROTOCOL.md), "Zero knowledge"). That
  hypothesis is stated in the protocol's experiment (the protocol over `pcs` against its hybrid over the ideal PCS) and
  is satisfiable (the model's ideal PCS, `εpcs = 0`; hiding but not binding, so it shows the hypothesis
  consistent, not that a sound PCS meets it). Not done: a stand-alone PCS zero-knowledge game
  implying it, and a ZK-WHIR PCS proved to meet it; the deployed openings (plain WHIR) do not.
- **`WiringCheck`** (completeness's evaluated hypothesis: the wiring's coefficient `n − 2` nonzero) by a kernel proof.
- Deduplication between the soundness and completeness lines (`Soundness/PcsVH*.lean` copy
  `E2ECompleteness.Pcs{WithHash,Duplex,Cost}`; `tableEval_eq_mle`, `tau_systemL`).

## leanVM

Ported over the previous PCS (branch `lean/leanvm`: `lean/pi2`, `lean/pi1-rec4`, `lean/pi2-witness`, `lean/pi2-circuit` merged): π1-rec4's
verifier, graph = verifier at every setup commitment, knowledge soundness (`uniKnowledgeSoundnessKeccakRec4_closed`) and
completeness (`uniCompletenessKeccakRec4_closed`); π2v4's statement and verifier (`RecStatement`, `Data.lean`
regenerated), PIOP (`RecPiop`), the compiler (`RecCircuit`, identical to the Rust's on π1-rec4's graph;
`RecGraphKeccak.pi1rec4K_end`, `pi1rec4K_claimHashes`), the contract model, π2's Fiat–Shamir layer and tables, and
**`RecCompose.recKnowledgeSoundness_reduction_real`** at the real deployment of version 1 (`pi2Bound ≤ 2^-64` at
`Q ≤ 2^64`, 128.93 bits; not the deployed π2v5). For completeness: π2's Lean prover (3/3 vectors agree with the Rust's), `Pi2E.pi2_accepts_real` (the contract
accepts its proof off `BadCopy`, `BadT`, `BadRho`, its witness and π1-openings hypotheses discharged:
`Pi2W.pi2WitnessExists_real`, `Pi2W.pi1Openings_of_verifierH`, `Pi2W.nonhole_real`), π1-rec4's prover in the
recursion (`Pi1K.pi1Rec4ProverK`: its Fiat–Shamir over Keccak-f[1600], its trees and openings over `π`) with the four
facts π2's completeness takes (`Pi1K.pi1ProverFactsK4`), and the random-permutation reading of
`Pi1CompletenessKeccak` (`Pi1K.pi1CompletenessFs4_rpm`, `deltaK`), π2's completeness error (the probability layer
`Pi2Prob*`, `Pi2Alpha*`, `Pi2Sim*`, `Pi2TFresh*`, `Pi2RhoFresh`, `Pi2Holds3`, `Pi2Chain`, `Pi2Run*`, `Pi2Closed`:
`Pi2Sim.recCompleteness2_pi2_closed`, `delta2Closed ≤ 2^-164`) and **`RecCompose.Pi1K.recCompleteness_real`** at the
real deployment (`δ1 + δh + 2^-164`, the premises `Pi1CompletenessKeccak δ1`, `Pi1HazardKeccakHonest δh` at
Keccak-f[1600]). The π2v3 and π1-rec3 files of `RecCompose` are retired.

Left:

- **leanPCS**: the contract model and the circuit with 40-byte roots and `K320` payloads (π2v5's `k4` rows, fused
  bit+XOR units, five-limb ports, the `K320` fork in the sponge), the openings at leanPCS's soundness, π1's stack
  floor `2^16` (`UniStatement/Stacks.lean` keeps version 1's `2^15`; no real stack reaches either); `RecGraphKeccak/Emitted.lean`, `RecStatement/Data.lean` and the runners' inputs regenerated
  ([`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md) §3, §5).
- **The evaluated checks** at other setup commitments and IVs (`IvChecked` over `(roots, iv)`; `PatchChecked`).

## Lean-facing files

The Rust's writers write the deployed protocols, now on leanPCS; the Lean states the previous PCS, so the outputs
that carry roots, openings or payloads are ahead of the Lean until it is adapted. The PCS-independent ones (the
circuits' wiring) are current. The writers of the superseded membership protocol and of PCS claim version 1 are
removed; their last outputs come from git history (not committed).

| writer | Lean file | state |
|---|---|---|
| `crates/membership/evm/src/lean5.rs` (`graph5_lean_is_current`, ignored since v5d) | `formal/Evm5/Evm5/Graph.lean` | v5c's contract in the previous PCS's claim form; v5d's contract (proof frame, statement returned) is not what `Evm5` states |
| `crates/membership/quotient/examples/v5z_statement_vectors.rs` | `formal/Statement5`'s `membership-v5z-differential` | leanPCS's roots and openings; the runner reads version 1's raw form: to adapt |
| `crates/membership/quotient/examples/dump_v5z_circuit.rs` | `formal/Kc5Circuit`'s `kc5-dump-circuit` | v5z's padded wiring (current) |
| (removed with the superseded protocol's Rust) `crates/membership/evm/src/lean.rs` | `formal/Implementation/Graph.lean`, `Implementation/Diff.lean`'s inputs | the superseded graph: 537 nodes, 39 output words, three claims (frozen, no generator left; `Evm5` imports `Implementation`) |
| (removed) `crates/membership/quotient/examples/statement_vectors.rs` | `formal/Statement`'s `membership-differential` | the superseded protocol's streams and claims (from git history, main `7e6d353c`) |
| `crates/membership/quotient/examples/dump_circuit.rs` | `formal/Kc3Circuit`'s `kc3-dump-circuit` | the circuit's rows and σ (the circuit v5z pads) |
| (removed) `crates/membership/quotient/tests/{whir_bridge_vector,whir_large_params}.rs`, `crates/pcs_claim/examples/lean_vector.rs` | `formal/WhirBridge/Test/CheckPcs.lean`'s input | version-1 PCS claims (frozen: version 1's Rust removed; last at `11a5b539`) |
| `crates/leanvm/rec/tests/lean_statement_keccak.rs` (`keccak_statement_data_is_current`, ignored: slow) | `formal/RecStatement/RecStatement/Data.lean` | **π1-rec4's** circuit on the previous PCS (last regenerated 2026-11-11, not for leanPCS) |
| `crates/leanvm/rec/tests/lean_graph_keccak.rs` | `RecGraphKeccak/Emitted.lean` | **π1-rec4's** on the previous PCS (`GraphsAgreeK4` holds there); the Rust's check `keccak_graph_lean_is_current` is ignored until the Lean states leanPCS |
| `crates/leanvm/univariate/tests/lean_keccak_vectors.rs` | `UniKeccakTest/Runner.lean`'s input | π1-rec4's vectors too (`keccak_rec4`, the real `keccak{128,}_rec4.txt`), now leanPCS's proofs (40-byte roots) |
| `crates/leanvm/rec/tests/lean_circuit_keccak.rs` (`keccak_pi1_rec4`) | `RecCircuit`'s `rec-circuit-diff`, `rec-circuit-keccak` | **π1-rec4's** (identical to the Rust's on the previous PCS; π2's circuit now hashes each of π1's claims with `h40("leanPCS-claim", ·)`) |
| `crates/leanvm/rec/tests/lean_pi2_prover.rs` | `RecCompose`'s `RecComposeTest/Pi2Prover.lean` | **π2v4's** (3/3 vectors agreed on the previous PCS) |

**Lean comments** of the leanVM line cite the design documents by their names at `f96a7938` (`SPEC-FLOCK.md`,
`SPEC-POINTS.md`, `flock/KECCAK.md`); [`HISTORY.md`](HISTORY.md), "Old document names", maps them. Update them with
the port.

**Legacy layers still built** that no end theorem uses, kept because the leanVM line imports them: WhirBridge's
version-2 layout openings (`ours_sound`, `ours_sound_public`, the `Large*` layout parts), `Compose`'s
`knowledgeSoundness_deployed_rust` and its `Deployed*`, `Claims.lean`, the previous protocol's F1 and F0
(`QuotientSecurity`, `formal/Circuit`), `ComposePcs`'s four-root chain, `Statement`'s `Opening.lean` and
`LayoutsProver.lean`.
