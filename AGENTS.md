# AGENTS.md

Notes for contributors (people and agents): what the implementation adds to the design note in
[`README.md`](README.md), where things are, what is proved, tested and measured, what remains, provenance and
licensing, and the conventions. The build and test commands are below ("Build and test"); the design documents,
in [`docs/README.md`](docs/README.md); superseded protocols and figures, in [`docs/HISTORY.md`](docs/HISTORY.md).

## Status (2026-12-18)

- **The Rust** is the deployed system: the membership protocol **v5z** of [`docs/membership/V5Z.md`](docs/membership/V5Z.md)
  (the half domain, three claims on two commitments and the circuit's, **zero knowledge over plain WHIR**: masked
  layouts of `W` and `T` and random padding rows, no zero-knowledge PCS), **on leanPCS** since 2026-12-18
  ([`docs/membership/V5Z160.md`](docs/membership/V5Z160.md): leanVM's 160-bit PCS at `acec1409`, a git dependency,
  `lean_pcs_verifier` the reference verifier, our prover emitting its bytes; 40-byte `K320` frame payloads; v5z's own
  transcript and PIOP unchanged, at 128 bits), and the recursion of
  [`docs/leanvm/rec/SPEC-REC.md`](docs/leanvm/rec/SPEC-REC.md) (π2v4 over π1-rec4, π1's three claims hashed in π2's
  circuit, the copy sum forced by `Q`'s layout). Each change was reviewed adversarially (soundness, zero knowledge, the contract against the verifier, the
  prover's unsafe code and determinism) before it was merged. The provers' speedups
  ([`docs/PERF_PROVER.md`](docs/PERF_PROVER.md)) change no proof. The previous membership protocol
  ([`docs/membership/PROTOCOL.md`](docs/membership/PROTOCOL.md), transcript `pcs-quotient-kc3`: zero knowledge only
  over a zero-knowledge PCS) is superseded and its Rust removed ([`docs/HISTORY.md`](docs/HISTORY.md)); v5z has not
  yet had its adversarial review.
- **The Lean**: `formal/` states and proves both deployed lines: v5z (knowledge soundness with no hypothesis, the
  contract = the verifier, completeness and zero knowledge over plain WHIR under one evaluated hypothesis,
  `WiringCheck5`; simulation-extractability with the challenge proof verified without the simulator's programmed
  edges, no hypothesis, `formal/SE5`) and the recursion (π2v4 over π1-rec4); `formal/V5z` gathers v5z's end theorems (`V5z.End.*`). The
  superseded membership protocol's proofs stay in `formal/` and build (v5z's and the leanVM line's proofs import parts
  of them). What the port leaves: [`docs/LEAN_PORT.md`](docs/LEAN_PORT.md). **v5z's theorems are about v5z on the
  previous PCS** (leanVM `c445e3d5`'s WHIR, Keccak-256 trees, 32-byte roots, 128 bits): the Lean does not yet model
  leanPCS, the deployed membership proof's PCS ([`docs/membership/V5Z160.md`](docs/membership/V5Z160.md) §9).

## What the implementation adds to the design note

- **The out-of-domain answer binds a root to one table**, as the EIP draft has it ([`docs/PCS_CLAIM.md`](docs/PCS_CLAIM.md)).
  leanVM's WHIR takes no out-of-domain sample at its first commitment, so a root alone binds only to a list of tables
  (the level-0 lists leanerVM certifies: 87,315 at `2^15` words down to 3,564 at `2^28`). The commitment's answer
  `ood = f(z)`, `z` derived from the root by Keccak-256, singles one out except with probability
  `Q · C(L, 2) · n / 2^192` (at least 156 bits as `Q/ε`; `WhirBridge.Pcs.ood_binding_rom`), so claims on one
  commitment are opened, aggregated and proven separately, one opening a claim.
- **The opening's Fiat–Shamir seed** is the claim alone: leanPCS's transcript starts from `SHAKE256-320(PCS_claim)`
  (`lean_pcs_verifier::claim_seed`). Version 1's form (the IV `keccak256(PCS_claim)`, a zero public digest, the root as
  the proof's first two scalars) is the one `formal/WhirBridge` proves sound (`WhirBridge.Pcs.pcs_sound`); its Rust is
  removed.
- **The Fiat–Shamir states need not be in the header**, given the two points above.
- **The forward-compatibility upgrade by one Schwartz–Zippel point** needs the new commitment to bind one table: the
  out-of-domain answer gives it.
- **Zero knowledge over plain WHIR, no zero-knowledge PCS** (the EIP assumes ZK-WHIR; the membership proof does not
  need it). The openings are leanVM's WHIR as is (Merkle roots, opened leaves in the clear); what is committed hides
  the witness ([`docs/ZK_PLAIN_WHIR.md`](docs/ZK_PLAIN_WHIR.md), [`docs/membership/V5Z.md`](docs/membership/V5Z.md)
  §4): `W` in the `h, a` masked layout (`2^26` words, Theorem 1), `T` in the kernel layout with partner lanes (`2^28`,
  Theorem 5), and 315,689 random padding rows that make the revealed `X, C, Y, V` uniform
  ([`docs/membership/V5Z_HIDING.md`](docs/membership/V5Z_HIDING.md)). The price: two more revealed elements
  (+3,072 gas) and `W` at `2^26` instead of `2^24`; the prover's time is unchanged. Each masked commitment is opened
  once (Security notes).

## Where things are (`crates/`)

Both lines use Keccak-256 Fiat–Shamir, and both contracts check that their transaction declares their claims, as the
EIP draft has it: a claim's payload in the transaction's frame of PCS claims (an EIP-8288 dependency verification
frame of scheme `PCS_SCHEME`), which the contract reads with EIP-8141's `FRAMEPARAM` and `FRAMEDATALOAD`, the frame's
index being the last byte of calldata. Every commitment and opening is a PCS claim (`crates/pcs_claim`: a root and an
out-of-domain answer, one point per claim, one opening per claim), **leanPCS**'s in both lines (`pcs_claim::lean_pcs`,
40-byte roots, payload `K320(claim)`, `evm_link::declared_lean_claims`). PCS claim version 1 (32-byte roots, payload
`keccak256(claim)`) is removed (2026-12-18).

**Zero-knowledge Merkle membership** (depth 32, Keccak-256), the protocol **v5z**, reduced to three PCS claims by
eight field elements, as in leanVM's `flock::quotient` but on a circuit of one χ gate on bits (3,878,615 of 2^22 rows,
the public values packed into eight pinned `K`-words), relabelled on the half domain; zero knowledge with plain WHIR
openings by what is committed; design: [`docs/membership/V5Z.md`](docs/membership/V5Z.md). It is the one membership
prover: the earlier protocol ([`docs/membership/PROTOCOL.md`](docs/membership/PROTOCOL.md)) has no Rust left.

- `crates/membership/quotient`: the circuit (`circuit::membership`), and v5z (`v5z`): its circuit on the half domain,
  index, layouts, prover and Rust verifier (`v5z::verifier::reduce`); openings (`opening`): two commitments with
  out-of-domain answers (the witness `W` in its masked layout; the quotient table `T` in its kernel layout) and three
  one-point claims. Shared: `domain`, `ntt` (the prover's transforms: AVX-512, AVX2 or NEON lanes), `half`, `poly`
  (the prover's novel-basis kernels), `scalar` (the verifier's scalar and channel), `transcript`, `statement`. The
  `v5z::index::Index` keeps what every proof reads (σ on the quotient's coset, the correction's coefficients).
- `crates/membership/evm`: the verifier as EVM bytecode, run on revm with `FIELD_MUL` (10 gas), EIP-8141's
  `FRAMEPARAM` and `FRAMEDATALOAD`, and a mock frame of PCS claims (`PcsFrame`). ABI and deployment in `v5z.rs`:
  no selector, 336 bytes of packed arguments (two 40-byte roots), then the frame's index; the circuit's commitment
  (40-byte root and out-of-domain answer, as two words `root[0..32]`, `root[32..40] || ood`) is a constructor argument
  kept in storage slots 0 and 1, which a fixed owner may change (`setIndexCommitment`). It fails closed: the named frame
  must be a dependency verification frame whose first byte is `PCS_SCHEME`, and its payloads `0 .. 2` the claims'
  40-byte `K320`, in order; calls with value, other calldata lengths and degenerate proofs revert.

**leanVM proofs on the EVM, by recursion**: a leaf aggregate of leanXMSS signatures by leanVM's Keccak VM (commit
`9d50c92a3`: leanVM `42422001` with a `SHA3` table, one Keccak-f step a row). Its commitments, openings and claims
are **leanPCS**'s (`pcs_claim::lean_pcs`: 40-byte roots, `K320` frame payloads; its PIOPs and transcripts stay at
128 bits): [`docs/leanvm/rec/LEANPCS.md`](docs/leanvm/rec/LEANPCS.md).

- `crates/leanvm/univariate` (π1): a univariate PIOP for the Keccak VM's statement (two proof commitments and one setup
  commitment, the bus as a grand product in a committed heap, every identity checked at one point, Flock on the
  Keccak-f block, one point claim per commitment), its verifier (`verifier::reduce`, generic over the scalar: on `E` the
  Rust verifier, on the recorder's symbol the graph `contract` compiles), its contract and its prover (`prover/`).
  Variants: `KECCAK_MAIN`; `KECCAK_REC3` (π1-rec3, the inner proof the Lean states); `KECCAK_REC4` (π1-rec4, the
  deployed inner proof: the challenges no message separates drawn from one Keccak-f, 106 Keccak-f in its transcript;
  no contract of its own). Design: [`docs/leanvm/univariate/`](docs/leanvm/univariate/) (`SPEC.md`, `FLOCK.md`,
  `KECCAK.md`, `PROVER.md`).
- `crates/leanvm/rec` (π2): a univariate SNARK of π1-rec4's verifier (`leanvm_rec::PI1`) minus its openings: the
  recorded verifier compiled into π2's circuit (`circuit`, D16v, `2^24` positions; π1's three claims hashed in it; the
  witness replayed per proof from a plan made once per circuit, `circuit::plan`), π2's PIOP (π2v4, transcript
  `leanvm-rec-pi2v4`) and its contract (`pi2`), which runs π2's verifier and checks π1's three and π2's four claims
  declared. Design: [`SPEC-REC.md`](docs/leanvm/rec/SPEC-REC.md), [`PI2.md`](docs/leanvm/rec/PI2.md).
- `crates/leanvm/statement` (`leanvm_statement`): the VM's tables, flushes and constraints, Flock's verifier and the
  Keccak-f block's structured terminal, the Keccak-256 chain, the EVM recorder, code and machine, the workloads.
- `crates/leanvm/gf2_linear`: the prover's GF(2)-linear maps.
- `crates/vendor/flock-42422001` (`flock`): leanVM `42422001`'s Flock prover on `c445e3d5`'s `primitives`, `parallel`
  and `pcs`, with the Keccak-f block (`src/keccak.rs`) and the univariate-skip zerocheck (`src/zerocheck/skip.rs`).
- **The reference workload is 128 signatures**: `leanvm_rec::REFERENCE` = `leanvm_statement::shapes::reference()`
  (memory `2^20`, bytecode `2^18`), `contract::SetupRoots::REFERENCE`, and the real π1-rec4 proof
  `crates/leanvm/univariate/tests/vectors/keccak128_rec4.txt` (π1-rec3's: `keccak128_rec3.txt`).

**Shared.** `crates/pcs_claim` (the PCS claims, their commitments and openings: `lean_pcs`, leanPCS by our prover,
checked by `lean_pcs_verifier`; the commitments' machinery at the root); `crates/evm_link` (the compilation and assembly into one
contract, the claims' wire formats and checks, and with the feature `machine` the EVM the contracts run on in tests:
the membership contract, 4,977 B, and π2's, 14.5 KB, fit EIP-170; π1's own, about 86 KB,
does not and is built only to test it against its Rust verifier); `crates/vendor/leanvm-c445e3d5` (leanVM's
`primitives`, `pcs`, `parallel`, `allocator`: the provers' fields, hashes, pool, WHIR and jemalloc,
[`crates/vendor/README.md`](crates/vendor/README.md)); leanVM `acec1409`'s `verifier` (as `leanvm_verifier`),
`fiat_shamir_prover` and `bench_harness`, git dependencies; `params/` (WHIR's, π1's and π2's soundness bits);
`formal/` (the Lean 4 proofs, [`formal/README.md`](formal/README.md)).

## Numbers

The single home of the current figures; how they are measured: [`docs/PERF_PROVER.md`](docs/PERF_PROVER.md). Provers:
medians of five interleaved runs of `bench.sh` on 8 physical cores of an idle AMD EPYC 9355P (2026-11-11; the
membership prover, v5z, re-measured alone the same way on 2026-12-18). Gas is
transaction gas without the 21,000 base (EIP-7623) and without the frame's per-frame costs; the EIP draft's PCS gas is
5,000 a transaction with claims and 1,000 a claim, in the floor.

| | ZK Merkle membership (v5z) | leanVM by recursion (128 signatures) |
|---|---|---|
| Prover | **1.08 s** (reduction 0.58 s, openings 0.49 s), 4.34 GiB: on leanPCS, `bench.sh`'s membership benchmark alone (`cargo bench -p quotient --bench membership`, `LEANVM_NUM_THREADS=8`, `taskset -c 0-7`), median of five runs on idle h4, 2026-12-18, interleaved with the previous PCS's prover (`2bec254f`: 0.995 s, 3.98 GiB), not with leanVM's; on h2 (AVX2, 8 P-cores) 2.58 s (2.44 s) | **2.41 s** trace → π1-rec4 → π2 and openings on leanPCS (π1-rec4 0.90 s, its openings 0.20 s, π2 0.76 s, π2's four openings 0.55 s), 15.8 GB: the pipeline, median of five runs interleaved with the previous PCS's (2.38 s, 15.3 GB) on h4, 8 threads, 2026-12-18 ([`LEANPCS.md`](docs/leanvm/rec/LEANPCS.md)) |
| The EIP's prover column (+ 0.1 s a claim) | 1.4 s | 3.0 s |
| Calldata | 337 B (3 zero) | **593 B** (2 zero; two 40-byte roots) |
| Gas without the frame | 16,305 execution (334 `FIELD_MUL`); the PIOP's frame alone 21,661 (its standard binding) | 34,345 execution; standard 43,809 (the EIP's PIOP column), floor 37,952 |
| Claims | 3 | 7 (π1's 3, π2's 4) |
| With the frame and the PCS gas | **37,312** (1 + 40 B a claim: 121 B, 8,000; floor-bound: 64 · (337 + 121) + 8,000; standard 31,597); 34,752 on the previous PCS | **67,936** (1 + 40 B a claim, `K320` payloads: 281 B; `pcs_gas` 12,000 on both sides; the floor binds, standard 60,293) |
| Deployment | 4,977 B of code, 1,173,668 gas | one contract, 15.5 KB |

- Membership verifier: reduction 0.04 ms, openings 9 ms (424.0 / 386.7 / 474.5 KiB: the witness's, the circuit's
  and `T`'s, leanPCS's bytes; 301.9 / 277.6 / 334.9 KiB on the previous PCS). The gas:
  `cargo test --release -p evm -- --ignored --nocapture gas_report` ([`V5Z160.md`](docs/membership/V5Z160.md) §6); the
  superseded protocol's figures: [`docs/HISTORY.md`](docs/HISTORY.md).
- leanVM at 400 signatures (the real proof, leanPCS): 593 B, 42,605 execution; standard 52,021, floor 37,952; 68,481
  with the frame and the PCS gas (`tests/pi2_real.rs`, `real_end_to_end`). π2's circuit fills 98.1% of `2^24` at 128 signatures
  and 99.6% at 400, π1's three claims hashed into their `K320` payloads (D16v's plane 4 makes a fifth of the D values,
  a later block's free bit XORs at its own slot: [`LEANPCS.md`](docs/leanvm/rec/LEANPCS.md) §3); a larger shape would
  hash fewer, the last dropped first ([`SPEC-REC.md`](docs/leanvm/rec/SPEC-REC.md) §2.4.6).
- π1 alone as a contract (the main line, 128 signatures, leanPCS): 8,081 B calldata, 232,243 execution, 3 claims;
  standard 361,179, floor 517,184 (`keccak_gas_report`).
- Capacity: π2's `2^24` positions hold π1-rec4 at 400 signatures with its three claims hashed (99.6%); leanPCS commits
  up to `2^32` words, so π1's `C1` no longer stops at `2^28` (about 470 signatures before,
  [`docs/leanvm/univariate/KECCAK.md`](docs/leanvm/univariate/KECCAK.md)).
- Soundness at 128 signatures, as `Q/ε` with the openings charged at WhirBridge's `269 · 2^-137` a query
  (`params/`): membership about 126 bits (`V5z.End.ksBound_le`: `(Q + 2^22) · 2^-126 + 2^-378` for `Q ≤ 2^64`;
  zero knowledge about 119 bits as `Q/ε`, `V5z.End.zkBound_le'`: `(Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123`,
  about `2^-89 + Q · 2^-119`); π1 128.93 (main line), π1-rec4 128.79, π2 128.93, the recursion 127.86
  (WHIR charged twice: [`SPEC-REC.md`](docs/leanvm/rec/SPEC-REC.md) §5). The leanVM line on leanPCS (its openings at
  `2^-160` a query, its lists): π1-rec4 139.61, π2 147.88, the recursion 139.61 bits, the PIOPs' narrow batch
  challenges the limit ([`LEANPCS.md`](docs/leanvm/rec/LEANPCS.md) §5; the Lean states the previous PCS).

## What is proved and tested

**The Lean describes the membership proof on the previous PCS.** Since 2026-12-18 the deployed membership proof opens
its claims with leanPCS (160 bits, SHAKE256-320 trees, 40-byte roots, fold grinds, `K320` payloads, 337 B calldata,
`T`'s masks at `r = 9`); `formal/`'s v5z theorems below are about v5z on leanVM `c445e3d5`'s WHIR (128 bits,
Keccak-256 trees, 32-byte roots, 321 B calldata, `r = 8`), and its Lean-facing vectors (`Evm5`'s graph,
`membership-v5z-differential`'s inputs) are now leanPCS's, which those runners do not read until the Lean is adapted
([`docs/membership/V5Z160.md`](docs/membership/V5Z160.md) §9). leanPCS's openings are checked by `lean_pcs_verifier`
(leanVM's Rust, its own reference), not by our Lean.

- **Proved in Lean** (sorry-free, on `propext`, `Classical.choice` and `Quot.sound` only;
  [`formal/README.md`](formal/README.md) has the theorems and their hypotheses; `formal/V5z` restates v5z's under
  `V5z.End.*`). Membership, of the deployed protocol (v5z): **knowledge soundness with no hypothesis**
  (`V5z.knowledgeSoundness`: `ksBound5 Q ≤ (Q + 2^22) · 2^-126 + 2^-378` for `Q ≤ 2^64`, about 2^-62 at 2^64
  queries, 126 bits as Q/ε; the three WHIR openings at 26, 24 and 28 variables proved under mumbai's, the binding of
  `W`'s and `T`'s lists, the chain at `2^-164` a query; the pole condition (P5z) proved of the circuit by its structure,
  `Kc5Deployed.p5z_deployed`; `Y³ ∉ K`; the rounds' error ≤ 2^-166); **its contract = its verifier**
  (`Evm5.evm_accepts_iff_verifyWith`, 321 bytes of calldata, what the block proves of a declared claim modelled by
  `pcsOpen`); **completeness under one evaluated check** (`V5z.End.completeness`: the honest prover rejected with
  probability at most `2^-166`, given `WiringCheck5`: the `b` correction's denominator a nonzero quadratic in `α`,
  evaluated by `lake exe membership-v5z-wiring-check`); **zero knowledge of the deployed prover over plain WHIR, with
  no `PcsZeroKnowledge` hypothesis** (`V5z.End.zeroKnowledge_plainWhir`, by `ZK5End`'s hybrid chain: `realPcs`, the
  masks and padding words uniform, against the explicit simulator `simulator5` in the programmable random-permutation
  model), **its one hypothesis the same evaluated `WiringCheck5`**, within `(Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195
  + 2^-123` for `Q ≤ 2^64` (`V5z.End.zkBound_le'`: about `2^-89 + Q · 2^-119`, `2^-55` at `2^64` queries, 119 bits as
  Q/ε; the floor is the grinding of `λ` charged on the reductions' calls). All three steps are proved: the revealed
  scalars (`V5z.End.stepReveal`: `X, C, Y, V` uniform by the padding rows with the row count `usedR = 3,878,615` in
  the kernel, `W`'s and `T`'s out-of-domain answers uniform over their masks, the simulator's challenge phase;
  `εReveal ≤ 2^-124`), `T`'s opening and `W`'s (Theorems 1 and 5 with the claim point chosen after the commitment,
  lifted to v5z). Its scope: one proof, the distinguisher's queries after it, the statement and witness fixed before
  the permutation. **With a pre-proof phase** (`V5z.End.zeroKnowledge_plainWhir_pre`, `ZeroKnowledgeWith5Pre`, the
  same one hypothesis): the distinguisher first makes `Qpre` calls of `π`, `π⁻¹`, then chooses the statement and
  witness from their answers (a pair outside the relation gives `false` in both worlds), receives the proof and makes
  `Q` more calls; within `(N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-109`, `N = Q + Qpre ≤ 2^64`
  (`V5z.End.zeroKnowledge_plainWhir_pre_exists`); it contains the one-proof statement (`V5z.End.zeroKnowledge_of_pre`).
  **For several proofs under one `π`** (`V5z.End.zeroKnowledge_plainWhir_multi`, `ZeroKnowledgeMulti5`, `ZK5End/MultiDefs.lean`, the same one hypothesis): the distinguisher interleaves its calls of `π`, `π⁻¹` with up to `k` requests for proofs of statements and witnesses of its choice (a pair outside the relation answered `none` in both worlds), each answered by the deployed prover with fresh coins, or in the ideal world by `simulator5`, all simulations sharing one `progOracle` state; within `k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)`, `N = 2 Q + k · 2^32 ≤ 2^64` (`V5z.Multi.ζMulti`; a hybrid over the proofs, each step the pre-proof theorem, the later simulated proofs' programming kept privately in its post-proof phase). **Simulation-extractability** (`V5z.End.simulationExtractable`, `simulationExtractable_exists`, `formal/SE5`, **no hypothesis**): an adversary given the index commitment interleaves at most `Q` calls of `π`, `π⁻¹` with at most `k` requests for simulated proofs of statements of its choice (any statement, no witness, answered by `simulator5`; every call answered by `progOracle` from one state); it wins if the verifier accepts its statement and proof, **none of the verifier's calls is answered by a programmed edge**, and the straight-line extractor `extractor5` finds no witness from the setup's evaluations and the record of the experiment's calls of `π`, `π⁻¹` (the adversary's, the simulator's own and the verifier's, without those a programmed edge answered; no programmed edge, coin or fake table of the simulator); no freshness is asked; within `(Q + k · 2^31 + 2^23) · 2^-126 + 2^-234` for `Q + k · 2^32 ≤ 2^63` (the private emulation of the programming is a knowledge-soundness adversary of `Q + k · Csim + QV` calls). Not covered: the fully programmable notion, where the challenge proof may verify through a programmed edge: strong simulation-extractability fails there (a simulated proof's index opening can be re-proved), weak is not proved ([`V5Z.md`](docs/membership/V5Z.md), §4.1). Completeness and zero knowledge
  are stated for one sampler and one prover run (`V5z.End.samplers_eqd`, `completeness_shared`). The deployed coins
  (ChaCha12 under a Keccak-256 KDF, `RunCoins.ofKey`) are proved read from the keystream at distinct positions, the
  deployed proof the theorems' proof of the words read (`V5z.End.deployed_coins`, `enc_injective`, `deployed_prove`),
  and the deployed prover zero knowledge with an ideal stream at the same bound
  (`V5z.End.zeroKnowledge_plainWhir_stream`); deployed zero knowledge is computational only through ChaCha12's
  pseudorandomness under the KDF's key. Superseded, kept
  building: `V5z.zeroKnowledge_plain` and the `StartBoundW`/`ProverStartT`/`RestCostT`/`RestIdealT` route.
  The superseded
  protocol (`pcs-quotient-kc3`, [`docs/HISTORY.md`](docs/HISTORY.md)) keeps its theorems: knowledge soundness with no
  hypothesis (`Soundness.knowledgeSoundness`, 126.4 bits), completeness under `WiringCheck`, zero knowledge over any
  zero-knowledge PCS (`zeroKnowledge_of_pcs`, `PcsZeroKnowledge` its hypothesis), its contract = its verifier.
  The leanVM line, of the deployed protocols: the Keccak VM's statement, the Keccak-f
  block, π1's knowledge soundness (≤ 2^-64 at 2^64 queries) and completeness (< 2^-169, given a program IV of 32 to
  2^16 bytes), π1-rec4's verifier (differential-tested on the real proofs),
  recorded graph = verifier at every setup commitment, and knowledge soundness (`uniKnowledgeSoundnessKeccakRec4_closed`);
  π2v4's PIOP, circuit compiler (identical to the Rust's on π1-rec4's graph) and contract model; **the recursion's
  knowledge soundness at the real deployment as an explicit reduction** (`RecCompose.recKnowledgeSoundness_reduction_real`:
  `pi2Bound ≤ 2^-64` at 2^64 queries, 128.93 bits, plus π1-rec4's break at Keccak-f[1600], the merge hazard and a
  Keccak-256 collision for three explicit adversaries), its hypotheses the evaluated checks (`GraphsAgreeK4`,
  `DigestChecked`, `SetupRootChecked`, `IvChecked`). Read them plainly: `IvChecked` is in effect an assumption where
  the theorems use it (at π1's honest setup commitment, almost never the reference one; `ivCheck` is evaluated at the
  reference commitment and three IVs only, its uniformity in IV and commitment assumed); `DigestChecked` and
  `SetupRootChecked` only pin the model to the deployed constants; the frame of PCS claims is modelled as the declared
  claims themselves, so Keccak-256's collision resistance on the frame's payloads (π2's four claims included) is built
  into the model, the reduction's collision adversary covering only the in-circuit hash of π1's claims; π2's Lean
  verifier is not differential-tested against the Rust verifier ([`formal/README.md`](formal/README.md)). The
  recursion's completeness: π1-rec4's completeness (`uniCompletenessKeccakRec4_closed`, < 2^-169); π1-rec4's Lean
  prover in the recursion (`RecCompose.Pi1K.pi1Rec4ProverK`, its Fiat–Shamir over Keccak-f[1600]) with the four facts
  π2's completeness takes of it (`pi1ProverFactsK4`) and the random-permutation reading of the premise
  `Pi1CompletenessKeccak` (`pi1CompletenessFs4_rpm`); π2's Lean prover agrees with the Rust's (3/3 vectors) and the
  contract accepts its proof at the real deployment off three bad events (`Pi2E.pi2_accepts_real`); π2's error
  (`delta2Closed ≤ 2^-164`); **the recursion's completeness at the real deployment** (`RecCompose.Pi1K.recCompleteness_real`:
  the composed Lean prover rejected with probability at most δ1 + δh + 2^-164, under the evaluated checks and the two
  premises `Pi1CompletenessKeccak δ1`, `Pi1HazardKeccakHonest δh` about the honest π1-rec4 run at Keccak-f[1600]).
- **Argued and tested (current code)**: v5z's layouts at full size (`pcs_claim::mask`), its tables, openings,
  revealed values' uniformity and cheating provers (`cargo test --release -p quotient --lib v5z`,
  [`V5Z.md`](docs/membership/V5Z.md) §7); the Lean Statement `Statement5` against the Rust v5z
  (`membership-v5z-differential`, the honest prover's stream and three openings exactly included), (P5z) evaluated as well as proved (`membership-p5z-check`), the two transcriptions
  of the padded wiring evaluated equal (`membership-sigma-agree`; proved too, `PcsQuotient5.paddedSigma_agree`); each
  contract equals
  its Rust verifier; the real π1 proofs at 32, 128 and 400 signatures (committed vectors) are accepted with their frame
  declaring exactly the claims their openings prove; π2's proof of the real 128-signature π1-rec4 proof is accepted,
  its openings verify, and every calldata byte but the frame's index flipped at bits 0 and 7 and the frame's attacks
  are rejected (`pi2_real.rs`, `frame_and_calldata_attacks`). π1-rec4 has no contract; its vectors are checked against
  the Rust verifier.
- **Trusted**: the deployed Rust provers, for completeness; Keccak-f[1600] as a random permutation; the bytecode
  computes the recorded graph (by tests); for the membership prover's deployed zero knowledge, ChaCha12's
  pseudorandomness under its Keccak-256 KDF's key (zero knowledge is proved for the deployed prover with an ideal
  stream, `V5z.End.zeroKnowledge_plainWhir_stream`).

## Security notes

- **Claims on one commitment may be proven separately**: the out-of-domain answer binds the root, so the block's
  aggregation needs no grouping of declared claims. Soundness only: for zero knowledge, see the next point.
- **leanPCS.** The membership proof's openings are leanPCS's (leanVM `acec1409`), checked by `lean_pcs_verifier`
  (a git dependency, the reference); our prover emits leanPCS's bytes (byte-equal to `lean_pcs_prover`'s, tested up to
  `2^28` words). The frame's payload `K320(claim)` is 320 bits from two Keccak-256 calls with distinct suffixes. What
  is enshrined (the PCS, the frame) is at 160 bits; v5z's own transcript and PIOP stay at 128 bits, as decided. leanPCS's
  tables rest on [Jo26] and the sharp Johnson list, which `formal/` does not have. A leanPCS commitment releases its
  tree's leaf digests (`pcs_claim::release_leaves`): the proofs are unchanged.
- **One opening per masked commitment.** The membership proof's `W` and `T` are opened exactly once each, one claim
  each; a second opening of either, or a batching of its claim with another, is outside Theorems 1 and 5 and may leak
  the witness. `verifier::open` takes the prover's tables by value, so the API opens each once.
- **WHIR's parameters.** The code's proximity-gap accounting omits a factor `2^(ℓ-1)` that leanerVM's theorems carry;
  leanerVM's certified parameters account for it.
- **Hiding.** The reference openings (leanVM's WHIR) are not zero knowledge; the membership proof is zero knowledge
  over them by its masked layouts and padding rows. Its masks and padding rows come from ChaCha12 keyed by a
  Keccak-256 KDF of an OS seed, the label and the cells' digest (`prover::Randomness::derive`,
  `layout::random_fill`): deployed, zero knowledge is computational (ChaCha12 a PRF); the Lean proves it statistical
  for the deployed prover reading an ideal stream at the same positions (`V5z.End.zeroKnowledge_plainWhir_stream`).
- **Integrating the membership contract**: deploy with no owner; a proof carries no application context; never
  `DELEGATECALL` it (the superseded protocol's [`PROTOCOL.md`](docs/membership/PROTOCOL.md), "Integration", applies
  to v5z's contract unchanged).
- **The prover's low-memory paths** make the dense prover's commitments and proofs (differential tests in
  `crates/vendor/leanvm-c445e3d5/pcs` and `crates/membership/quotient`); the in-place NTT encodes are free of the
  aliasing bug Miri flags in leanVM's.

## Remaining

- What the Lean port leaves, by line: [`docs/LEAN_PORT.md`](docs/LEAN_PORT.md).
- Membership on leanPCS: the Lean (leanPCS's WHIR at 160 bits with fold grinds and 40-byte digests, the claim's bytes
  and seed, the roots' two scalars, `T`'s masks at `r = 9`; [`V5Z160.md`](docs/membership/V5Z160.md) §9); an
  adversarial review of the port; memory (4.34 GiB against 3.98 GiB on the previous PCS, §6 there).
- Membership (v5z): an adversarial review (soundness, zero knowledge, the contract, the prover); `bench.sh`'s
  figures for v5z; in Lean, `WiringCheck5` by a kernel proof (it is evaluated), zero knowledge's floor `2^-89`;
  simulation-extractability in the fully programmable notion (the challenge proof verified through programmed edges:
  weak not proved, strong false; [`V5Z.md`](docs/membership/V5Z.md) §4.1).
- leanVM in Lean: the model gap (π2's circuit computes π1's Fiat–Shamir at the real Keccak-f[1600], π1's theorems are
  in the random-permutation model); the compiler's IV uniformity (`RecCompose.PatchChecked`) and `IvChecked` at other
  setup commitments; closed bounds at other shapes than the reference ([`formal/README.md`](formal/README.md),
  "Remaining").
- leanVM: capacity beyond about 470 signatures; a lower-degree `SHA3` leaf by committing its seven address products
  `fp·o` in `C1` (54.5 → 28.5 pieces, about 11 ms a proof: a π1 format change not yet worth it).

## Provenance and licensing

The Rust code under `crates/` is derived from [leanVM](https://github.com/leanEthereum/leanVM) (Copyright (c) 2026
leanEthereum) and is licensed, like leanVM, under the MIT license ([`LICENSE-MIT`](LICENSE-MIT)) or the Apache License
2.0 ([`LICENSE-APACHE`](LICENSE-APACHE)), at your option. Every file says where it comes from in its first lines.

- **Vendored, leanVM `c445e3d5`** (the commit [leanerVM](https://github.com/Verified-zkEVM/leanerVM)'s `mumbai`
  formalizes): `crates/vendor/leanvm-c445e3d5/{primitives,parallel,pcs,allocator}` (`allocator` its `bench`'s
  `src/allocator.rs`), unchanged but for a header line, except:
  `pcs`'s `src/whir.rs`, `src/whir_ntt_ext.rs` and `src/ntt/additive_ntt_f64.rs` add low-memory paths (the last also
  fixes an aliasing bug of the in-place encodes); a lane tensor may carry a scale for every lane of the cube (`pcs`'s
  `LaneTensor`, `tensor_lane_rounds`), for `crates/pcs_claim`; robustness asserts and bounds checks; prover speedups,
  the same commitments and proofs (`pcs`, `primitives/src/hash.rs`, `parallel/src/lib.rs`, `allocator`; tests in `pcs`'s
  `src/whir/adversarial.rs`); the WHIR prover writes leanPCS's openings (leanVM `acec1409`: `pcs`'s `src/whir.rs`, its
  trees and transcript trait in `src/transcript.rs`, new here). Removed (2026-12-18): `c445e3d5`'s own PCS (its 128-bit
  profile in `pcs/src/whir_config.rs`, `config_for_rate`, its transcript, Keccak-256 trees and proof format), `pcs`'s
  `ring_switch`, `stack_open`, `tensor_algebra` and benches, `primitives`' unused helpers, and the crates `verifier`,
  `fiat_shamir` and `bench` (but its allocator), replaced by `acec1409`'s (below). Each file's header lists its changes; the speedups:
  [`docs/PERF_PROVER.md`](docs/PERF_PROVER.md); what is kept and why: [`crates/vendor/README.md`](crates/vendor/README.md).
  The workspace `Cargo.toml` and `rustfmt.toml` follow leanVM's.
- **Vendored, leanVM `42422001`** (its Flock prover): `crates/vendor/flock-42422001` (package `flock`), ported onto
  `c445e3d5`'s `primitives`, `parallel` and `pcs`, so that one leanVM commit is vendored. Without the BLAKE2s block;
  byte rows in the zerocheck, given row weights in the lincheck; new here: the Keccak-f block (`src/keccak.rs`) and the
  univariate-skip zerocheck (`src/zerocheck/skip.rs`). What Flock uses of `42422001`'s `primitives` and `pcs` that
  `c445e3d5` lacks is copied into the crate: `src/field` (GF(2^8), φ₈), `src/lagrange.rs`, `src/ntt`;
  `src/transcript.rs` (new) states the transcript methods as a trait.
- **Adapted from leanVM `651453c6`** (branch `PCS-openings-aggregation`): `crates/membership/quotient` (the protocol of
  `flock::quotient`, its Cantor-basis domain, wiring, transcript; new here: the χ gate, the Keccak-256 statement, the
  claims and zero knowledge), `crates/membership/evm` (bytecode generator, recording scalar; its revm machine now `crates/evm_link/src/machine.rs`), and
  leanVM's Lean proofs `formal/quotient`, ported to this circuit (here `formal/QuotientSecurity`).
- **Adapted from leanVM `42422001`'s `crates/verifier`**: `crates/leanvm/statement` (the same protocol, generic over the
  scalar; new here: the Keccak-256 chain, the tower-order ring map, the Keccak-f terminal, the workloads, the EVM
  recorder). Its `SHA3` table and the workloads follow leanVM **`9d50c92a3`**, which `prover/dump_keccak/` patches to
  write its traces.
- **leanVM `acec1409`, git dependencies** (leanVM, branch `lean-pcs-zk-for-free`, MIT OR Apache-2.0):
  `lean_pcs_verifier` (the reference verifier of `pcs_claim::lean_pcs`); its `verifier` crate as `leanvm_verifier`
  (leanPCS's field, transcript and errors; it replaces the vendored `c445e3d5` one); `fiat_shamir_prover` (the
  provers' leanPCS transcript, `primitives::transcript` its adapter from `stable_primitives`, and the Merkle
  openings' bytes); `bench_harness` (the benches' and tests' harness); `lean_pcs_prover`
  and `stable_primitives` in tests only. `primitives`' SHAKE256-320 follows that commit's `hash.rs`.
- **New here**: `crates/leanvm/{univariate,rec,gf2_linear}`, `crates/evm_link`, `crates/pcs_claim`, `params/`,
  `formal/Statement`.
- **Lean**: built on leanerVM `mumbai` `6175f1a0` (MIT OR Apache-2.0; `formal/WhirBridge`, `formal/Statement`'s
  style), with `formal/Lv42` adapted from leanerVM `f0393df4`; dependencies pinned in `formal/lakefile.toml`:
  [CompPoly](https://github.com/Verified-zkEVM/CompPoly), [ArkLib](https://github.com/Verified-zkEVM/ArkLib),
  [VCVio](https://github.com/dtumad/VCV-io), [Mathlib](https://github.com/leanprover-community/mathlib4)
  (Apache-2.0). Each adapted file says so in its header.
- **Third-party credits** carried by vendored files: [succinctlabs/flock](https://github.com/succinctlabs/flock) (MIT
  OR Apache-2.0), [Plonky3](https://github.com/Plonky3/Plonky3) (MIT OR Apache-2.0),
  [binius64](https://github.com/binius-zk/binius64) (Apache-2.0), [bolt-rs](https://github.com/bcc-research/bolt-rs)
  (MIT).

## Conventions

- **Layout.** A crate's directory is its package name without its group's prefix: `crates/membership/*`,
  `crates/leanvm/*` (`leanvm_*`; `statement` is `leanvm_statement`), `crates/vendor/leanvm-c445e3d5/*`,
  `crates/vendor/flock-42422001` (package `flock`). Design documents live in `docs/`, by line; each crate's README
  says what it is, how to test it, and where its design is.
- **Figures.** Current figures live in this file's "Numbers" and in the README's tables; design documents give the
  figures their design explains; superseded ones go to [`docs/HISTORY.md`](docs/HISTORY.md).
- **Provenance.** Every file says where it comes from in its first lines (summed up above). Vendored files stay as
  upstream but for what their header lists.
- **Committed vectors** (`crates/leanvm/univariate/tests/vectors/*.txt`) are real proofs: never edit them by hand.
  `tests/evm_vectors.rs` replays them; `tests/prove_real.rs` writes them (`WRITE_VECTORS=<dir>`, `VECTOR_FILE`).
- **Lean-facing outputs.** Some tests write the inputs of `formal/`'s differential runners or check files there:
  `crates/membership/evm/src/lean5.rs` (`formal/Evm5/Evm5/Graph.lean`, `UPDATE_LEAN=1 cargo test -p evm
  graph5_lean_is_current`), `crates/membership/quotient`'s
  `tests/{lean_beta_vector,lean_field_vectors}.rs`, `examples/{v5z_statement_vectors,dump_v5z_circuit,dump_circuit}.rs` (`v5z_statement_vectors`'s
  `Q` lines carry the honest prover's three openings, now leanPCS's bytes, which `membership-v5z-differential` compared
  in version 1's raw form with the Lean prover's: to adapt),
  `crates/leanvm/statement/tests/{lean_keccak_tables,lean_keccak_block}.rs`,
  `crates/leanvm/univariate/tests/lean_keccak_vectors.rs`, `crates/leanvm/rec/tests/{lean_circuit_keccak,
  lean_pad_counts,lean_pi2_prover,lean_graph_keccak,lean_statement_keccak}.rs`. A change of their output must go
  with the Lean side. The leanVM line's are current ([`docs/LEAN_PORT.md`](docs/LEAN_PORT.md), "Lean-facing files"); the
membership's are leanPCS's, ahead of the Lean, which describes the previous PCS until it is adapted. Frozen
  with the earlier membership protocol's Rust (no generator left): `formal/Implementation/Graph.lean` (written by the
  removed `evm/src/lean.rs`; `Evm5` imports `Implementation`), the inputs of `formal/Statement`'s
  `membership-differential` (the removed `examples/statement_vectors.rs`) and of `Implementation/Diff.lean`
  (`write_lean_vectors`, removed with `lean.rs`). Frozen with PCS claim version 1's Rust (removed 2026-12-18):
  `formal/WhirBridge/Test/CheckPcs.lean`'s inputs (written by the removed `pcs_claim` example `lean_vector.rs` and
  `quotient`'s `tests/whir_bridge_vector.rs` and `tests/whir_large_params.rs`, `pcs_claim::lean::pcs_vector`),
  `formal/WhirBridge/WhirBridge/LargeParams.lean` (its ladder and query table, checked against `c445e3d5`'s
  `config_for_rate` and `WHIR_QUERIES` by the removed `whir_large_params_match_lean`) and `WhirBridge`'s transcription
  of `crates/pcs_claim`'s version 1 (`WhirBridge/{PcsClaim,Pcs,PcsOracle,PcsUnion,PcsUnionOracle,PcsBindingCoords}.lean`
  name its Rust); `formal/WhirBridge/README.md` still names those commands.

## Build and test

Build with `RUSTFLAGS="-C target-cpu=native"`. On a Zen 5 host (AMD EPYC 9355P) rustc 1.99.1's LLVM crashes (SIGILL
in `SelectionDAG::Combine`) on some test crates with `native` or `znver4`; there,
`-C target-cpu=x86-64-v4 -C target-feature=+gfni,+vpclmulqdq,+vaes,+pclmulqdq,+avx512vbmi,+aes,+bmi2` covers every
`target_feature` the code tests and measures the same.

```sh
cargo test --release --workspace                                         # every default test

# the membership proof
cargo test --release -p quotient -p evm                                  # incl. the contract == the Rust verifier
cargo bench -p quotient --bench membership                               # prover / verifier timings and sizes
cargo test --release -p evm -- --ignored --nocapture gas_report          # the contract's gas (v5z)

# the leanVM line
cargo test --release -p leanvm_univariate -p leanvm_rec
cargo test --release -p leanvm_univariate --test keccak_vm -- --ignored --nocapture keccak_gas_report  # π1's gas
cargo test --release -p leanvm_univariate --test evm_vectors              # the committed real proofs replayed
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_gas                 # π2's circuit, gas
PI2_VECTOR=keccak128_rec4 cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_end_to_end
LEANVM_TRACE=<trace> PI1_VARIANT=rec4 cargo test --release -p leanvm_univariate --test prove_real -- --ignored \
  --nocapture keccak_prover_benchmark                                    # π1's prover on a real trace
LEANVM_TRACE=<trace> cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture       # trace → π1 → π2, timed

# the EIP draft's two benchmarks (writes the trace once, ends with the EIP's table; docs/PERF_PROVER.md)
LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0-7" REPEAT=5 sh bench.sh
```

A trace is written by leanVM `9d50c92a3` itself, patched by `crates/leanvm/univariate/src/prover/dump_keccak/apply.sh`
([`docs/leanvm/univariate/PROVER.md`](docs/leanvm/univariate/PROVER.md)). The Lean builds:
[`formal/README.md`](formal/README.md).

## Lean builds

The Lean builds run on the build hosts (h1, h3) under `/root/pcs-quotient-fv/` only (the rest of each host is other
work). Copy the repository there (rsync, without `.lake`), link `formal/leanervm` to `/root/pcs-quotient-fv/leanervm`
(a built leanerVM `6175f1a0`, which `WhirBridge`, `Compose`, `Completeness` and `EndToEnd` build against; its
`lean_vm/.lake/packages` holds Mathlib and the other dependencies, the libraries' `packagesDir`), then:

```sh
cd formal/EndToEnd
export LEAN_NUM_THREADS=8
systemd-run --scope -p MemoryMax=48G lake build \
  Soundness E2ECompleteness Evm ZK Kc3 Kc3Circuit Implementation PcsQuotient \
  membership-differential membership-wiring-check kc3-dump-circuit \
  UniStatement UniKeccak KeccakVm KeccakArith KeccakFlushes KeccakFlock UniKeccakSound UniKeccakComplete \
  RecGraph RecGraphKeccak RecCircuit RecStatement RecPiop RecCompose Compose UniKeccak.Fits UniStatement.KeccakTables \
  rec-circuit-keccak rec-circuit-diff rec-real-check rec-view-check      # both lines; #guard_msgs checks axioms
sh ../v5z-build.sh     # membership v5z: every v5z library, its executables and `V5z` (the end theorems), by name
```

A clean build of both lines (every in-repo module from scratch, the dependencies replayed from leanerVM's
`.lake/packages`): 21,415 jobs, 1,021 in-repo modules, 14 min on h3 (2026-11-12). The evaluated checks and
differential runs: [`formal/README.md`](formal/README.md), "Building".
