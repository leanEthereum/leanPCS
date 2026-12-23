# AGENTS.md

Notes for contributors (people and agents): what is built, where it is, its figures, what is proved and tested, what
remains, provenance and conventions. The EIP draft is [`eip-draft_leanPCS.md`](eip-draft_leanPCS.md); the design
documents are indexed in [`docs/README.md`](docs/README.md); superseded protocols and figures are in
[`docs/HISTORY.md`](docs/HISTORY.md).

## Status (2026-12-22)

- **The model is the EIP draft's leanPCS proof frame** ([`docs/night/eipfaithful.md`](docs/night/eipfaithful.md)).
  A frame carries `claim ‖ statement ‖ transcript`. `LEANPCS_VERIFIER` runs the frame's PIOP contract in EIP-8141's
  pure context on `claim ‖ transcript` and accepts iff it returns the 40-byte statement, which the block proves:
  `pcs_statement(c_1, …, c_k) = h40("leanPCS-statement", h40("leanPCS-claim", c_1) ‖ … ‖ h40("leanPCS-claim", c_k))`,
  `1 ≤ k ≤ MAX_PCS_CLAIMS_PER_STATEMENT = 16` (`evm_link::wire`; leanVM's: a node of its aggregation verifies at most
  16 raw openings, `RAW_PCS_WEIGHT` 12,500 of 200,000, one proof every opening of a statement). The PCS gas is a flat 5,000 a proof frame.
- **leanPCS** is leanVM's 160-bit plain PCS: SHAKE256-320 trees, 40-byte roots, one out-of-domain answer a
  commitment. leanVM `10a632c8` is vendored in `crates/upstream` (since 2026-12-20, with leanPCS's own WHIR shape:
  [`crates/upstream/README.md`](crates/upstream/README.md)); `lean_pcs_prover` makes every commitment and opening,
  `lean_pcs_verifier` is the reference verifier.
- **Membership, v5d** ([`docs/membership/V5Z160.md`](docs/membership/V5Z160.md),
  [`docs/membership/V5Z.md`](docs/membership/V5Z.md) §0): v5c's protocol as the PIOP contract of a proof frame. Three
  claims on two commitments and the circuit's; zero knowledge over plain WHIR by masked layouts of `W` and `T`
  (pruned, [`docs/night/mmask.md`](docs/night/mmask.md)) and random padding rows; three revealed row values
  (`X, C, V + Y`) bound by one claim on a conic ([`docs/night/mgas.md`](docs/night/mgas.md)). Transcript
  `membership-v5d`. The statement (the Merkle tree) and the transcript are Keccak-256, at 128 bits.
- **leanVM by recursion, π2v10** ([`docs/leanvm/rec/SPEC-REC.md`](docs/leanvm/rec/SPEC-REC.md),
  [`docs/leanvm/rec/PI2.md`](docs/leanvm/rec/PI2.md)): π2 proves π1-rec4's verifier minus its openings (π1
  unchanged). π2's PIOP is π2v8's: Keccak-f in rows of 8 (D8t, [`docs/night/rd8t.md`](docs/night/rd8t.md)), the
  linear copy argument with virtual pushes (one claim on `Q`, [`docs/night/rlcvp.md`](docs/night/rlcvp.md)), a
  constant-free circuit and a setup committing `σ` alone ([`docs/night/rgas2.md`](docs/night/rgas2.md)). As the PIOP
  contract of a proof frame (eipfaithful.md §7): π2's circuit computes the hashes `h40("leanPCS-claim", c)` of π1's
  three claims, the transcript carries them, and the contract returns `pcs_statement` of the six claims. Transcript
  `leanvm-rec-pi2v10`, IV tag `leanvm-rec-iv-v4`.
- **Two variants of the recursion** (2026-12-22, `bench.sh`'s benchmark 2 at 8 signatures): **2.a**, D8t, deployed
  and gas-optimized; **2.b**, S32 ([`docs/night/s32gas.md`](docs/night/s32gas.md)), π2v10's PIOP in rows of 32 at
  `2^23` positions with the row's values replaced by a sumcheck (2026-12-23, [`docs/night/s32diet.md`](docs/night/s32diet.md):
  `W` claimed twice, `σ(t)` solved for; transcript `leanvm-rec-pi2v10-sumcheck`), prover-optimized, an option
  (`PI2_ROWS=32`; the IV binds the width). π1 is the same in both.
- **The security split**, as decided: what Ethereum enshrines (leanPCS, the statement) is at 160 bits; the PIOPs and
  their transcripts stay at 128 bits.
- **Reviews**: every protocol change was reviewed adversarially (soundness, zero knowledge, the contract against the
  verifier, the prover's unsafe code and determinism) before it was merged. The provers' speedups change no proof
  ([`docs/PERF_PROVER.md`](docs/PERF_PROVER.md)).
- **Lean, v5c (2026-12-19, branch of the night run)**: `formal/` was ported in place from v5z to membership **v5c**
  (docs/night/mgas.md) on the previous PCS, full v5z masks (the pruned masks of docs/night/mmask.md are NOT in the
  Lean: its Theorems 1', 5' and the second-block Merkle hybrid are not proved): the conic witness claim
  (`Kc5.wRead_conic`, `card_conic_le`), the shifted copy slot and pole condition (`Kc5Deployed.p5z_deployed` with
  v5c's owners), knowledge soundness (`V5z.End.ksBound_le`), completeness (2^-143, `Completeness5`'s third challenge
  charged on the oracle log; honest input cells defined as a patch of today's cells), the one-stage reveal
  (`Zk5Reveal.revealedUniform5`, Bad bound |K|^17), `ZK5End`, `Evm5` (frame-index byte kept). Build gate:
  `sh formal/v5z-build.sh`.
- **The Lean** (`formal/`) **describes both lines on the previous PCS**, not the deployed code: v5z on PCS claim
  version 1 (knowledge soundness with no hypothesis, the contract = the verifier, completeness and zero knowledge over
  plain WHIR under one evaluated hypothesis, `WiringCheck5`; simulation-extractability with the challenge proof
  verified without the simulator's programmed edges, no hypothesis, `formal/SE5`; `formal/V5z` gathers the end
  theorems, `V5z.End.*`) and the recursion as it was on version 1 (π2v4 over π1-rec4: 32-byte roots, Keccak-256
  payloads, four-limb ports). Everything builds, `Evm5` and `V5z` included (2026-12-18, every axiom check): `Evm5`'s
  `Graph.lean` is the previous PCS's contract's: the Rust tests comparing the checked-in graphs with the deployed
  contracts' (`graph5_lean_is_current` in `crates/membership/evm/src/lean5.rs`, `keccak_graph_lean_is_current`) are
  ignored. The night added, on
  the previous PCS's model, membership v5c end to end (with v5z's masks, not the deployed pruned ones), D8t's gadget
  and sponge, and π2v8's PIOP and end theorem at rows of 8, conditional on facts about the compiled circuit ("What is
  proved"). **The deployed code rests on tests**: v5c on
  leanPCS (membership v5d, a proof frame of 386 B, 29,704 gas) and π2v10 (570 B, 41,480 gas; D8t, LC-VP,
  constant-free, `h40` claim hashes, 40-byte roots) have no end-to-end Lean theorem, and no
  Lean-to-Rust check covers them; the differential runners cannot read leanPCS's openings; WhirBridge's version-1
  vectors are frozen (their Rust writers are removed). The superseded membership protocol's proofs stay in `formal/`
  and build. What the port leaves: [`docs/LEAN_PORT.md`](docs/LEAN_PORT.md).

## What the implementation adds to the EIP draft

- **The out-of-domain answer binds a root to one table** ([`docs/PCS_CLAIM.md`](docs/PCS_CLAIM.md)). WHIR takes no
  out-of-domain sample at its first commitment, so a root alone binds only to a list of tables. The answer
  `ood = f(z)`, `z` derived from the root, singles one out except with probability `Q · C(L, 2) · n / 2^192`: with
  leanPCS's sharp Johnson lists (171 / 86 / 58 at `n = 24 / 26 / 28`), `≤ 2^-173.6` a root tried (`≤ 2^-169.0` with
  leanerVM's coarser `listHi`). `formal/WhirBridge` proves it for version 1 (`WhirBridge.Pcs.ood_binding_rom`). So
  claims on one commitment are opened and proven separately, one opening a claim.
- **The opening's Fiat–Shamir seed is the claim alone**: `SHAKE256-320(PCS_claim)` (`lean_pcs_verifier::claim_seed`).
  With the point above, no Fiat–Shamir state needs to be in the header.
- **The forward-compatibility upgrade by one Schwartz–Zippel point** needs the new commitment to bind one table: the
  out-of-domain answer gives it.
- **Zero knowledge over plain WHIR** (the EIP assumes ZK-WHIR; the membership proof neither needs it nor uses leanPCS's
  own zero-knowledge layout). The openings are leanPCS's as is; what is committed hides the witness
  ([`docs/ZK_PLAIN_WHIR.md`](docs/ZK_PLAIN_WHIR.md), [`docs/membership/V5Z.md`](docs/membership/V5Z.md) §4): `W` in the
  `h, a` masked layout (`2^26` words, Theorem 1) and `T` in the kernel layout with partner lanes (`2^28`, Theorem 5),
  both pruned to the lanes the constructions use (`W` 42 of 64, `T` 35; Lemmas 3' and 6' of
  [`docs/night/mmask.md`](docs/night/mmask.md)), and 315,689 random padding rows that make the revealed `X, C, V + Y`
  uniform ([`docs/membership/V5Z_HIDING.md`](docs/membership/V5Z_HIDING.md) §0). Each masked commitment is opened
  once (Security notes).

## Where things are

Every commitment is a PCS claim's (`crates/pcs_claim`): a root and an out-of-domain answer, one point a claim, one
opening a claim. Both lines' PIOPs use Keccak-256 Fiat–Shamir.

**Zero-knowledge Merkle membership** (Keccak-256, depth 32), reduced to three PCS claims by seven field elements, as
in leanVM's `flock::quotient` but on a circuit of one χ gate on bits (3,878,615 of `2^22` rows, the public values
packed into eight pinned `K`-words), relabelled on the half domain.

- `crates/membership/quotient`: the circuit (`circuit::membership`) and v5d in the module `v5z` (v5z's code with
  v5c's placement, `half::cell_at`): index (`v5z::index::Index`), pruned layouts, prover, Rust verifier
  (`v5z::verifier::reduce`), its label the frame's resolved claim (`Statement::resolved_claim`); the openings
  (`opening`); the prover's transforms (`ntt`: AVX-512, AVX2 or NEON) and kernels (`poly`).
- `crates/membership/evm`: the verifier compiled to the PIOP contract (ABI in `src/v5z.rs`). Its input is
  `claim ‖ transcript` (346 B); it returns `pcs_statement` of `W`'s, the index's and `T`'s claims. The circuit's
  commitment is a constant of its code (no storage, no owner: one contract a circuit). It reverts on input of another
  length, on value, on claim lengths other than `32, 64`, on a nonempty `piop_key` and on degenerate proofs.

**leanVM proofs on the EVM, by recursion**: a leaf aggregate of leanXMSS signatures by leanVM's Keccak VM (leanVM
`9d50c92a3`: `42422001` with a `SHA3` table, one Keccak-f step a row). Its PIOPs and transcripts are at 128 bits; its
commitments and claims are leanPCS's ([`docs/leanvm/rec/LEANPCS.md`](docs/leanvm/rec/LEANPCS.md)).

- `crates/leanvm/univariate` (π1): a univariate PIOP for the Keccak VM's statement (two proof commitments and one
  setup commitment, the bus as a grand product in a committed heap, every identity checked at one point, Flock on the
  Keccak-f block, one claim a commitment); its verifier (`verifier::reduce`, generic over the scalar), its test
  contract and its prover (`prover/`). Variants: `KECCAK_MAIN`; `KECCAK_REC3` (π1-rec3, which the Lean states);
  `KECCAK_REC4` (π1-rec4, the deployed inner proof, no contract of its own). Design:
  [`docs/leanvm/univariate/`](docs/leanvm/univariate/).
- `crates/leanvm/rec` (π2): π1-rec4's recorded verifier compiled into π2's circuit (`circuit`: D8t, `2^24`
  positions, π1's three claims hashed into five-limb ports; or, an option, S32's rows of 32 at `2^23`, `keccak32`,
  [`docs/night/s32gas.md`](docs/night/s32gas.md), its verifier with the sumcheck fold, `verifier::Fold`; the witness replayed per proof from a plan made once per circuit,
  `circuit::plan`), π2's PIOP and its contract (`pi2`). The pipeline (`tests/pipeline.rs`) runs in a
  low-memory mode by default (`Memory::Low`: `Q` committed in parts, its codeword not kept, the big-buffer arena).
- `crates/leanvm/statement` (`leanvm_statement`): the VM's tables, flushes and constraints, Flock's verifier, the
  Keccak-f block's terminal, the Keccak-256 transcript, the EVM recorder and code generator, the workloads.
- `crates/leanvm/flock`: π1's Flock prover (from leanVM `42422001`), with the Keccak-f block and the univariate-skip
  zerocheck. `crates/leanvm/gf2_linear`: the prover's GF(2)-linear maps.
- **The reference workload is 128 signatures**: `leanvm_rec::REFERENCE` = `leanvm_statement::shapes::reference()`
  (memory `2^20`, bytecode `2^18`), `contract::SetupRoots::REFERENCE`, and the real π1-rec4 proof
  `crates/leanvm/univariate/tests/vectors/keccak128_rec4.txt`. The benchmark is at 8 signatures (`bench.sh`, memory
  `2^16`; the real proof `keccak8_rec4.txt`).

**Shared.**
- `crates/pcs_claim`: the PCS claims and their encoding; `lean_pcs`, leanPCS's commitments and openings by
  `lean_pcs_prover` (`lean_pcs::Options`: the lanes' shapes, the codeword kept or not, a commitment in parts),
  checked by `lean_pcs_verifier`; `mask`, the masked layouts.
- `crates/evm_link`: a recorded verifier graph compiled to straight-line EVM code and assembled into one contract;
  the claims' wire format and `pcs_statement` (`wire`); the proof frame and its gas (`frame`); with the feature
  `machine`, the EVM the contracts run on in tests (revm with `FIELD_MUL` at 10 gas and a mock `LEANPCS_VERIFIER` in
  EIP-8141's pure context, exact gas). Both deployed contracts fit EIP-170; π1's own (about 86 KB) does not and is
  built only to test it against its Rust verifier.
- `crates/prover_alloc`: the provers' global allocator (jemalloc, and on Linux one first-fit arena for allocations of
  at least 2 MiB; [`docs/night/mmem2.md`](docs/night/mmem2.md)).
- `crates/upstream`: leanVM `10a632c8`'s crates, vendored in leanVM's layout (its README lists them and every change),
  and leanVM `6a633f64`'s aggregation, with a low-memory mode, which `mobile/aggregate` runs on the benchmarks' openings.
- `params/`: the soundness models of WHIR, π1 and π2 (Python). `formal/`: the Lean 4 proofs
  ([`formal/README.md`](formal/README.md)).

## Numbers

The single home of the current figures. Gas is transaction gas without the 21,000 base and the per-transaction and
per-frame costs: standard `4 · tokens + execution + 5,000`, floor `64 · len(data) + 5,000` (EIP-7976), the larger
paid (`evm_link::frame::proof_frame_gas`; `gas_report`, `real_gas`, `real_end_to_end`, 2026-12-22,
[`docs/night/eipfaithful.md`](docs/night/eipfaithful.md)). Provers: 8 cores (`taskset -c 0-7`), every opening by
`lean_pcs_prover` ([`docs/night/nowhir.md`](docs/night/nowhir.md), [`docs/PERF_PROVER.md`](docs/PERF_PROVER.md)), on an
Intel Core Ultra 7 265 (AVX2 + GFNI + VPCLMULQDQ; the Core Ultra), an AMD Ryzen 7 PRO 8700GE (Zen 4, AVX-512; the
Ryzen) and an AMD EPYC 9355P (AVX-512; the EPYC). The leanVM columns are `bench.sh`'s benchmark 2 at 8 signatures
(2026-12-22, 2.b 2026-12-23: medians of 3 interleaved runs, each the median of 5 warm passes of `tests/pipeline.rs`, low memory; the
gas on the committed proof `keccak8_rec4.txt`): **2.a** π2 in D8t's rows of 8, deployed and gas-optimized; **2.b** in
S32's rows of 32 with the sumcheck fold ([`docs/night/s32gas.md`](docs/night/s32gas.md),
[`docs/night/s32diet.md`](docs/night/s32diet.md)), prover-optimized.

| | Membership (v5d) | leanVM 2.a (π2v10, D8t) | leanVM 2.b (π2v10, S32) |
|---|---|---|---|
| Proof frame | **386 B**: claim 98 (lengths 2, key 32, msg `y ‖ root` 64), statement 40, transcript 248 | **570 B**: claim 66 (lengths 2, key 32, msg π1's public input 32), statement 40, transcript 464 (π1's claim hashes 120, π2's stream 344) | **906 B**: as 2.a, transcript 800 (π2's stream 680: the sumcheck's 21 coefficients and 2 evaluations at `t`) |
| PIOP execution (pure context) | 12,120 | 19,206 | 39,777 |
| `limits.execution` (+ `COLD_ACCOUNT_ACCESS`) | 14,720 | 21,806 | 42,377 |
| Gas, standard / **floor (paid)** | 25,512 / **29,704** = 64 · 386 + 5,000 | 35,554 / **41,480** = 64 · 570 + 5,000 | 61,501 / **62,984** = 64 · 906 + 5,000 |
| PCS claims | 3 | 6 (π1's 3, π2's 3) | 7 (π1's 3, π2's 4: `W` twice) |
| Contract code (EIP-170: 24,576 B) | 5,082 B | 8,584 B | 18,586 B |
| Circuit (used of all) | 3,878,615 rows of `2^22` | π2: 14,771,440 positions of `2^24` | π2: 6,359,168 of `2^23` |
| Prover | **1.786 s** on the Core Ultra (reduction 1.253, openings 0.525); 2.181 s on the Ryzen; 1.085 s on the EPYC (2026-12-19, before leanPCS's WHIR shape); the index's 0.34 s excluded | **1.971 s** on the Core Ultra; **2.551 s** on the Ryzen | **1.195 s** on the Core Ultra (−39%); **1.498 s** on the Ryzen (−41%) |
| Prover memory (peak RSS) | **2.40 GiB** | **3.60 GB** (Core Ultra), 3.47 GB (Ryzen) | **1.87 GB** (Core Ultra), 1.86 GB (Ryzen) |
| The EIP's prover column (+ 0.1 s a claim) | 2.1 s (AVX2), 1.4 s (the EPYC's AVX-512, 2026-12-19) | 2.6 s (AVX2), 3.2 s (the Ryzen's AVX-512) | 1.9 s (AVX2), 2.2 s (the Ryzen's AVX-512) |
| Soundness, as `Q/ε` | about 126 bits | π2 148.20 bits; the recursion 137.63 (π1-rec4's at 8 signatures) | π2 148.62 bits; the recursion 137.63 |

- **Phones** ([`docs/mobile/PHONES.md`](docs/mobile/PHONES.md), 2026-12-23, the proof plus the aggregation of its
  openings into one leanVM proof): 2.b takes 4.8 s on a Galaxy S25, 14.4–16.3 s on a Galaxy A56, a Galaxy S21 and an
  iPhone 13, 47–54 s on 4 GB Androids; 2.a 6.3 s to 90 s; membership 5.6 s to 59 s.
- **At 128 and 400 signatures** the frames and paid gas are the same (570 B and 41,480; 906 B and 62,984). 2.a at
  128: PIOP 21,748, standard 38,096, 9,787 B of code (400: 22,415, 38,763, 10,102 B); the recursion's prover 3.915 s
  on the Core Ultra (low memory, 3.98 GB max RSS; 3.438 s keeping the codewords, `PIPELINE_FAST=1`), 2.007 s on the
  EPYC (2026-12-19); soundness 139.61 bits (π1-rec4's). 2.b at 128: PIOP 40,003, standard 61,727, 18,691 B of code.
- **`h40`'s tag padded to 32 bytes** (2026-12-22: `keccak256(tag32 ‖ x ‖ ·)`, the tag then zeros, so `x` starts on a
  word in the EVM and in leanVM's Keccak): the EIP draft's vectors in `crates/pcs_claim/tests/eip_vectors.rs`.
- **leanPCS's WHIR shape** (2026-12-20): membership prover 1.068 → **0.936 s** on an AMD EPYC 9575F, 8 threads
  (openings 0.437 → 0.304 s), peak memory unchanged; proofs and gas unchanged; the openings 11.8% larger:
  membership's 470.8 / 434.2 / 531.7 KiB (`W`, the index, `T`).
- **π2's circuit** fills 95.5% of `2^24` at 128 signatures (16,025,416 positions) and 97.1% at 400 (16,289,000),
  each of π1's claims hashed on its own with its tag. A shape that does not fit drops the last hashes, and the contract
  encodes those claims itself: `F`'s claim dropped at 128 signatures gives 794 B and 55,816 gas
  (`dropped_claim_end_to_end`, [`SPEC-REC.md`](docs/leanvm/rec/SPEC-REC.md) §2.4.6).
- **π1 alone as a contract** (a test artifact; 128 signatures; measured on 2026-12-18 in the frame-of-claims model):
  8,081 B of calldata, 232,307 execution, standard 361,243, floor 517,184 (`keccak_gas_report`).
- **Capacity**: π2's `2^24` positions (S32's `2^23`) hold π1-rec4 at 400 signatures; leanPCS commits up to `2^32`
  words ([`docs/leanvm/univariate/KECCAK.md`](docs/leanvm/univariate/KECCAK.md)).
- **Soundness.** Membership: the PIOP is the limit, as for v5z (the conic `≤ 2/|E|`,
  [`docs/night/mgas.md`](docs/night/mgas.md) §2.1); asserted on leanPCS, not proved (v5z's Lean bound on the previous
  PCS: `(Q + 2^22) · 2^-126 + 2^-378`). Zero knowledge about `2^-86.6 + Q · 2^-119` on leanPCS, v5z's bound
  extrapolated (mgas.md §2.2, mmask.md §3; v5z's Lean bound on the previous PCS:
  `(Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123`). Recursion: openings at `2^-160` a query, lists `listHi`;
  π1-rec4 139.61 bits at 128 signatures, 137.63 at 8, its narrow batch challenges the limit; π2 148.20 in D8t, 148.62
  in S32 ([`docs/night/rgas2.md`](docs/night/rgas2.md) §3, [`docs/night/s32gas.md`](docs/night/s32gas.md) §2,
  [`docs/night/s32diet.md`](docs/night/s32diet.md) §4,
  `params/`). The statement: `h40` collisions at `2^160`. On the previous PCS's model (what the Lean states):
  π1-rec4 128.79, π2v7 `pi2Bound7 ≤ 2^-64`.

## What is proved and tested

**The Lean describes both lines on the previous PCS; the deployed code rests on tests.** Since 2026-12-18 both lines
open their claims with leanPCS (160 bits, SHAKE256-320 trees, 40-byte roots, fold grinds, `K320` payloads); since
2026-12-19 membership is v5d (v5c's protocol as the PIOP of a leanPCS proof frame of 386 B, 29,704 gas; pruned masks,
`T`'s masks at `r = 9`) and the recursion π2v10 (a proof frame of 570 B, 41,480 gas; D8t, LC-VP, constant-free, `h40` claim
hashes). Every theorem below but the night's (next paragraph) is about the protocols on PCS claim
version 1 (leanVM `c445e3d5`'s WHIR, 128 bits, Keccak-256 trees, 32-byte roots and `keccak256` payloads; membership
v5z, 321 B and `r = 8`; π2v4).

**The night's Lean (2026-12-19, final; on the previous PCS's model, as the rest of `formal/`;
[`formal/README.md`](formal/README.md), [`formal/RecCircuit/README.md`](formal/RecCircuit/README.md))**:
**membership v5c end to end** (`V5z.End.knowledgeSoundness`, `ksBound5 Q ≤ (Q + 2^22)·2^-126 + 2^-378`; the conic
claim `Kc5.card_conic_le`; the pole condition on v5c's circuit `Kc5Deployed.p5z_deployed`; completeness
`Completeness5.completeness5_end` at `2^-143` (v5z's `2^-166`: the conic's third query is charged on the oracle log),
given the evaluated `WiringCheck5` (re-evaluated for v5c) and with the honest cells `cellsOf5` stated as a patch of
v5z's, their equality with `(membership5 22).cells` not proved; zero knowledge with `(X, C, S)` uniform in one stage,
`Zk5Reveal.revealedUniform5`, `ZK5End`, `SE5`, its end constants edited, not re-derived; `Evm5` = v5c's contract with
the frame-index byte; **the pruned masks are not in the Lean**: it keeps v5z's full masks, so the deployed prover's
zero knowledge rests on `docs/night/mmask.md`'s argument and tests); **D8t's Keccak-f gadget and sponge** for π2v8
(`RecCircuit.D8t`: the rows' constraints hold iff the outputs are Keccak-f[1600], `d8t_correct`, with ι from cell 7
and the `one` region; `keccak_rel8`, `sponges_sound8` from the compiled gates; the compiler generic in the row width,
`compile_sound_end` at rows of 8; the Lean's D8t sponge circuits byte-equal to the Rust's, `lean_d8_circuit`);
**π2v7's and π2v8's PIOPs** (`RecPiop.{LinearCopy,Layout7,Rounds7,Rounds8}`: the linear copy argument, the layout
lemma, `piop7`, `piop8`) and **π2v8's end theorem at rows of 8, conditional on facts about the compiled circuit**
(`RealEnd83.recKnowledgeSoundnessReduction_end_fs83'`: the recursion's reduction with `pi2Bound7 Q ≤ 2^-64`, the
verifier arithmetic, the Fiat–Shamir layer and openings proved, the effective κ `kappaAt_eq`; given `Pi2Facts83`,
`Pi2Tables8`, `Pi2CircuitAccepts8`, `GraphsAgreeK4` and κ empty; discharging them needs the Lean compiler ported to
the deployed circuit: `rec-view-check8` at rows of 8 matches `Data8` but for the fused bit+XOR units and the
five-limb `K320` ports). The Lean builds (`Evm5` and `V5z` included, `Evm5`'s graph the previous PCS's contract's); the Rust's
Lean-facing outputs that depend on the PCS are leanPCS's, so their checks against `formal/` are ignored
(`keccak_graph_lean_is_current`, `graph5_lean_is_current`: both ignored) and the differential runners cannot read leanPCS's
openings: no Lean-to-Rust test covers the current code; WhirBridge's version-1 vectors are frozen. leanPCS's openings
are checked by `lean_pcs_verifier` (leanVM's Rust, the reference), not by our Lean
([`docs/membership/V5Z160.md`](docs/membership/V5Z160.md) §9, [`docs/LEAN_PORT.md`](docs/LEAN_PORT.md)).

- **Proved in Lean** (sorry-free, on `propext`, `Classical.choice` and `Quot.sound` only;
  [`formal/README.md`](formal/README.md) has the theorems and their hypotheses; `formal/V5z` restates v5z's under
  `V5z.End.*`). Membership, of v5z on the previous PCS: **knowledge soundness with no hypothesis**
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
  **For several proofs under one `π`** (`V5z.End.zeroKnowledge_plainWhir_multi`, `ZeroKnowledgeMulti5`, `ZK5End/MultiDefs.lean`, the same one hypothesis): the distinguisher interleaves its calls of `π`, `π⁻¹` with up to `k` requests for proofs of statements and witnesses of its choice (a pair outside the relation answered `none` in both worlds), each answered by the deployed prover with fresh coins, or in the ideal world by `simulator5`, all simulations sharing one `progOracle` state; within `k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)`, `N = 2 Q + k · 2^32 ≤ 2^64` (`V5z.Multi.ζMulti`; a hybrid over the proofs, each step the pre-proof theorem, the later simulated proofs' programming kept privately in its post-proof phase): about `k² · 2^-87 + k · Q · 2^-118`, `2^-38` at `k = 2^20`, `Q = 2^60`, vacuous past `k = 2^32` (the 119 bits as `Q/ε` are for one proof). **Simulation-extractability, with the challenge proof verified without the simulator's programmed edges** (`V5z.End.simulationExtractable`, `simulationExtractable_exists`, `formal/SE5`, **no hypothesis**): an adversary given the index commitment interleaves at most `Q` calls of `π`, `π⁻¹` with at most `k` requests for simulated proofs of statements of its choice (any statement, no witness, answered by `simulator5`; every call answered by `progOracle` from one state); it wins if the verifier accepts its statement and proof, **none of the verifier's calls is answered by a programmed edge**, and the straight-line extractor `extractor5` finds no witness from the setup's evaluations and the record of the experiment's calls of `π`, `π⁻¹` (the adversary's, the simulator's own and the verifier's, without those a programmed edge answered; no programmed edge, coin or fake table of the simulator); no freshness is asked; within `(Q + k · 2^31 + 2^23) · 2^-126 + 2^-234` for `Q + k · 2^32 ≤ 2^63` (the private emulation of the programming is a knowledge-soundness adversary of `Q + k · Csim + QV` calls). Not covered: the fully programmable notion, where the challenge proof may verify through a programmed edge: strong simulation-extractability fails there (a simulated proof's index opening can be re-proved), weak is not proved ([`V5Z.md`](docs/membership/V5Z.md), §4.1). Completeness and zero knowledge
  are stated for one sampler and one prover run (`V5z.End.samplers_eqd`, `completeness_shared`). The deployed coins
  (ChaCha12 under a Keccak-256 KDF, `RunCoins.ofKey`) are proved read from the keystream at distinct positions, the
  deployed proof the theorems' proof of the words read (`V5z.End.deployed_coins`, `enc_injective`, `deployed_prove`),
  and the deployed prover zero knowledge with an ideal stream at the same bound
  (`V5z.End.zeroKnowledge_plainWhir_stream`); deployed zero knowledge is computational only through ChaCha12's
  pseudorandomness under the KDF's key. The superseded
  protocol (`pcs-quotient-kc3`, [`docs/HISTORY.md`](docs/HISTORY.md)) keeps its theorems: knowledge soundness with no
  hypothesis (`Soundness.knowledgeSoundness`, 126.4 bits), completeness under `WiringCheck`, zero knowledge over any
  zero-knowledge PCS (`zeroKnowledge_of_pcs`, `PcsZeroKnowledge` its hypothesis), its contract = its verifier.
  The leanVM line, of the protocols as deployed on the previous PCS (π2v4 over π1-rec4; not the deployed π2v8): the Keccak VM's statement, the Keccak-f
  block, π1's knowledge soundness (≤ 2^-64 at 2^64 queries) and completeness (< 2^-169, given a program IV of 32 to
  2^16 bytes), π1-rec4's verifier (differential-tested on the real proofs),
  recorded graph = verifier at every setup commitment, and knowledge soundness (`uniKnowledgeSoundnessKeccakRec4_closed`);
  π2v4's PIOP, circuit compiler (identical to the Rust's of version 1 on π1-rec4's graph; the current Rust compiler's
  `k4` rows, fused units, five-limb ports and `K320` are not in it) and contract model; **the recursion's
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
- **leanPCS in Lean, vendored from leanVM `3f48028f`** ([`formal/LeanPcs`](formal/LeanPcs/README.md), axioms
  `propext`, `Classical.choice`, `Quot.sound`): `LeanPcs.theorems_hold`, leanPCS's extraction (binding), completeness,
  zero-knowledge-layout completeness and zero knowledge, for leanVM's extractor and simulator, with the explanation
  [`docs/leanpcs/zk_for_free.tex`](docs/leanpcs/zk_for_free.tex). It states leanPCS itself, not this repository's two
  lines on top of it (their Lean is still on the previous PCS), at the Rust's WHIR shape (since 2026-12-20: after
  level 0 the domain shrinks by 4 bits, later levels fold 5), its 160-bit tables checked in exact arithmetic
  (`pcsShapeOK`) from certificates the Rust search writes (its README).
- **Argued and tested (current code)**: v5c's soundness and zero knowledge ([`docs/night/mgas.md`](docs/night/mgas.md)
  §2: the conic's binding, (P5z) with v5c's owners asserted by `Index::new`, the revealed values' rank 9 at full size,
  `tests/v5z_hiding.rs`); the pruned masks ([`docs/night/mmask.md`](docs/night/mmask.md): rows nonzero exactly in the
  masked lanes) and the layouts at full size and at leanPCS's query counts (`pcs_claim::mask`); the proof frame
  ([`docs/night/eipfaithful.md`](docs/night/eipfaithful.md) §3, §7: every EIP draft test vector,
  `pcs_claim/tests/eip_vectors.rs`; the contracts' statement = the Rust `pcs_statement`, `tests/evm_statement.rs`);
  each contract = its Rust verifier on every input byte flipped, the frame's attacks (statement bytes, lengths, key,
  cuts, claims swapped or changed) rejected, the honest frame accepted with exactly its `limits.execution` and its
  statement proven by the real openings (`membership/evm/src/v5z_tests.rs`, `src/adversarial.rs`;
  `leanvm/rec/tests/pi2_real.rs`); π2v8's soundness ([`docs/night/rgas2.md`](docs/night/rgas2.md) §3,
  [`docs/night/rlcvp.md`](docs/night/rlcvp.md) §3), 2.b's sumcheck fold ([`docs/night/s32diet.md`](docs/night/s32diet.md)
  §4, `tests/pi2.rs`) and the recursion's attack tests (`tests/d8t_attacks.rs`,
  `circuit_audit.rs`, `review_recursion.rs`); every leanPCS opening byte-equal to `lean_pcs_prover`'s and accepted by
  `lean_pcs_verifier` (`pcs_claim/tests/lean_pcs_reference.rs`, `review_deployed_layouts.rs`); (P5z) and the padded
  wiring evaluated as well as proved (`membership-p5z-check`, `membership-sigma-agree`); the real π1 proofs at 32, 128
  and 400 signatures (committed vectors) checked against the Rust verifier. On the previous PCS only (the runners not
  yet adapted): the differential runs of the Lean against the Rust (`membership-v5z-differential`, the leanVM line's).
- **Trusted**: the deployed Rust provers, for completeness; Keccak-f[1600] as a random permutation; that the bytecode
  computes the recorded graph (by tests); for the membership prover's deployed zero knowledge, ChaCha12's
  pseudorandomness under its Keccak-256 KDF's key.

## Security notes

- **Claims on one commitment may be proven separately**: the out-of-domain answer binds the root. Soundness only: for
  zero knowledge, see "One opening per masked commitment".
- **leanPCS** is checked by `lean_pcs_verifier` (the reference) and made by `lean_pcs_prover`, byte-equal across
  `pcs_claim`'s options to its dense commitment and opening (tested at `2^16` and `2^17` by default, up to `2^32` words
  ignored). Its tables rest on [Jo26] and the sharp Johnson list, which `formal/` does not have. The statement's `h40`
  is 320 bits from two Keccak-256 calls, collisions at `2^160`; the tags `leanPCS-claim` and `leanPCS-statement`,
  each zero-padded to one 32-byte word (`tag32`, `evm_link::wire`), keep its two uses apart.
- **One opening per masked commitment.** The membership proof's `W` and `T` are opened exactly once each, one claim
  each; a second opening, or a batching of their claim with another, is outside Theorems 1 and 5 and may leak the
  witness. The API enforces it: `Tables` is opaque and not `Clone`, `verifier::open` takes it by value and opens `W`
  and `T` once each, `quotient::opening::open` is crate-private, and `prove_with_seed` (deterministic) is for tests
  and vectors only.
- **Hiding.** leanPCS's openings are not zero knowledge; the membership proof is, by its masked layouts and padding
  rows: argued and tested on leanPCS, proved in Lean for v5z's full layouts on the previous PCS only
  ([`docs/membership/V5Z160.md`](docs/membership/V5Z160.md) §5). The pruned layouts' argument (Lemmas 3' and 6', `T`'s
  Merkle hybrid from a leaf's second sponge block) is written and tested, not in Lean; `layout::MASK_EMPTY_GROUPS`
  restores the masks of `T`'s empty groups. Masks and padding come from ChaCha12 keyed by a Keccak-256 KDF of an OS
  seed, the label and the cells' digest (`prover::Randomness::derive`): deployed, zero knowledge is computational.
- **Using a proof frame**: a consumer tests `HASCLAIM(LEANPCS_VERIFIER, …)`, never the PIOP contract's own claim. The
  frame binds no transaction: membership's `msg` is only `y ‖ root` and π2's is π1's public input, so what a consumer
  authorizes must be in them (eipfaithful.md §3; the EIP draft's Security Considerations).

## Remaining

- **The Lean of the night's protocols**: v5c (`Statement5`'s placement and identity, the conic claim, (P5z) with
  v5c's owners, the anchors, `N2Claims` at the conic point, the one-stage `ε_rev`: [`docs/night/mgas.md`](docs/night/mgas.md)
  §5), the pruned masks (Theorems 1 and 5 for their support: `MaskBad`, `MaskKer`; `mmask.md`), π2v8 (π2v7's end
  theorem at D8t's rows of 8 and the real deployment's data, the compiled circuit's `Pi2Facts7`, `Pi2Tables7`,
  `Pi2CircuitAccepts7`, π2v8's transcript and setup claim, π2v7's completeness; `formal/README.md`), the frame's
  length in `Evm5`'s model.
- **The Lean on leanPCS**, both lines: leanPCS's WHIR at 160 bits with fold grinds and 40-byte digests (its tables
  rest on [Jo26] and the sharp Johnson list), the claim's bytes and seed, the roots' two scalars, `K320` payloads (in
  the frame and in π2's circuit), `T`'s masks at `r = 9`;
  `Evm5` on leanPCS's graph (then `graph5_lean_is_current` and `keccak_graph_lean_is_current` restored), and the
  differential runners reading leanPCS's openings ([`V5Z160.md`](docs/membership/V5Z160.md) §9,
  [`LEANPCS.md`](docs/leanvm/rec/LEANPCS.md), [`docs/LEAN_PORT.md`](docs/LEAN_PORT.md)).
- **The Lean build's speed-up.**
- Membership: the prover's AVX2 time lost to `lean_pcs_prover` (+3.4%, about 0.07 s of it the 13 run-shaped lanes
  encoded densely: L19 in leanVM, [`docs/night/nowhir.md`](docs/night/nowhir.md)); the prover's memory toward 2 GiB
  (the index and the working buffer at `T`'s commitment, [`docs/night/mmem2.md`](docs/night/mmem2.md) §4; halving
  `T` needs gas or a new theorem, [`docs/night/mtsplit.md`](docs/night/mtsplit.md)); in Lean, `WiringCheck5` by a
  kernel proof (it is evaluated), zero knowledge's floor `2^-89`, simulation-extractability in the fully programmable
  notion (weak not proved, strong false; [`V5Z.md`](docs/membership/V5Z.md) §4.1).
- leanVM in Lean: the model gap (π2's circuit computes π1's Fiat–Shamir at the real Keccak-f[1600], π1's theorems are
  in the random-permutation model); the compiler's IV uniformity (`RecCompose.PatchChecked`) and `IvChecked` at other
  setup commitments; closed bounds at other shapes than the reference ([`formal/README.md`](formal/README.md),
  "Remaining").
- leanVM: capacity past 400 signatures (π2's circuit at 97.1% of `2^24` there); a lower-degree `SHA3` leaf by
  committing its seven address products `fp·o` in `C1` (54.5 → 28.5 pieces, about 11 ms a proof: a π1 format change
  not yet worth it).

## Provenance and licensing

The Rust code under `crates/` is derived from [leanVM](https://github.com/leanEthereum/leanVM) (Copyright (c) 2026
leanEthereum) and is licensed, like leanVM, under the MIT license ([`LICENSE-MIT`](LICENSE-MIT)) or the Apache License
2.0 ([`LICENSE-APACHE`](LICENSE-APACHE)), at your option. Every file says where it comes from in its first lines, and a
derived file lists its changes against upstream in its header.

- **leanVM `10a632c8`, vendored in `crates/upstream`** (branch `lean-pcs-zk-for-free`; git dependencies before
  2026-12-20): `lean_pcs_verifier`, `lean_pcs_prover`, `verifier` (as `leanvm_verifier`), `primitives`, `parallel`,
  `keccak256`, `allocator`, `fiat_shamir_prover`, `bench_harness`, `isa` and `pcs` (in `pcs_claim`'s masked-layout
  tests only). Its README lists what each is used for and every change against upstream.
- **leanVM `6a633f64`, vendored in `crates/upstream`** (branch `lean-pcs-zk-for-free`, 2026-12-23; a git dependency of
  `mobile/aggregate` before): `aggregation`, `claims`, `dispatch`, `isa`, `zkdsl_compiler`, `lean_xmss`,
  `lean_sphincs`, `lean_da`, `prover/lean_vm_core`, `prover/keccak_gkr` and the guest `guests/lean_ethereum.py`, on the
  shared crates above (6a633f64's `verifier`); the same README.
- **leanVM `3f48028f`, Lean** (branch `lean-pcs-zk-for-free`): `formal/LeanPcs` (the import closure of leanPCS's end
  theorems; origin, changes and build in its README) and `docs/leanpcs/zk_for_free.tex` (unchanged).
- **From leanVM `42422001`**: `crates/leanvm/flock` (its Flock prover, the last leanVM commit that has one, without
  the BLAKE2s block; new here: the Keccak-f block and the univariate-skip zerocheck; what it uses of `42422001`'s
  `primitives` and `pcs` that `10a632c8`'s lack is copied in: `field`, `lagrange`, `ntt`, `pack`), and
  `crates/leanvm/statement` (from its `crates/verifier`; new here: the Keccak-256 chain, the tower-order ring map, the
  Keccak-f terminal, the workloads, the EVM recorder). The `SHA3` table and the workloads follow leanVM `9d50c92a3`,
  which `prover/dump_keccak/` patches to write its traces.
- **From leanVM `651453c6`** (branch `PCS-openings-aggregation`): `crates/membership/quotient` (the protocol of
  `flock::quotient`, its Cantor-basis domain, wiring, transcript; new here: the χ gate, the Keccak-256 statement, the
  claims and zero knowledge), `crates/membership/evm` (bytecode generator, recording scalar), and leanVM's Lean
  `formal/quotient`, ported here as `formal/QuotientSecurity`.
- **New here**: `crates/leanvm/{univariate,rec,gf2_linear}`, `crates/evm_link`, `crates/pcs_claim`,
  `crates/prover_alloc`, `params/`, `formal/Statement`.
- **Removed**: `crates/whir` (2026-12-19), this repository's WHIR prover from leanVM `c445e3d5`'s `pcs`
  ([`docs/MINIMAL.md`](docs/MINIMAL.md) §0); the workspace `Cargo.toml` and `rustfmt.toml` follow leanVM's.
- **Lean**: built on leanerVM `mumbai` `6175f1a0` (MIT OR Apache-2.0; `formal/WhirBridge`, `formal/Statement`'s
  style), vendored (the import closure) in `formal/leanervm`, with Clean `42fe4b26` in `formal/clean`, both ported to Lean
  `v4.36.0`; `formal/Lv42` adapted from leanerVM `f0393df4`; dependencies pinned in `formal/leanervm/lakefile.toml`:
  [CompPoly](https://github.com/Verified-zkEVM/CompPoly), [ArkLib](https://github.com/Verified-zkEVM/ArkLib),
  [VCVio](https://github.com/dtumad/VCV-io), [Mathlib](https://github.com/leanprover-community/mathlib4)
  (Apache-2.0). Each adapted file says so in its header.
- **Third-party credits** carried by derived files: [succinctlabs/flock](https://github.com/succinctlabs/flock) (MIT
  OR Apache-2.0), [Plonky3](https://github.com/Plonky3/Plonky3) (MIT OR Apache-2.0),
  [binius64](https://github.com/binius-zk/binius64) (Apache-2.0), [bolt-rs](https://github.com/bcc-research/bolt-rs)
  (MIT).

## Conventions

- **Layout.** A crate's directory is its package name without its group's prefix: `crates/membership/*`,
  `crates/leanvm/*` (`leanvm_*`; `statement` is `leanvm_statement`; `flock`). What leanVM has is vendored at one
  revision in `crates/upstream`, in leanVM's layout, so that it can be changed here. Design documents live in `docs/`,
  by line; each crate's README says what it is, how to test it, and where its design is.
- **Figures.** Current figures live in "Numbers" above; design documents give the figures their design explains;
  superseded ones go to [`docs/HISTORY.md`](docs/HISTORY.md).
- **Committed vectors** (`crates/leanvm/univariate/tests/vectors/*.txt`) are real proofs: never edit them by hand.
  `tests/evm_vectors.rs` replays them; `tests/prove_real.rs` writes them (`WRITE_VECTORS=<dir>`, `VECTOR_FILE`).
- **Lean-facing outputs.** Some tests and examples write the inputs of `formal/`'s differential runners or check files
  there ([`docs/LEAN_PORT.md`](docs/LEAN_PORT.md), "Lean-facing files", lists them): a change of their output goes with
  the Lean side. Those that depend on the PCS or the frame write the current form (leanPCS, v5d, π2v10), ahead of
  `formal/`, which states the previous PCS; their checks (`graph5_lean_is_current`, `keccak_graph_lean_is_current`)
  are ignored until the port. Some Lean inputs are frozen with removed Rust (the superseded membership protocol's
  graph, PCS claim version 1's vectors): the same list.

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
cargo test --release -p evm -- --ignored --nocapture gas_report          # the contract's gas (v5d)

# the leanVM line
cargo test --release -p leanvm_univariate -p leanvm_rec
cargo test --release -p leanvm_univariate --test keccak_vm -- --ignored --nocapture keccak_gas_report  # π1's gas
cargo test --release -p leanvm_univariate --test evm_vectors              # the committed real proofs replayed
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_gas                 # π2's circuit, gas
PI2_VECTOR=keccak8_rec4 cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_end_to_end
#   (PI2_VECTOR: keccak8_rec4, keccak128_rec4 by default, keccak_rec4 at 400; PI2_ROWS=32 for S32, here and in pipeline)
LEANVM_TRACE=<trace> PI1_VARIANT=rec4 cargo test --release -p leanvm_univariate --test prove_real -- --ignored \
  --nocapture keccak_prover_benchmark                                    # π1's prover on a real trace
LEANVM_TRACE=<trace> cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture       # trace → π1 → π2, timed

# the EIP draft's benchmarks: 1, membership; 2.a and 2.b, leanVM at XMSS=8 signatures in D8t and S32 (writes the
# trace once, ends with the EIP's table; docs/PERF_PROVER.md)
LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0-7" REPEAT=5 sh bench.sh
```

A trace is written by leanVM `9d50c92a3` itself, patched by `crates/leanvm/univariate/src/prover/dump_keccak/apply.sh`
([`docs/leanvm/univariate/PROVER.md`](docs/leanvm/univariate/PROVER.md)). The Lean builds:
[`formal/README.md`](formal/README.md).

## Lean builds

The Lean builds run on a Linux machine with at least 48 GB of RAM, on Lean `v4.36.0` and Mathlib `v4.36.0`. Copying the
repository there, leave out `.lake` and `.packages`. Nothing is linked: what `formal/` uses of leanerVM `mumbai` is
vendored in `formal/leanervm` and Clean
in `formal/clean` (their READMEs), and every project's dependencies are cloned by Lake into the shared `formal/.packages`
(`packagesDir = "../.packages"`). Once, in `formal/EndToEnd`: `lake update` (writes its `lake-manifest.json` from the
committed revisions) and `lake exe cache get`; then:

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

`formal/LeanPcs` (leanVM's leanPCS proofs, `Proofs/lean_vm`, `lake build LeanVM`) is on the same toolchain and builds on
its own. Build figures of the port to `v4.36.0` (AMD EPYC 9355P, 2026-12-21, from scratch for the vendored `leanervm`
and `clean`, Mathlib
from the cache): the list above 33,349 jobs, `v5z-build.sh` 31,583 jobs (they share most of them; 34,301 for both), every
`#guard_msgs` axiom check passing, no `sorry` and no new axiom; `formal/LeanPcs` (`lake build LeanVM`) 10,069 jobs on an
AMD EPYC 9575F.
The heaviest module of the port peaks at about 12 GB (the ZK5End and SE5 proofs that took 46 GB were restated at an
abstract state type); a `lean` process over 48 GB is killed by the cap. The evaluated checks and differential runs:
[`formal/README.md`](formal/README.md), "Building".
