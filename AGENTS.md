# AGENTS.md

Notes for contributors (people and agents): what is built, where it is, its figures, what is tested, the security
notes, provenance and conventions. The EIP draft is [`eip-draft_leanPCS.md`](eip-draft_leanPCS.md); the design
documents are indexed in [`docs/README.md`](docs/README.md).

## Status

- **The model is the EIP draft's leanPCS proof frame** ([`docs/frame.md`](docs/frame.md)). A frame carries
  `claim ‖ statement ‖ transcript`. `LEANPCS_VERIFIER` runs the frame's PIOP contract in EIP-8141's pure context on
  `claim ‖ transcript` and accepts iff it returns the 40-byte statement, which the block proves:
  `pcs_statement(c_1, …, c_k) = h40("leanPCS-statement", h40("leanPCS-claim", c_1) ‖ … ‖ h40("leanPCS-claim", c_k) ‖ k)`,
  the count `k` one byte, `h40(tag, x)` SHAKE256-320 of `tag32 ‖ x`, `1 ≤ k ≤ MAX_PCS_CLAIMS_PER_STATEMENT = 64`
  (`evm_link::wire`; leanVM's: a node of its aggregation verifies at most 64 raw openings, `RAW_PCS_WEIGHT` 12,500 of
  800,000). The PCS gas is a flat 5,000 a proof frame.
- **leanPCS** is leanVM's 160-bit plain PCS: SHAKE256-320 trees, 40-byte roots, its opening's level 0 in the
  unique-decoding regime so that a root binds one table and a commitment is its root alone (no out-of-domain answer;
  [`docs/pcs.md`](docs/pcs.md)). leanVM `10a632c8` is vendored in `crates/upstream`
  ([`crates/upstream/README.md`](crates/upstream/README.md)); `lean_pcs_prover` makes every commitment and opening,
  `lean_pcs_verifier` is the reference verifier.
- **The membership benchmark, v5g** ([`docs/membership.md`](docs/membership.md)): a zero-knowledge SHAKE256-320 Merkle
  membership proof as the PIOP contract of a proof frame (the leaf and the tag `y` the two halves of one SHAKE256 of
  `x`, the tree and the message `h40("membership-msg", y ‖ root)` by `h40` with their own tags; their binding:
  "Numbers"). Three claims on two
  commitments and the circuit's; zero knowledge over plain WHIR by the masked layouts of `W` and `T` (pruned to the
  lanes the constructions use) and random padding rows; three revealed row values (`X, C, V + Y`) bound by one claim on
  a conic. Transcript `membership-v5g` on the PIOPs' one chain (`evm_link::chain`: the stream's bytes as sent, the
  circuit's IV in the seed, `t, r` from one step; 5 permutations, the contract on EIP-8563's `KECCAKF1600`).
- **The recursion benchmarks, leanVM proofs by recursion, π2v12** ([`docs/recursion.md`](docs/recursion.md)): a chain
  of three proofs. U is a stock leanVM proof of a guest, made by the vendored upstream prover. M, the middle proof
  ([`docs/middle.md`](docs/middle.md)), proves that the stock verifier accepts U, by a fixed circuit of that verifier
  ([`docs/verifier_circuit.md`](docs/verifier_circuit.md)), with three claims (on `C1`, `C2` and the fixed table `F`).
  π2 proves M's verifier minus its openings. π2's PIOP: the linear copy argument with virtual pushes (one claim on
  `Q`), a constant-free circuit, a setup committing `σ` alone. π2's circuit computes the hashes
  `h40("leanPCS-claim", c)` of M's three claims, the transcript carries them, and the contract returns `pcs_statement`
  of M's and π2's claims.
  **Recursion Slow-Prover/Low-Gas**: Keccak-f in D8t's rows of 8 at `2^23` positions (transcript `leanvm-rec-pi2v12`).
  **Recursion Fast-Prover/High-Gas**: S32's rows of 32 at `2^22` positions with the block fold (every product in one
  half of the row, so the row's form is a sum over two points of a line: one cubic round, the half row's 16 values, one
  claim on `W`, `σ(t)` solved for; transcript `leanvm-rec-pi2v12-block`; `PI2_ROWS=32`; the IV binds the width and the
  layout). IV tag `leanvm-rec-iv-v7`. M is the same in both (transcript `leanVM-middle-v1`). M's and π2's transcripts
  are one chain with a 40-byte state (`evm_link::chain`: SHAKE256's sponge with its own domain byte `0x02`, so that no
  chain input is a SHAKE256 input; the contract runs it with EIP-8563's `KECCAKF1600`;
  [`docs/middle.md`](docs/middle.md) §8, [`docs/frame.md`](docs/frame.md) §4).
- **The ML-DSA-87 benchmark, v5p** ([`docs/mldsa.md`](docs/mldsa.md)): a proof frame that a signature passes FIPS
  204's ML-DSA-87 verification on `μ` (the frame's message `h40("mldsa87-msg", μ)`, the consumer computing `μ`). A
  circuit of membership's gate over `K` built for one public key (its `Â` and `t̂` constants of the wiring; integers as
  powers `g^v` of an element of order `2^64 − 1`, lazily reduced NTTs, Keccak-f, SampleInBall), proven by **v5p**,
  membership's v5z without zero knowledge (`quotient::v5z::Variant::Plain`: the signature need not be hidden; `W` the
  columns' coefficients, `T` the kernel layout's `a = 0` half, no masks or padding rows; transcript
  `quotient-v5p-plain` on the PIOPs' one chain). Its contract is membership's code under v5p's transcript
  (`evm::v5z::contract_with`), one contract a key.
- **The security split**: what Ethereum enshrines is at about 160 bits (leanPCS's extraction 159.0, the statement's
  `h40`, SHAKE256-320, 160.0), but the EIP draft's 32-byte dependency digest and leanVM's aggregation are at 128 (the
  draft's "Why 40-byte hashes and a direct key"); membership's and ML-DSA-87's PIOPs at about 157 (bits as in
  "Numbers"), their openings' extraction the limit, and the recursion's chain a reduction without a proved figure; every
  transcript is the one chain with a 40-byte state (`evm_link::chain`).
- **Reviews**: every protocol change is reviewed adversarially (soundness, zero knowledge, the contract against the
  verifier, the prover's unsafe code and determinism) before it is merged. The provers' speedups change no proof.
- **The Lean** (`formal/`, [`formal/README.md`](formal/README.md)) states the deployed protocols (`LeanPCS.Spec`,
  transcribed from the Rust and checked against it), their end statements (`LeanPCS.Security`) and proves them
  (`EipFormal.theorems_hold`) in the random-permutation model, on leanPCS's own Lean (`formal/Proofs/leanpcs`), each
  part from its own hypotheses: leanPCS's from none, membership's from two evaluated checks (the wiring's, and the
  deployed index commitment the honest one). The chain's end statements are `LeanPCS.Security.Middle`
  (`formal/LeanPCS/Security/Middle.lean`: `MiddleTheorems` for M, whose extractor gives the bytes of a U that the stock
  verifier accepts; `ChainTheorems` for the frame). Each layer has a theorem in its own random-permutation model. In
  both folds, `Chain.Hypotheses.outerReduction` ends at an accepted run of M's recorded verifier, up to a fixed-function
  `h40` collision. The stock extractor gives a valid execution in its model.
  Composing these results at Keccak-f[1600] requires the assumption in [`formal/LIMITATIONS.md`](formal/LIMITATIONS.md).
  Chain completeness includes the failure probabilities of M and U at the fixed function.
  Membership's relation evaluates `h40` at the fixed Keccak-f[1600], so from a witness of `msg` to
  a consumer's `(y, root)` rests on SHAKE256-320's collision resistance there, which no theorem bounds (its analogue
  over `π`: `Membership.Tree`); membership's simulation-extractability leaves out frames that reuse a simulated proof's
  commitments or openings. ML-DSA-87's (`Mldsa.Soundness`, outside `EipFormal.theorems_hold`), from six evaluated
  checks of its circuit for OpenSSL's key (the builder's assertions, the wiring, the key's bounds, v5p's permutation and
  pole checks, `pkKeyCheck`): an accepted frame's extracted cells spell a 64-byte `μ` (the frame's message
  `h40("mldsa87-msg", μ)`) and a signature whose sigEncode bytes ML-DSA.Verify_internal accepts under OpenSSL's public
  key for every `M′` of that `μ` (`knowledgeSoundness_bytes`); `μ` being a consumer's rests on SHAKE256-320's collision
  resistance at the fixed Keccak-f[1600], as membership's `msg`; its deployed index commitment is evaluated to be the
  model's honest one (`indexIsDeployed`), but its contract is tested, not proved, to be its verifier.
  Each statement, its bound and its scope: the README's "What is proved" (ML-DSA-87's: "ML-DSA-87 and v5p"); the
  chain's: `formal/LeanPCS/Security/Middle.lean` and `formal/Proofs/chain`.

## What the implementation adds to the EIP draft

- **The opening's Fiat–Shamir seed is the claim alone**: `SHAKE256-320(PCS_claim)` (`lean_pcs_verifier::claim_seed`),
  so no Fiat–Shamir state travels with a claim.
- **Zero knowledge over plain WHIR** (the EIP's version 1 is not zero knowledge: applications get zero knowledge from
  their committed data; the membership proof does, without leanPCS's own zero-knowledge layout). The openings are
  leanPCS's as is; what is committed hides the witness ([`docs/membership.md`](docs/membership.md)): `W` in the `h, a`
  masked layout (`2^26` words, Theorem 1) and `T` in the kernel layout with partner lanes (`2^28`, Theorem 5), both
  pruned to the lanes the constructions use (`W` 42 of 64, `T` 35; Lemmas 3' and 6'), and 294,494 random padding rows
  that make the revealed `X, C, V + Y` uniform. Each masked commitment is opened once (Security notes).

## Where things are

Every commitment is a PCS claim's (`crates/pcs_claim`): a root, one point a claim, one opening a claim. Every PIOP's
Fiat–Shamir is one chain with a 40-byte state (`evm_link::chain`: SHAKE256's sponge with the domain byte `0x02`).

**Zero-knowledge Merkle membership** (SHAKE256-320, depth 32), reduced to three PCS claims by seven field elements, as
in leanVM's `flock::quotient` but on a circuit of one χ gate on bits (3,899,810 of `2^22` rows, the public values
packed into five pinned `K`-words, the message's), relabelled on the half domain.

- `crates/membership/quotient`: the statement (`statement`: `x`'s hash `xh = SHAKE256(tag32("membership-x") ‖ x)`
  read to 80 bytes, the leaf its first 40 (`h40("membership-x", x)`) and `y` its last 40, a node
  `h40("membership-node", left ‖ right)`, the frame's message `msg = h40("membership-msg", y ‖ root)`, 40 bytes
  each), the circuit (`circuit::membership`) and v5g in the module `v5z` (`half::cell_at`'s placement): index
  (`v5z::index::Index`), pruned layouts, prover, Rust verifier (`v5z::verifier::reduce`), its seed the circuit's IV
  and the frame's resolved claim (`verifier::label`, `Statement::resolved_claim`); the openings
  (`opening`); the prover's transforms (`ntt`: AVX-512, AVX2 or NEON) and kernels (`poly`).
- `crates/membership/evm`: the verifier compiled to the PIOP contract (ABI in `src/v5z.rs`). Its input is
  `claim ‖ transcript` (274 B, the transcript the stream as sent); it returns `pcs_statement` of `W`'s, the index's and
  `T`'s claims. The circuit's commitment and IV are constants of its code (no storage, no owner: one contract a
  circuit). It reverts on input of another
  length, on value, on claim lengths other than `32, 40`, on a nonempty `piop_key` and on degenerate proofs.

**leanVM proofs on the EVM, by recursion**: U, a stock leanVM proof of a guest that aggregates leanXMSS signatures
(leanVM `9d50c92a3`'s leaf aggregation, compiled by its frontend and converted to the stock ISA; the prover of leanVM
`6a633f64`, vendored), M, which verifies U in full, and π2, which proves M's verifier. M's and π2's
commitments and claims are leanPCS's.

- `mobile/e2e/stock-guest`: the guest's preparation (`prepare.sh` unpacks and patches leanVM `9d50c92a3` in
  `target/stock-guest-source`; the `guest` binary compiles the guest once, converts it to the stock ISA and writes its
  program, the witness of its execution and its public input to one file, `leanvm_rec::guest`'s format).
- `crates/leanvm/verifier_circuit`: the stock leanVM verifier as a fixed circuit for a program and U's height class
  (`circuit`), and its witness from U at the cells that `circuit` records (`witness`, or `build` for both)
  ([`docs/verifier_circuit.md`](docs/verifier_circuit.md)).
- `crates/leanvm/middle` (M): the circuit type, the setup (`F`, `IV_M`), the prover (`prover`: the low-memory, fast
  and files profiles, `Memory`) and the verifier (`verifier::verify`, generic over the scalar, three claims on `C1`,
  `C2` and `F`) ([`docs/middle.md`](docs/middle.md)). M has no EVM contract of its own.
- `crates/leanvm/packed_chi`: the packed χ argument for Keccak-f[1600], the core of M's Keccak table (the verifier's
  weights, the words of `B` and the raw lanes, the Frobenius folds, the row rounds) ([`docs/middle.md`](docs/middle.md)
  §5.2).
- `crates/leanvm/rec` (π2): M's recorded verifier (`inner::Recording::middle`) compiled into π2's circuit (`circuit`:
  D8t, `2^23` positions, M's three claims hashed into five-limb ports; or S32's rows of 32 at `2^22`, `keccak32`, its
  verifier with the block fold, `verifier::Fold`; the witness replayed per proof from a plan made once per circuit,
  `circuit::plan`), π2's PIOP and its contract (`pi2`), the prepared guest (`guest`), and the pipeline from a prepared
  guest to U, M and π2 with their openings (`pipeline`, low memory by default: `Q` committed in parts, its codeword not
  kept, the big-buffer arena).
- `crates/leanvm/statement` (`leanvm_statement`): the field and multilinear helpers, the scalar a verifier computes
  on, the transcript chain (on `evm_link::chain`), the EVM recorder and code generator.
- `crates/leanvm/gf2_linear`: the packed χ prover's GF(2)-linear maps.
- **The benchmark workload is 8 signatures** (`bench.sh`, `XMSS=8`, U's class `log_memory = 16`). U uses rate 1/2
  and M sends 3,056 bytes (`h = 14`). At 128 and 400 signatures (`log_memory` 20 and 22), U uses rate 1/2 and M sends
  the same 3,056 bytes.

**ML-DSA-87 verification** (FIPS 204), a circuit of 4,041,744 of `2^22` rows proven by v5p.

- `crates/mldsa/circuit` ([its README](crates/mldsa/circuit/README.md)): ML-DSA-87 from FIPS 204 (`mldsa`, tested
  against OpenSSL 3.6.2), the circuit builder with values (`gadgets::Gb`, on `quotient::circuit::Gates`) and the
  exponent integers, the circuit for one key, its statement and witness (`circuit`).
- `quotient::v5z::Variant::Plain`: v5p's prover (`prover::prove_plain`), verifier (`verifier::verify_with`,
  `reduce_with`, `open_plain`) and layouts (`layout::t_index`) beside v5z's; `evm::v5z::contract_with`, its contract.

**Shared.**
- `crates/pcs_claim`: the PCS claims and their encoding; `lean_pcs`, leanPCS's commitments and openings by
  `lean_pcs_prover` (`lean_pcs::Options`: the lanes' shapes, the codeword kept or not, a commitment in parts),
  checked by `lean_pcs_verifier`; `mask`, the masked layouts and their tests.
- `crates/evm_link`: a recorded verifier graph compiled to straight-line EVM code and assembled into one contract;
  the claims' wire format and `pcs_statement` (`wire`); the proof frame and its gas (`frame`); with the feature
  `machine`, the EVM the contracts run on in tests (revm with `FIELD_MUL` at 10 gas, EIP-8563's `KECCAKF1600` and a
  mock `LEANPCS_VERIFIER` in EIP-8141's pure context, exact gas); `sponge`, SHAKE256 in contract code on
  `KECCAKF1600`. Both contracts fit EIP-170.
- `crates/prover_alloc`: the provers' global allocator (jemalloc, and on Linux one first-fit arena for allocations of
  at least 2 MiB; [`docs/prover.md`](docs/prover.md)).
- `crates/upstream`: leanVM `10a632c8`'s crates, vendored in leanVM's layout (its README lists them and every change),
  and leanVM `6a633f64`'s aggregation, with a faster prover and three memory modes (`full`, `medium`, `low`; the same
  proofs), which `mobile/aggregate` runs on the benchmarks' openings, and its stock prover (`dispatch`), which makes U.
- `mobile/`: the phone benchmarks (`android`, `ios`, with `crates/membership/ios_bench`) and the aggregation of the
  openings (`aggregate`), and the recursion with its aggregation in one process, their setups overlapped (`e2e`);
  [`docs/mobile/PHONES.md`](docs/mobile/PHONES.md).
- `params/`: π2's rounds, each commitment one table by unique decoding at leanPCS's level 0 (Python,
  `python3 -I params/<file>.py`): the rounds alone, not a security level.
- `formal/`: the Lean 4 proofs ([`formal/README.md`](formal/README.md)).

## Numbers

The single home of the current figures. Security in bits is the worst case over every adversary and every number of
calls `T` of the permutation (the adversary's and the honest parties' the bound charges): `−log₂ sup_T min(1, ε)/T`,
`ε` the Lean's bound. Gas is transaction gas without the 21,000 base and the per-transaction and
per-frame costs: standard `4 · tokens + execution + 5,000`, floor `64 · len(data) + 5,000` (EIP-7976), the larger paid
(`evm_link::frame::proof_frame_gas`; `gas_report`, `chain_d8t`, `chain_s32`; [`docs/frame.md`](docs/frame.md)).
Every figure assumes EIP-8563 as in its PR 12961 (`KECCAKF1600` at `0x21`, 60 gas: provisional), and a PIOP address of
20 nonzero bytes (a frame that pays its standard gas pays 4 tokens a nonzero byte of its claim, 1 a zero byte).
Provers: membership's and ML-DSA-87's on an Apple M4 Max MacBook Pro, 8 threads; the recursion's on an Intel Core
i9-13900K, 8 threads (`taskset -c 0,2,4,6,8,10,12,14`, 2026-12-31, a quiet machine). At eight signatures the 1-minute load
ranged from 1.5 to 5.7 for D8t and 3.7 to 4.8 for S32. Their opening aggregations ran at loads of 1.5 to 2.8 and
2.8 to 3.3 respectively. Every opening by `lean_pcs_prover` ([`docs/prover.md`](docs/prover.md)); the phones:
[`docs/mobile/PHONES.md`](docs/mobile/PHONES.md). The recursion columns are the recursion benchmarks at 8 signatures,
on `bench.sh`'s guest `target/bench/guests/xmss8.guest`: **recursion Slow-Prover/Low-Gas**, π2 in D8t's rows of 8;
**recursion Fast-Prover/High-Gas**, π2 in S32's rows of 32 with the block fold. Their times and peaks are one run
each of `leanvm_rec`'s `tests/pipeline.rs` (`PI2_ROWS=8` or `32`, `PIPELINE_REPEAT=5`, the median
of 5 warm passes, low memory, the larger of the cold peak and `/usr/bin/time` after the warm passes) and of `aggregate --threads 8 --repeat 5` on
`recursion_statement`'s file; their frames, gas and circuits are `tests/middle.rs`'s (`chain_d8t`, `chain_s32`). The
commands: "Build and test".

| | Membership (v5g) | Recursion, Slow-Prover/Low-Gas (π2v12, D8t) | Recursion, Fast-Prover/High-Gas (π2v12, S32) | ML-DSA-87 (v5p) |
|---|---|---|---|---|
| Proof frame | **314 B**: claim 74 (lengths 2, key 32, msg 40: `h40("membership-msg", y ‖ root)`), statement 40, transcript 200 (`W`'s and `T`'s roots 80, five scalars 120) | **522 B**: claim 66 (lengths 2, key 32, msg U's public input 32), statement 40, transcript 416 (M's claim hashes 120, π2's stream 296) | **786 B**: as Slow-Prover/Low-Gas, transcript 680 (π2's stream 560: the block fold's cubic, 4 coefficients, and the half row's 16 values at `t`) | **314 B**: as membership's, msg `h40("mldsa87-msg", μ)` |
| PIOP execution (pure context) | 11,340 (the transcript's 5 and the statement's 19 `KECCAKF1600`) | 22,407 | 38,860 | 11,151 |
| `limits.execution` (+ `COLD_ACCOUNT_ACCESS`) | 13,940 | 25,007 | 41,460 | 13,751 |
| Gas, standard / floor, **paid** | 23,820 / **25,096** = 64 · 314 + 5,000 (floor) | 38,215 / **38,408** = 64 · 522 + 5,000 (floor) | **58,892** (standard) / 55,304 | 23,631 / **25,096** (floor) |
| PCS claims | 3 | 6 (M's 3, π2's 3) | 6 (M's 3, π2's 3) | 3 |
| Contract code (EIP-170: 24,576 B) | 5,529 B | 10,769 B | 18,790 B | 5,476 B |
| Circuit (used of all) | 3,899,810 rows of `2^22` | π2: 7,630,808 positions of `2^23` | π2: 3,543,520 of `2^22` (the block layout) | 4,041,744 rows of `2^22` |
| The prover end to end, the proof plus the aggregation of its openings (`mobile/aggregate`; the EIP's prover table), 8 threads, the medians of 3 interleaved runs: membership and ML-DSA-87 on the Apple M4 Max (2026-12-28, before ML-DSA-87's `2^22` rows; `bench.sh`), the recursion on the Intel Core i9-13900K (2026-12-31, one run on a quiet machine; the commands above); phones: [`docs/mobile/PHONES.md`](docs/mobile/PHONES.md) | 2.35 s (1.891 + 0.464), M4 Max | 3.06 s (1.923 + 1.138), i9-13900K | 2.08 s (0.944 + 1.137), i9-13900K | 2.60 s (2.134 + 0.464), M4 Max |
| Peak memory (RSS): the proof, the aggregation (the machines and dates of the row above) | 4.90 GiB, 2.61 GB | 1.83 GB, 4.75 GB | 1.03 GB, 4.74 GB | 6.02 GiB, 2.61 GB |
| Soundness (the Lean) | **157.3 bits** | no proved figure for the composed chain (below) | no proved figure, as Slow-Prover/Low-Gas | **157.32 bits** (v5p; its contract tested, not proved, to be its verifier) |

- **Phones** ([`docs/mobile/PHONES.md`](docs/mobile/PHONES.md), the proof plus the aggregation of its openings into one
  leanVM proof): on 2026-12-28 membership takes 9.0 s on the Pixel 10, 12.9 s on the Pixel 8a and 5.7 s on the
  iPhone 18 Pro; before leanPCS's unique-decoding level 0 (2026-12-24), membership took 5.6 s to 62 s. The recursion's
  chain has no phone measurement.
- **The aggregation of the openings** into one leanVM proof (`mobile/aggregate`, its README), its default mode, 8
  threads: on the M4 Max (`bench.sh`, 2026-12-28, before ML-DSA-87's `2^22` rows), membership's 3 in 0.464 s,
  ML-DSA-87's 3 in 0.464 s (2.61 GB); on the i9-13900K (2026-12-31, the median of 5 warm proofs), Slow-Prover/Low-Gas's 6 in
  1.138 s (4.75 GB) and Fast-Prover/High-Gas's 6 in 1.137 s (4.74 GB); `medium` and `low` give the same proof with less memory,
  slower ([`mobile/aggregate`](mobile/aggregate/README.md)).
- **At 128 and 400 signatures** U uses rate 1/2. M sends 3,056 bytes (`h = 14`), and π2 computes 57 Keccak-f calls.
  D8t uses 7,630,808 positions and pays 38,408 gas for 522 B. S32 uses 3,543,520 positions and pays 58,892 gas
  for 786 B (`chain_d8t`, `chain_s32` on `xmss128.guest` and `xmss400.guest`).
  At 128 signatures the low-memory chain took 1.869 s in D8t (load 2.0–3.1) and 1.374 s in S32 (load 2.5–2.9).
  At 400 it took 2.236 s in D8t (load 2.5–3.2) and 1.734 s in S32 (load 4.4–5.0).
  The opening aggregates measured on 2026-12-31 at load 3.0 to 4.4 took 1.142 s and 1.140 s in D8t,
  1.133 s and 1.138 s in S32, at 128 and 400 signatures respectively.
- **Membership and ML-DSA-87 pay their floor** (25,096), above their standard gas by 1,276 and 1,465.
- **Fast-Prover/High-Gas pays its standard gas**: past its floor (55,304) by 3,588 at 8 signatures (its
  transcript's chain and its statement's `h40` run on EIP-8563's `KECCAKF1600`, 60 gas a permutation, the sponge's
  words moved and XORed by hand). So its price depends on the zero bytes of its claim (12 gas each: the address,
  the public input).
- **The openings' sizes** (membership): 521.8 / 481.2 / 583.4 KiB (`W`, the index, `T`; ML-DSA-87's 482.3 / 481.1 /
  562.7): level 0's 345 queries.
- **π2's circuit** at 8 signatures uses 57 Keccak-f calls. D8t fills 91.0% of `2^23` (7,630,808 positions,
  95.9% of the 7,955,136 allocated). S32 fills 84.5% of `2^22` (3,543,520 positions, 85.3% of the 4,155,968
  allocated). Each of M's claims is hashed separately with its tag. A shape that does not fit drops the last hashes, and
  the contract encodes those claims itself ([`docs/recursion.md`](docs/recursion.md) §5).
- **Capacity**: π2's `2^23` positions (S32's `2^22`) hold M at 8, 128 and 400 signatures. After block padding, S32 has
  0.9% free at each signature count. leanPCS commits up to `2^32` words ([`docs/pcs.md`](docs/pcs.md)).
- **Soundness** (the Lean, bits as above). Membership: 157.3 bits (`ksBound`, a sum of named terms at `T = Q + 2^30.25`,
  the game's calls with the index's honest opening: the PIOP's rounds `2^-164.19` a call, `s` the dominant round, two
  words a commitment (the sole candidate of the word under the root, in each of the word's two readings,
  [`formal/README.md`](formal/README.md)), [`docs/membership.md`](docs/membership.md) §4; the four extractions' `4 ·
  2^-160` (three openings and the index) the limit; the states `g(6g + 2)/2^320`, the frame's `h40` collision
  `g²/2^320`); completeness 159.0. Zero knowledge: 156.2 bits, `2^-123.2` a proof over its `2^33` calls (`zkBound =
  28/2^128 + (Q + 2^35)/2^166 + (Q + 2^90)²/2^397`: the honest proof's own degenerate challenges, level-0 fold
  coordinates in `K` and `s` near `sNear` charged once each; `α ∈ alphaBad` and `t = 1` charged on every call in the
  first step, `2^-168` a call of the bound's `2^-166`, and once in the last), for uniform coins. ML-DSA-87: 157.32 bits
  (`Plain.Model.ksBound`: membership v5g's terms at `2^22` rows, `2^-164.19` a call, the four extractions' `4 · 2^-160`
  the limit). The recursion has a bound for each layer in its own model. π2's `OuterReduction` charges `pi2Bound` and
  the probability of an `h40` collision at Keccak-f[1600]. Both readings of M have the same bound
  (`LeanPCS.Security.Middle.ksBound`). The stock bound applies to U in its own model
  ([`formal/README.md`](formal/README.md), "What is proved").
  The quadratic terms (the collisions of the transcripts' 40-byte chain states, of leanPCS's digests, of the frame's
  `h40`) cost about one bit: membership 157.98 → 157.32, ML-DSA-87's v5p 157.98 → 157.32 (the linear terms alone, then
  all). They are the Lean's charges (`/2^315` in π2's `pi2Bound`), which reach 1 near `2^157` calls, not a
  320-bit birthday bound. The statement: `h40` (SHAKE256-320) collisions, `T²/2^320`, 160.0 bits; over `π`, membership's
  message binds `(y, root)`, its tree the leaf at a given position, and the leaf and `y` bind `x`, 160.0 bits each
  (`Membership.Tree`: `msgCollision_le`, `treeCollision_le`, `leafCollision_le`, `yCollision_le`, composed in
  `consumer_binds`; not part of `EipFormal.theorems_hold`; at the fixed Keccak-f[1600], SHAKE256's collision resistance,
  which no theorem bounds). The rounds alone (openings at `2^-160` a query, each commitment one table), not a
  security level: π2 159.99 bits in both folds ([`docs/recursion.md`](docs/recursion.md) §7).

## What is tested

The deployed code rests on these tests (and on the Lean, "Status"):

- **The contracts = the Rust verifiers**: each contract on every input byte flipped, the frame's attacks (statement
  bytes, lengths, key, cuts, claims swapped or changed) rejected, the honest frame accepted with exactly its
  `limits.execution` and its statement proven by the real openings (`membership/evm/src/v5z_tests.rs`,
  `src/adversarial.rs`; `leanvm/rec/tests/pi2_real.rs`, `pi2.rs`, `d8t_attacks.rs`); the contracts' statement = the
  Rust `pcs_statement` (`pcs_claim/tests/evm_statement.rs`); every EIP draft test vector
  (`pcs_claim/tests/eip_vectors.rs`).
- **Pins**: `leanvm/rec/tests/middle.rs` pins the stock rate, M's stream length, π2's permutations, the frame and the
  paid gas in D8t and S32 at 8, 128 and 400 signatures; the membership tests pin its proof and openings (`quotient`'s
  `v5z::tests::proofs_are_pinned`); the recursion's proofs are not pinned, `pipeline.rs` checks that every pass's four
  proof prints are the first pass's.
- **leanPCS**: every opening byte-equal to `lean_pcs_prover`'s dense one and accepted by `lean_pcs_verifier`
  (`pcs_claim/tests/lean_pcs_reference.rs`; the deployed layouts' paths, `review_deployed_layouts.rs`).
- **Membership**: the statement's bytes against Python's `hashlib` (`statement_known_answer`) and the circuit's `h40`
  (`h40_matches`); a consumer in the test EVM rebuilding the real frame's claim from its stored root and its `y`
  (`a_consumer_recomputes_the_message`); the conic's binding, the pole condition (P5z) asserted by `Index::new`, the
  revealed values' rank at full size (`quotient/tests/v5z_hiding.rs`); the masked and pruned layouts cancel the view
  at full size and at leanPCS's query counts (`pcs_claim::mask`'s tests).
- **The recursion**: the chain end to end in both folds at 8, 128 and 400 signatures (`leanvm/rec/tests/middle.rs`,
  ignored, on `LEANVM_GUEST`: U, M and π2 proved, π2's witness replayed on M's stream, the six openings verified, the
  frame accepted by the EVM harness, a changed U, M stream, transcript byte or statement byte rejected); M's recorded
  graph = M's verifier on real streams and on streams that are no proof, and false statements end to end
  (`review_recursion.rs`, ignored); π2's circuit audited from its description alone, D8t and S32, with targeted cheats
  (`circuit_audit.rs`, ignored), the compiler's rejections (`compile_rejects.rs`); the block fold (`pi2.rs`; on the
  real circuit, `pi2_real.rs`, ignored) and a dropped claim (`pi2_real.rs`); M on honest and false tables and its
  packed χ argument (`leanvm/middle/tests/circuit.rs`, `leanvm/packed_chi/tests/keccak.rs`); the fixed circuit on stock proofs, tampered proofs
  and openings, and its transcript gadget against upstream's
  (`leanvm/verifier_circuit/tests/{walk,whir,transcript}.rs`), M's setup against a proof's circuit
  (`verifier_circuit/tests/middle.rs`'s `a_stock_proof_has_a_middle_proof`).
- **ML-DSA-87**: the reference against OpenSSL (`mldsa/circuit/tests/openssl.rs`: the key from its seed, its
  deterministic signature, both signatures accepted); the circuit satisfied by both signatures' cells, its plain proof
  verified with its openings, another `μ` or a changed value failing (`tests/circuit.rs`); its rows the Lean's
  (`lean_circuit_dump.rs`); v5p on a small circuit, pinned, with tampering (`quotient`'s
  `v5z::tests::the_plain_variant`) and against the cheating prover and broken assertions
  (`plain_cheats_fail_the_copy_claim`); the plain contract = `verify_with` on a real proof's every input bit at `2^17`
  rows (`evm`'s `the_plain_contract_is_its_verifier`) and at every size to `2^23` on random inputs, degenerate proofs,
  every bit and every other length (`the_plain_contract_agrees_at_every_size`); the ML-DSA-87 contract itself: the
  honest frame accepted, a flipped bit rejected (`tests/gas.rs`, ignored).
- **Trusted**: the Rust provers, for completeness; Keccak-f[1600] as a random permutation; that the bytecode computes
  the recorded graph (by tests); for the membership prover's zero knowledge, ChaCha12's pseudorandomness under its
  Keccak-256 KDF's key. The deployed setups (M's `F` root and `IV_M`, π2's `σ` roots) being the honest commitments of
  their words is a deployment hypothesis (`ModelIsDeployed`). The Rust checks M's
  setup against the circuit of a proof (`a_stock_proof_has_a_middle_proof`).

## Security notes

- **Claims on one commitment may be proven separately**: unique decoding at leanPCS's level 0 binds the root to one
  table. Soundness only: for zero knowledge, see "One opening per masked commitment".
- **leanPCS** is checked by `lean_pcs_verifier` (the reference) and made by `lean_pcs_prover`, byte-equal across
  `pcs_claim`'s options to its dense commitment and opening (tested at `2^16` and `2^17` by default, up to `2^32` words
  ignored). Its tables rest on [BCIKS20] at level 0 (unique decoding) and on [Jo26] and the sharp Johnson list after it.
  The statement's `h40` is SHAKE256-320 (one sponge call, computed in contracts with EIP-8563's `KECCAKF1600`),
  collisions at `2^160`; the tags `leanPCS-claim` and `leanPCS-statement`, each zero-padded to one 32-byte word
  (`tag32`, `evm_link::wire`), keep its two uses apart.
- **One opening per masked commitment.** The membership proof's `W` and `T` are opened exactly once each, one claim
  each; a second opening, or a batching of their claim with another, is outside Theorems 1 and 5 and may leak the
  witness. The API enforces it: `Tables` is opaque and not `Clone`, `verifier::open` takes it by value and opens `W`
  and `T` once each, `quotient::opening::open_once` is crate-private, and the deterministic
  `prove_with_seed_insecure` (and `Randomness::derive_insecure`) are for tests and benchmarks only: a chosen or
  repeated seed breaks zero knowledge.
- **Hiding.** leanPCS's openings are not zero knowledge; the membership proof is, by its masked layouts and padding
  rows ([`docs/membership.md`](docs/membership.md): Theorems 1 and 5, the pruned layouts' Lemmas 3' and 6', `T`'s
  Merkle hybrid from a leaf's second sponge block), argued and tested, and proved in the Lean for uniform coins given
  `wiringCheck` (one proof, a proof after calls; "Numbers"); `layout::MASK_EMPTY_GROUPS` restores the
  masks of `T`'s empty groups. Masks and padding come from ChaCha12 keyed by a Keccak-256 KDF of an OS seed, the label
  and the cells' digest (`prover::Randomness::derive`): zero knowledge is computational.
- **π2's IV binds at `2^128`**: it binds π2's width and layout through its circuit's Keccak-256 digest
  (`Circuit::digest`), and M's circuit, U's class and the program through `IV_M` (M's circuit's Keccak-256 digest, the
  class bytes and `F`'s root), so at `2^128` collision resistance, not `2^160` ([`docs/recursion.md`](docs/recursion.md)
  §6, [`docs/middle.md`](docs/middle.md) §7); harmless for a fixed deployment, whose IV is a constant of its code.
- **Using a proof frame**: a consumer tests `HASCLAIM(LEANPCS_VERIFIER, …)`, never the PIOP contract's own claim. The
  frame binds no transaction: membership's `msg` is only `h40("membership-msg", y ‖ root)`, π2's U's public input and
  ML-DSA-87's `h40("mldsa87-msg", μ)`, so what a consumer authorizes must be in them ([`docs/frame.md`](docs/frame.md);
  the EIP draft's Security Considerations). A membership consumer stores and compares the 40-byte root whole (a
  `bytes32` key of it brings the tree back to `2^128`).

## Remaining

- **The Lean** ([`formal/README.md`](formal/README.md), "What is proved"; the chain's:
  `formal/LeanPCS/Security/Middle.lean`, `formal/Proofs/chain`), each with what would close it:
  - The deployment hypotheses and the honest prover hypothesis for chain completeness
    ([`formal/README.md`](formal/README.md), "Hypotheses"). The witness check has a runner at the deployed root.
    Its value at every root is an assumption (`witnessUniform`).
  - Composition at the fixed Keccak-f[1600] and zero knowledge for M and the chain
    ([`formal/LIMITATIONS.md`](formal/LIMITATIONS.md)).
  - Membership's relation evaluates `h40` at the fixed Keccak-f[1600]: from a witness of `msg` to a consumer's
    `(y, root)` is SHAKE256-320's collision resistance there, unbounded (inherent to a circuit computing the real
    Keccak-f); `Membership.Tree` proves its analogue over `π`, outside `EipFormal.theorems_hold`.
  - Simulation-extractability's exclusion is the simulator's own predicate: fix it in `LeanPCS.Security`, or ask
    freshness of the statement and proof instead.
  - The evaluated checks run as compiled code, not in the kernel.
  - ML-DSA-87 (the README's "ML-DSA-87 and v5p"): its contract is tested, not proved, to be its verifier (record v5p's
    graph, as membership's: about 1,500 lines of Lean, membership's being written for its own graph and size); keys
    other than OpenSSL's (the builder's assertions are evaluated at one key); its `μ`, as membership's `msg`, at
    SHAKE256-320's collision resistance.
- Membership: the prover's memory toward 2 GiB (the index and the working buffer at `T`'s commitment).
- leanVM: classes past 400 signatures are not measured (S32's `2^22` keeps 0.9% after its blocks' padding); the chain
  on phones (`mobile/e2e`, the Android and iOS runners).

## Provenance and licensing

The Rust code under `crates/` is derived from [leanVM](https://github.com/leanEthereum/leanVM) (Copyright (c) 2026
leanEthereum) and is licensed, like leanVM, under the MIT license ([`LICENSE-MIT`](LICENSE-MIT)) or the Apache License
2.0 ([`LICENSE-APACHE`](LICENSE-APACHE)), at your option. Every file says where it comes from in its first lines, and a
derived file lists its changes against upstream in its header.

- **leanVM `10a632c8`, vendored in `crates/upstream`** (branch `lean-pcs-zk-for-free`): `lean_pcs_verifier`,
  `lean_pcs_prover`, `verifier` (as `leanvm_verifier`), `primitives`, `parallel`, `keccak256`, `allocator`,
  `fiat_shamir_prover`, `bench_harness`, `isa` and `pcs` (in `pcs_claim`'s masked-layout tests only). Its README lists
  what each is used for and every change against upstream.
- **leanVM `6a633f64`, vendored in `crates/upstream`** (branch `lean-pcs-zk-for-free`): `aggregation`, `claims`,
  `dispatch`, `isa`, `zkdsl_compiler`, `lean_xmss`, `lean_sphincs`, `lean_da`, `prover/lean_vm_core`,
  `prover/keccak_gkr` and the guest `guests/lean_ethereum.py`, on the shared crates above (6a633f64's `verifier`); the
  same README.
- **leanVM `3f48028f`, Lean** (branch `lean-pcs-zk-for-free`): leanPCS's Lean statements and proofs are derived from it
  (MIT OR Apache-2.0) and are this repository's own code, cut to what its theorems and runners use
  (`formal/LeanPCS/Spec/{Field,Keccak,LeanIsa}.lean`, `formal/LeanPCS/Spec/{Verifier,Prover,LeanPcs}`,
  `formal/LeanPCS/Security/{Rpm,LeanPcs}.lean`, `formal/Proofs/{leanpcs,fast}`; [`formal/README.md`](formal/README.md),
  "Layout"), and `docs/leanpcs/zk_for_free.tex`, which explains the construction (adapted here to a commitment without
  an out-of-domain answer).
- **leanVM `bindings-v0.26.0` (`5693a0f899`), Lean**: a Lake dependency (`lean-vm`), not a copy. `formal/Proofs/stock`
  reads its stock theorems and `formal/Proofs/leanpcs` its `ToMathlib` lemmas. Its 398 stock modules are byte-equal to
  those of `6a633f64`.
- **From leanVM `42422001`**: `crates/leanvm/statement` (from its `crates/verifier`: the field, the multilinear
  helpers, the transcript's channel; new here: the transcript chain, the wide challenges, the EVM recorder).
- **From leanVM `9d50c92a3`**: the benchmark guest (its `lean_compiler`, `leanvm_core` and `rec_aggregation`), which
  `mobile/e2e/stock-guest/prepare.sh` unpacks into `target/` and patches (`fixture.patch`); `fixture.rs` converts its
  program to the stock ISA.
- **From leanVM `651453c6`** (branch `PCS-openings-aggregation`): `crates/membership/quotient` (the protocol of
  `flock::quotient`, its Cantor-basis domain, wiring, transcript; new here: the χ gate, the SHAKE256-320 statement, the
  claims and zero knowledge), `crates/membership/evm` (bytecode generator, recording scalar), and leanVM's Lean
  `formal/quotient`, as `formal/Proofs/base`'s `Base.QuotientSecurity.*`.
- **New here**: `crates/leanvm/{verifier_circuit,middle,packed_chi,rec,gf2_linear}`, `crates/mldsa/circuit`, `crates/evm_link`,
  `crates/pcs_claim`, `crates/prover_alloc`, `params/`, and every other file of `formal/`. The workspace `Cargo.toml`
  and `rustfmt.toml` follow leanVM's.
- **Lean**: every other git dependency is pinned at leanVM `3f48028f`'s revisions (Lean and
  [Mathlib](https://github.com/leanprover-community/mathlib4) `v4.36.0`,
  [CompPoly](https://github.com/Verified-zkEVM/CompPoly), [ArkLib](https://github.com/Verified-zkEVM/ArkLib),
  [VCVio](https://github.com/Verified-zkEVM/VCVio), [PolyFun](https://github.com/Verified-zkEVM/PolyFun), Apache-2.0;
  [Clean](https://github.com/Verified-zkEVM/clean), MIT); files adapted from leanerVM `mumbai` `6175f1a0` (MIT OR
  Apache-2.0) say so in their headers.
- **Third-party credits** carried by derived files: [succinctlabs/flock](https://github.com/succinctlabs/flock) (MIT
  OR Apache-2.0), [Plonky3](https://github.com/Plonky3/Plonky3) (MIT OR Apache-2.0),
  [binius64](https://github.com/binius-zk/binius64) (Apache-2.0), [bolt-rs](https://github.com/bcc-research/bolt-rs)
  (MIT).

## Conventions

- **Layout.** A crate's directory is its package name without its group's prefix: `crates/membership/*`,
  `crates/leanvm/*` (`leanvm_*`; `statement` is `leanvm_statement`; `gf2_linear`, `packed_chi`), `crates/mldsa/*` (`mldsa_*`). What leanVM
  has is vendored at one revision in `crates/upstream`, in leanVM's layout, so that it can be changed here. Design
  documents live in `docs/`, one a line of work, current only (git keeps the history); each crate's README says what it
  is, how to test it, and where its design is.
- **Figures.** Current figures live in "Numbers" above; design documents give the figures their design explains.
- **Names.** A transcript's or IV's tag (`membership-v5g`, `leanvm-rec-pi2v12`, …) names its PIOP's version, not
  leanPCS's: while nothing is deployed, a change of the claim's bytes keeps the tags and the claim's version 1 (a proof
  for other claim bytes fails on its lengths).
- **Lean-facing outputs.** These tests and examples write the inputs of `formal/`'s differential runners, or check
  the files there they generated (`*_lean_is_current`; `LEAN_WRITE=1` or the `write_*` tests rewrite them); a change of
  their output goes with the Lean side ([`formal/README.md`](formal/README.md), "Differential runners"):
  - membership: `crates/membership/quotient/tests/{lean_data,lean_chacha_vectors}.rs`,
    `crates/membership/quotient/examples/v5z_statement_vectors.rs`, `crates/membership/evm/src/{lean5,lean_evm}.rs`;
  - the frame: `crates/pcs_claim/tests/lean_eip_vectors.rs`;
  - M and π2: `crates/leanvm/rec/tests/{lean_middle_data,lean_release_data}.rs` and
    `crates/leanvm/rec/tests/{lean_d8_circuit,lean_pad_counts,lean_pi2_prover}.rs`;
  - ML-DSA-87 and v5p: `crates/mldsa/circuit/tests/{lean_circuit_dump,lean_fips204_vectors}.rs`,
    `crates/membership/quotient/examples/v5z_statement_vectors.rs --plain`.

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
cargo test --release -p evm -- --ignored --nocapture gas_report          # the contract's gas (v5g)

# the leanVM line: a prepared guest of N signatures at the stock rate 2^-R (R = 2 at 8 signatures, 1 at 128 and 400),
# from a git directory that holds leanVM 9d50c92a3 (bench.sh's target/bench/leanvm.git by default)
sh mobile/e2e/stock-guest/prepare.sh <leanVM git dir>
cargo build --release --manifest-path mobile/e2e/stock-guest/Cargo.toml --target-dir target --bin guest
mkdir -p target/bench/guests && target/release/guest <N> <R> target/bench/guests/xmss<N>.guest
export LEANVM_GUEST=$PWD/target/bench/guests/xmss<N>.guest
cargo test --release -p leanvm_verifier_circuit -p packed_chi -p leanvm_middle -p leanvm_rec
cargo test --release -p leanvm_rec --test middle -- --ignored --nocapture \
  --test-threads 1                                                       # guest → U → M → π2, frame, gas, both folds
cargo test --release -p leanvm_rec --test pipeline -- --ignored \
  --nocapture                                                            # guest → U → M → π2, timed (PI2_ROWS=32: S32)
cargo test --release -p leanvm_rec --test circuit_audit -- --ignored --nocapture        # the circuit audited
cargo test --release -p leanvm_rec --test review_recursion -- --ignored --nocapture     # M's graph, false statements
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture             # block fold, dropped claim
cargo run --release -p leanvm_rec --example recursion_statement -- <file.pcs>          # the statement, its openings

# ML-DSA-87
cargo test --release -p mldsa_circuit                                    # circuit, plain proof, OpenSSL, Lean data
cargo bench -p mldsa_circuit --bench mldsa                               # the prover
cargo test --release -p mldsa_circuit --test gas -- --ignored --nocapture        # the contract's gas (v5p)

# the benchmarks: membership; recursion Slow-Prover/Low-Gas and Fast-Prover/High-Gas, leanVM at XMSS=8 signatures in
# D8t and S32 (the EIP draft's); ML-DSA-87; each proof, then its openings aggregated by mobile/aggregate (prepares the
# guest once, ends with the table, prover = proof + aggregation; docs/prover.md)
LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0,2,4,6,8,10,12,14" REPEAT=3 sh bench.sh

# the soundness model
python3 -I params/leanvm_rec_params.py
```

A prepared guest holds the program, witness, public input, stock rate and execution sizes (`leanvm_rec::guest`).
The Lean builds (a Linux machine with 64 GB of RAM for 32 threads, about 3 min, Lean
and Mathlib `v4.36.0`; leave out `.lake` and `.packages` when copying the repository):
[`formal/README.md`](formal/README.md).
