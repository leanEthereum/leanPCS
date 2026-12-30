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
  [`docs/pcs.md`](docs/pcs.md)). A leaf of its tree lists its 64 lanes from lane 0, as leanVM's does since `eaeedfd1`
  (its pull request 1289): the same claims, openings and statements as leanVM's `lean_pcs` there (its pinned digests
  at `n = 16 … 20` and 24, 26, 28 are `lean_pcs_prover`'s here). leanVM `10a632c8` is vendored in `crates/upstream`
  ([`crates/upstream/README.md`](crates/upstream/README.md)); `lean_pcs_prover` makes every commitment and opening,
  `lean_pcs_verifier` is the reference verifier.
- **The Lean does not follow yet.** `formal/` states and proves the protocols before the leaf's order changed: leanPCS's
  leaves from the last lane down, π2v12 with `Q`'s zero slots last, the Merkle hybrid of membership's zero knowledge on
  the old sponge blocks, and the previous proofs' data in its differential runners. Until it follows, every sentence
  below about what the Lean proves is about that protocol, and the Rust tests that compare with `formal/`'s files fail
  (`graph_lean_is_current`, `keccak_graph_lean_is_current`, `membership_lean_data_is_current`,
  `mldsa_circuit_data_is_current`; ignored: `lean_keccak_vectors`).
- **The membership benchmark, v5g** ([`docs/membership.md`](docs/membership.md)): a zero-knowledge SHAKE256-320 Merkle
  membership proof as the PIOP contract of a proof frame (the leaf and the tag `y` the two halves of one SHAKE256 of
  `x`, the tree and the message `h40("membership-msg", y ‖ root)` by `h40` with their own tags; their binding:
  "Numbers"). Three claims on two
  commitments and the circuit's; zero knowledge over plain WHIR by the masked layouts of `W` and `T` (pruned to the
  lanes the constructions use) and random padding rows; three revealed row values (`X, C, V + Y`) bound by one claim on
  a conic. Transcript `membership-v5g` on the PIOPs' one chain (`evm_link::chain`: the stream's bytes as sent, the
  circuit's IV in the seed, `t, r` from one step; 5 permutations, the contract on EIP-8563's `KECCAKF1600`).
- **The recursion benchmarks, leanVM proofs by recursion, π2v13** ([`docs/recursion.md`](docs/recursion.md)): π2 proves
  π1-rec4's verifier minus its openings ([`docs/pi1.md`](docs/pi1.md)). π2's PIOP: the linear copy argument with virtual
  pushes (one claim on `Q`), a constant-free circuit, a setup committing `σ` alone. π2's circuit computes the hashes
  `h40("leanPCS-claim", c)` of π1's three claims, the transcript carries them, and the contract returns `pcs_statement`
  of π1's and π2's claims. **Recursion Slow-Prover/Low-Gas**: Keccak-f in D8t's rows of 8 at `2^24` positions
  (transcript `leanvm-rec-pi2v13`). **Recursion Fast-Prover/High-Gas**: S32's rows of 32 at `2^23` positions with the
  block fold (every product in one half of the row, so the row's form is a sum over two points of a line: one cubic
  round, the half row's 16 values, one claim on `W`, `σ(t)` solved for; transcript `leanvm-rec-pi2v13-block`;
  `PI2_ROWS=32`; the IV binds the width and the layout). IV tag `leanvm-rec-iv-v7`. π1 is the same in both (transcript
  `leanVM-univar-v4`). π1's and π2's transcripts are one chain with a 40-byte state (`evm_link::chain`: SHAKE256's
  sponge with its own domain byte `0x02`, so that no chain input is a SHAKE256 input; the contract runs it with
  EIP-8563's `KECCAKF1600`; [`docs/pi1.md`](docs/pi1.md) §4, [`docs/frame.md`](docs/frame.md) §4).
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
  draft's "Why 40-byte hashes and a direct key"); the PIOPs at about 155 to 157 (bits as in "Numbers"), their
  openings' extraction the limit; every transcript is the one chain with a 40-byte state (`evm_link::chain`).
- **Reviews**: every protocol change is reviewed adversarially (soundness, zero knowledge, the contract against the
  verifier, the prover's unsafe code and determinism) before it is merged. The provers' speedups change no proof.
- **The Lean** (`formal/`, [`formal/README.md`](formal/README.md)) states the deployed protocols (`Spec`, transcribed
  from the Rust and checked against it), their end statements (`Security`) and proves them (`EipFormal.theorems_hold`)
  in the random-permutation model, on leanPCS's own Lean (`formal/Proofs/leanpcs`), each part from its own hypotheses:
  leanPCS's and π1-rec4's from none, membership's from two evaluated checks (the wiring's, and the deployed index
  commitment the honest one), the recursion's from six evaluated checks of the deployed data (among them π1's and π2's
  deployed setup commitments the honest ones, of a program whose last instruction is not a `JUMP`) and one named
  assumption (`WitnessUniform`: π2's evaluated check `witnessCheck` has, at every π1 setup commitment, its value at the
  deployed one; the circuit itself depends on the commitment; evaluated at the deployed ones and at six others each).
  Not proved: the recursion's knowledge soundness is a reduction to π2's proved bound plus π1's Fiat–Shamir and `h40`
  collisions at the fixed Keccak-f[1600], which no theorem bounds, and its completeness leaves π1's honest run at
  Keccak-f[1600] free; membership's relation evaluates `h40` at the fixed Keccak-f[1600], so from a witness of `msg` to
  a consumer's `(y, root)` rests on SHAKE256-320's collision resistance there, which no theorem bounds (its analogue
  over `π`: `Membership.Tree`); membership's simulation-extractability leaves out frames that reuse a simulated proof's
  commitments or openings. ML-DSA-87's (`Mldsa.Soundness`, outside `EipFormal.theorems_hold`), from six evaluated
  checks of its circuit for OpenSSL's key (the builder's assertions, the wiring, the key's bounds, v5p's permutation and
  pole checks, `pkKeyCheck`): an accepted frame's extracted cells spell a 64-byte `μ` (the frame's message
  `h40("mldsa87-msg", μ)`) and a signature whose sigEncode bytes ML-DSA.Verify_internal accepts under OpenSSL's public
  key for every `M′` of that `μ` (`knowledgeSoundness_bytes`); `μ` being a consumer's rests on SHAKE256-320's collision
  resistance at the fixed Keccak-f[1600], as membership's `msg`; its deployed index commitment is evaluated to be the
  model's honest one (`indexIsDeployed`), but its contract is tested, not proved, to be its verifier.
  Each statement, its bound and its scope: the README's "What is proved" (ML-DSA-87's: "ML-DSA-87 and v5p").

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

**leanVM proofs on the EVM, by recursion**: a leaf aggregate of leanXMSS signatures by leanVM's Keccak VM (leanVM
`9d50c92a3`: `42422001` with a `SHA3` table, one Keccak-f step a row). Its PIOPs and transcripts are at about 155 bits;
its commitments and claims are leanPCS's.

- `crates/leanvm/univariate` (π1-rec4, `KECCAK_REC4`): a univariate PIOP for the Keccak VM's statement (two proof
  commitments and one setup commitment, the bus as a grand product in a committed heap, every identity checked at one
  point, Flock on the Keccak-f block, one claim a commitment); its verifier (`verifier::reduce`, generic over the
  scalar), recorded for π2 (`contract`), and its prover (`prover/`). π1 has no EVM contract of its own.
- `crates/leanvm/rec` (π2): π1-rec4's recorded verifier compiled into π2's circuit (`circuit`: D8t, `2^24` positions,
  π1's three claims hashed into five-limb ports; or S32's rows of 32 at `2^23`, `keccak32`, its verifier with the
  block fold, `verifier::Fold`; the witness replayed per proof from a plan made once per circuit, `circuit::plan`),
  π2's PIOP and its contract (`pi2`), and the pipeline from a trace to both proofs (`pipeline`, low memory by default:
  `Q` committed in parts, its codeword not kept, the big-buffer arena).
- `crates/leanvm/statement` (`leanvm_statement`): the VM's tables, flushes and constraints, Flock's verifier, the
  Keccak-f block's terminal, the transcript chain (on `evm_link::chain`), the EVM recorder and code generator, the
  workloads.
- `crates/leanvm/flock`: π1's Flock prover (from leanVM `42422001`), with the Keccak-f block and the univariate-skip
  zerocheck. `crates/leanvm/gf2_linear`: the prover's GF(2)-linear maps.
- **The reference workload is 128 signatures**: `leanvm_rec::REFERENCE` = `leanvm_statement::shapes::reference()`
  (memory `2^20`, bytecode `2^18`), `contract::SetupRoots::REFERENCE`, and the real π1-rec4 proof
  `crates/leanvm/univariate/tests/vectors/keccak128_rec4.txt`. The benchmark is at 8 signatures (`bench.sh`, memory
  `2^16`; the real proof `keccak8_rec4.txt`); `keccak_rec4.txt` is at 400.

**ML-DSA-87 verification** (FIPS 204), a circuit of 5,201,163 of `2^23` rows proven by v5p.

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
  proofs), which `mobile/aggregate` runs on the benchmarks' openings.
- `mobile/`: the phone benchmarks (`android`, `ios`, with `crates/membership/ios_bench`) and the aggregation of the
  openings (`aggregate`), and the recursion with its aggregation in one process, their setups overlapped (`e2e`);
  [`docs/mobile/PHONES.md`](docs/mobile/PHONES.md).
- `params/`: π1-rec4's and π2's rounds, each commitment one table by unique decoding at leanPCS's level 0 (Python,
  `python3 -I params/<file>.py`): the rounds alone, not a security level.
- `formal/`: the Lean 4 proofs ([`formal/README.md`](formal/README.md)).

## Numbers

The single home of the current figures. Security in bits is the worst case over every adversary and every number of
calls `T` of the permutation (the adversary's and the honest parties' the bound charges): `−log₂ sup_T min(1, ε)/T`,
`ε` the Lean's bound. Gas is transaction gas without the 21,000 base and the per-transaction and
per-frame costs: standard `4 · tokens + execution + 5,000`, floor `64 · len(data) + 5,000` (EIP-7976), the larger paid
(`evm_link::frame::proof_frame_gas`; `gas_report`, `real_gas`, `real_end_to_end`; [`docs/frame.md`](docs/frame.md)).
Every figure assumes EIP-8563 as in its PR 12961 (`KECCAKF1600` at `0x21`, 60 gas: provisional), and a PIOP address of
20 nonzero bytes (a frame that pays its standard gas pays 4 tokens a nonzero byte of its claim, 1 a zero byte).
Provers: an Apple M4 Max MacBook Pro, 8 threads, every opening by `lean_pcs_prover` ([`docs/prover.md`](docs/prover.md));
the phones: [`docs/mobile/PHONES.md`](docs/mobile/PHONES.md). The recursion columns are `bench.sh`'s recursion benchmarks at 8 signatures
(medians of 3 interleaved runs, each the median of 5 warm passes of `tests/pipeline.rs`, low memory; the gas on the
committed proof `keccak8_rec4.txt`): **recursion Slow-Prover/Low-Gas**, π2 in D8t's rows of 8; **recursion
Fast-Prover/High-Gas**, π2 in S32's rows of 32 with the block fold.

| | Membership (v5g) | Recursion, Slow-Prover/Low-Gas (π2v13, D8t) | Recursion, Fast-Prover/High-Gas (π2v13, S32) | ML-DSA-87 (v5p) |
|---|---|---|---|---|
| Proof frame | **314 B**: claim 74 (lengths 2, key 32, msg 40: `h40("membership-msg", y ‖ root)`), statement 40, transcript 200 (`W`'s and `T`'s roots 80, five scalars 120) | **522 B**: claim 66 (lengths 2, key 32, msg π1's public input 32), statement 40, transcript 416 (π1's claim hashes 120, π2's stream 296) | **786 B**: as Slow-Prover/Low-Gas, transcript 680 (π2's stream 560: the block fold's cubic, 4 coefficients, and the half row's 16 values at `t`) | **314 B**: as membership's, msg `h40("mldsa87-msg", μ)` |
| PIOP execution (pure context) | 13,087 (the transcript's 5 and the statement's 19 `KECCAKF1600`) | 20,871 (the transcript 930, the claims and statement 4,925) | 38,955 (the transcript 1,446, the claims and statement 4,885) | 13,351 |
| `limits.execution` (+ `COLD_ACCOUNT_ACCESS`) | 15,687 | 23,471 | 41,555 | 15,951 |
| Gas, standard / floor, **paid** | **25,567** (standard) / 25,096 = 64 · 314 + 5,000 | 36,679 / **38,408** = 64 · 522 + 5,000 (floor) | **58,987** (standard) / 55,304 | **25,831** (standard) / 25,096 |
| PCS claims | 3 | 6 (π1's 3, π2's 3) | 6 (π1's 3, π2's 3) | 3 |
| Contract code (EIP-170: 24,576 B) | 6,121 B | 10,038 B | 18,858 B | 6,194 B |
| Circuit (used of all) | 3,899,810 rows of `2^22` | π2: 14,267,136 positions of `2^24` | π2: 6,164,320 of `2^23` (the block layout) | 5,201,163 rows of `2^23` |
| The prover end to end, the proof plus the aggregation of its openings (`mobile/aggregate`; the EIP's prover table), Apple M4 Max, 8 threads (2026-12-28, `bench.sh`, the medians of 3 interleaved runs); phones: [`docs/mobile/PHONES.md`](docs/mobile/PHONES.md) | 2.35 s (1.891 + 0.464) | 2.67 s (1.790 + 0.881) | 2.00 s (1.117 + 0.881) | 2.60 s (2.134 + 0.464) |
| Peak memory (RSS), the M4 Max: the proof, the aggregation | 4.90 GiB, 2.61 GB | 6.27 GB, 4.91 GB | 3.51 GB, 4.91 GB | 6.02 GiB, 2.61 GB |
| Soundness (the Lean) | **157.3 bits** | **155.4 bits**: π2 157.11, π1-rec4 by its recorded graph 155.64; besides two terms no theorem bounds (below) | **155.4 bits**: π2 157.11, π1-rec4 as in Slow-Prover/Low-Gas | **157.31 bits** (v5p; its contract tested, not proved, to be its verifier) |

- **The provers' times and memory above are from before the leaf's lanes were listed from lane 0** (2026-12-30). That
  change and π2v13 moved none of them: on the Ryzen 7 PRO 8700GE, 8 threads, medians of 5 interleaved runs before and
  after, membership 2.184 and 2.171 s, Slow-Prover/Low-Gas 2.565 and 2.550 s (3.44 GB both), Fast-Prover/High-Gas
  1.510 and 1.507 s (1.86 and 1.87 GB), ML-DSA-87 2.707 and 2.712 s; the aggregation of the openings on the EPYC, the
  fastest of 13 interleaved runs, 0.262 and 0.262 s (membership, ML-DSA-87), 0.477 and 0.477 s, 0.474 and 0.472 s
  (the recursions), the same peak memory. At 128 signatures the recursion is 0.9% slower (the Ryzen, the same
  medians: Slow-Prover/Low-Gas 4.164 and 4.202 s, Fast-Prover/High-Gas 3.095 and 3.121 s, the same memory): π1's
  stacks fill 37 to 41 of their 64 lanes, and the zeros of the others, which headed a leaf and shared a SHAKE256
  block, now end it and are hashed leaf by leaf (4 Keccak-f a leaf, from 3; at 8 signatures `C1` alone, `2^18` leaves).
  Placing π1's blocks from the top of their stacks would give the block back ("Remaining").
- **Phones** ([`docs/mobile/PHONES.md`](docs/mobile/PHONES.md), the proof plus the aggregation of its openings into one
  leanVM proof): on 2026-12-28 the Pixel 10 takes 9.0 / 10.0 / 7.7 s (membership, Slow-Prover/Low-Gas,
  Fast-Prover/High-Gas), the Pixel 8a 12.9 / 17.3 / 13.1 s and the iPhone 18 Pro 5.7 / 7.2 / 5.3 s; before leanPCS's
  unique-decoding level 0 (2026-12-24), recursion Fast-Prover/High-Gas took 4.5 s on a Galaxy S25, 13.2–17.1 s on an
  iPhone 13, a Galaxy A56 and a Galaxy S21, 46–47 s on 4 GB Androids (Slow-Prover/Low-Gas 6.3 s to 105 s, membership
  5.6 s to 62 s).
- **The aggregation of the openings** into one leanVM proof (`mobile/aggregate`, its README): on the M4 Max, 8 threads,
  its default mode (`bench.sh`, 2026-12-28): membership's 3 in 0.464 s, ML-DSA-87's 3 in 0.464 s (2.61 GB),
  Slow-Prover/Low-Gas's 6 in 0.881 s and Fast-Prover/High-Gas's 6 in 0.881 s (4.91 GB); `medium` and `low` give the same
  proof with less memory, slower ([`mobile/aggregate`](mobile/aggregate/README.md)).
- **At 128 and 400 signatures** the frames are the same (522 B; 786 B), and so is Slow-Prover/Low-Gas's paid gas
  (38,408, floor-bound). Slow-Prover/Low-Gas at 128: PIOP 21,678, standard 37,486, 10,423 B of code (400: 21,457,
  37,265, 10,318 B). Fast-Prover/High-Gas at 128: PIOP 39,179, standard and paid 59,211, 18,963 B of code (400:
  38,955, 58,987, 18,858 B). The same soundness (the Lean's bounds hold at 128 and 8 signatures).
- **Membership, ML-DSA-87 and Fast-Prover/High-Gas pay their standard gas**: membership past its floor (25,096) by 471,
  ML-DSA-87 by 735, Fast-Prover/High-Gas past its floor (55,304) by 3,683 at 8 signatures and 3,907 at 128 (its
  transcript's chain and its statement's `h40` run on EIP-8563's `KECCAKF1600`, 60 gas a permutation, the sponge's
  words moved and XORed by hand). So their price depends on the zero bytes of their claim (12 gas each: the address,
  the message or public input).
- **The openings' sizes** (membership): 521.8 / 481.2 / 583.4 KiB (`W`, the index, `T`; ML-DSA-87's 502.0 / 500.5 /
  585.0): level 0's 345 queries.
- **π2's circuit** fills 92.5% of `2^24` at 128 signatures (15,522,848 positions) and 94.1% at 400 (15,785,272); S32
  6,702,848 and 6,821,856 of `2^23` (79.9%, 81.3%); each of π1's claims hashed on its own with its tag. A shape that
  does not fit drops the last hashes, and the contract encodes those claims itself: `F`'s claim dropped at 128
  signatures gives 794 B and 55,816 gas (the floor; `dropped_claim_end_to_end`,
  [`docs/recursion.md`](docs/recursion.md)).
- **Capacity**: π2's `2^24` positions (S32's `2^23`) hold π1-rec4 at 400 signatures; leanPCS commits up to `2^32`
  words ([`docs/pi1.md`](docs/pi1.md)).
- **Soundness** (the Lean, bits as above). Membership: 157.3 bits (`ksBound`, a sum of named terms at `T = Q + 2^30.25`,
  the game's calls with the index's honest opening: the PIOP's rounds `2^-164.19` a call, `s` the dominant round, two
  words a commitment (the sole candidate of the word under the root, in each of the word's two readings,
  [`formal/README.md`](formal/README.md)), [`docs/membership.md`](docs/membership.md) §4; the four extractions' `4 ·
  2^-160` (three openings and the index) the limit; the states `g(6g + 2)/2^320`, the frame's `h40` collision
  `g²/2^320`); completeness 159.0. Zero knowledge: 156.2 bits, `2^-123.2` a proof over its `2^33` calls (`zkBound =
  28/2^128 + (Q + 2^35)/2^166 + (Q + 2^90)²/2^397`: the honest proof's own degenerate challenges, level-0 fold
  coordinates in `K` and `s` near `sNear` charged once each; `α ∈ alphaBad` and `t = 1` charged on every call in the
  first step, `2^-168` a call of the bound's `2^-166`, and once in the last), for uniform coins. ML-DSA-87: 157.31 bits
  (`Plain.Model.ksBound`: membership v5g's terms at `2^23` rows, `2^-163.19` a call, the four extractions' `4 · 2^-160`
  the limit). The recursion, at 8 and 128 signatures: π2 157.11 bits in both folds (`pi2Bound`: its rounds summed,
  `(2^29 + 2^15)/2^192` a call, two words a commitment as membership's; `3 · 2^-160` for its openings' and the setups'
  extraction; and the collisions `(Q + 2^42)²/2^315`); π1-rec4 155.99 bits (`ksBound`: its rounds summed, `2^-163` a
  call, `2^-157` for its openings' extraction, and `(Q + 2^41)²/2^313`), 155.64 by its recorded graph (`+ hazardBound`);
  the recursion only as a reduction, at most about 155.4 bits plus π1's Fiat–Shamir at Keccak-f[1600] and `h40`
  collisions there, which no theorem bounds; 400 signatures outside it. The quadratic terms (the collisions of the
  transcripts' 40-byte chain states, of leanPCS's digests, of the frame's `h40`) cost about one bit: π1-rec4 156.98 →
  155.99 bits, π2 158.36 → 157.11, membership 157.98 → 157.32, ML-DSA-87's v5p 157.96 → 157.31 (the linear terms alone,
  then all). They are the Lean's charges (`/2^313` for π1, `/2^315` for π2), which reach 1 near `2^157` calls, not a
  320-bit birthday bound. The statement: `h40` (SHAKE256-320) collisions, `T²/2^320`, 160.0 bits; over `π`, membership's
  message binds `(y, root)`, its tree the leaf at a given position, and the leaf and `y` bind `x`, 160.0 bits each
  (`Membership.Tree`: `msgCollision_le`, `treeCollision_le`, `leafCollision_le`, `yCollision_le`, composed in
  `consumer_binds`; not part of `EipFormal.theorems_hold`; at the fixed Keccak-f[1600], SHAKE256's collision resistance,
  which no theorem bounds). The rounds alone (`params/`, openings at `2^-160` a query, each commitment one table), not a
  security level: π1-rec4 159.98 bits at 128 signatures, 160.00 at 8, 159.95 at 400; π2 159.98 in D8t, 159.99 in S32;
  the recursion 158.98 and 158.99 at 128 signatures ([`docs/recursion.md`](docs/recursion.md)).

## What is tested

The deployed code rests on these tests (and on the Lean, "Status"):

- **The contracts = the Rust verifiers**: each contract on every input byte flipped, the frame's attacks (statement
  bytes, lengths, key, cuts, claims swapped or changed) rejected, the honest frame accepted with exactly its
  `limits.execution` and its statement proven by the real openings (`membership/evm/src/v5z_tests.rs`,
  `src/adversarial.rs`; `leanvm/rec/tests/pi2_real.rs`, `pi2.rs`, `d8t_attacks.rs`); the contracts' statement = the
  Rust `pcs_statement` (`pcs_claim/tests/evm_statement.rs`); every EIP draft test vector
  (`pcs_claim/tests/eip_vectors.rs`).
- **Pins**: `pi2_real.rs` pins π2's proofs and gas in D8t and S32 at 8 and 128 signatures; the membership tests pin
  its proof and openings (`quotient`'s `v5z::tests::proofs_are_pinned`); `pipeline.rs` pins the four proof prints at
  the reference trace.
- **leanPCS**: every opening byte-equal to `lean_pcs_prover`'s dense one and accepted by `lean_pcs_verifier`
  (`pcs_claim/tests/lean_pcs_reference.rs`; the deployed layouts' paths, `review_deployed_layouts.rs`).
- **Membership**: the statement's bytes against Python's `hashlib` (`statement_known_answer`) and the circuit's `h40`
  (`h40_matches`); a consumer in the test EVM rebuilding the real frame's claim from its stored root and its `y`
  (`a_consumer_recomputes_the_message`); the conic's binding, the pole condition (P5z) asserted by `Index::new`, the
  revealed values' rank at full size (`quotient/tests/v5z_hiding.rs`); the masked and pruned layouts cancel the view
  at full size and at leanPCS's query counts (`pcs_claim::mask`'s tests).
- **The recursion**: π1's recorded graph = π1's Rust verifier on the real proofs and on streams that are no proof
  (`leanvm/rec/tests/graph.rs`, `review_recursion.rs`); π2's circuit audited from its description alone, D8t and S32,
  with targeted cheats (`circuit_audit.rs`, ignored), the compiler's rejections (`compile_rejects.rs`), the witness plan
  = the compiler (`witness_plan.rs`); false statements end to end (`review_recursion.rs`); the block fold (`pi2.rs`; on
  the real circuit, `pi2_real.rs`'s `real_block_fold`); the committed real π1 proofs replayed against the Rust verifier
  (`leanvm/univariate/tests/evm_vectors.rs`), each written by `prove_real.rs` with its openings verified.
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
  Keccak-256 KDF's key. The deployed setup constants at 128 signatures being the honest commitments of their words
  (π1's at both shapes), and π1's deployed program not ending in a `JUMP`, are evaluated hypotheses of the Lean's
  theorem; π2's 8-signature setups are evaluated by `pi2-setup-check` but in no theorem.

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
  rows ([`docs/membership.md`](docs/membership.md): Theorems 1 and 5, the pruned layouts' Lemmas 3' and 6', the
  Merkle hybrid), proved in the Lean for uniform coins given `wiringCheck` (one proof, a proof after calls;
  "Numbers"). The Merkle hybrid has two forms. The document's (§6.5), argued and tested (`pcs_claim::mask`), follows
  the sponge: a leaf's first block, lanes 0..16, holds 14 masked lanes in `W` and in `T`, uniform given the view. The
  Lean's is another: after SHAKE256-320's transfer to a random oracle a leaf's digest is the oracle at its whole row,
  and 17 words of an unopened row are uniform given the view wherever they are in the leaf (`W`'s data lanes
  30, 32, …, 62, `T`'s lanes 0, 2, …, 32; [`formal/README.md`](formal/README.md), "The Merkle hybrid").
  `layout::MASK_EMPTY_GROUPS` restores the masks of `T`'s empty groups, which no argument needs. Masks and padding come
  from ChaCha12 keyed by a Keccak-256 KDF of an OS seed, the label and the cells' digest
  (`prover::Randomness::derive`): zero knowledge is computational.
- **π2's IV binds at `2^128`**: it binds π2's width, layout and program through the circuit's Keccak-256 digest
  (`Circuit::digest`) and leanVM's 32-byte program IV, so at `2^128` collision resistance, not `2^160`
  ([`docs/recursion.md`](docs/recursion.md) §6); harmless for a fixed deployment, whose IV is a constant of its code.
- **Using a proof frame**: a consumer tests `HASCLAIM(LEANPCS_VERIFIER, …)`, never the PIOP contract's own claim. The
  frame binds no transaction: membership's `msg` is only `h40("membership-msg", y ‖ root)`, π2's π1's public input and
  ML-DSA-87's `h40("mldsa87-msg", μ)`, so what a consumer authorizes must be in them ([`docs/frame.md`](docs/frame.md);
  the EIP draft's Security Considerations). A membership consumer stores and compares the 40-byte root whole (a
  `bytes32` key of it brings the tree back to `2^128`).

## Remaining

- **The Lean** ([`formal/README.md`](formal/README.md), "What is proved"), each with what would close it:
  - `WitnessUniform` is assumed (evaluated at the deployed commitments and at six others each, degenerate and
    pseudo-random): prove the check invariant under the commitment's constant bits, or charge the commitments where it
    fails in the bound (both reach into π2's compiler and soundness proof).
  - The recursion's π1 and `h40` terms at Keccak-f[1600] are unbounded (the Fiat–Shamir heuristic and SHAKE256-320's
    collision resistance, inherent to a circuit computing the real Keccak-f), and its completeness leaves π1's honest
    run there free. π1's random-permutation bound holds for programs in scope (the deployed one is, by `pi1Setups`)
    while the reduction holds for every program; using it also needs π1's adversary to recompute π2's setup.
  - The 8-signature contracts and π2's 8-signature setups are outside the theorem (evaluated by the runners).
  - Membership's relation evaluates `h40` at the fixed Keccak-f[1600]: from a witness of `msg` to a consumer's
    `(y, root)` is SHAKE256-320's collision resistance there, unbounded (inherent to a circuit computing the real
    Keccak-f); `Membership.Tree` proves its analogue over `π`, outside `EipFormal.theorems_hold`.
  - Simulation-extractability's exclusion is the simulator's own predicate: fix it in `Security`, or ask freshness of
    the statement and proof instead.
  - The evaluated checks run as compiled code, not in the kernel.
  - ML-DSA-87 (the README's "ML-DSA-87 and v5p"): its contract is tested, not proved, to be its verifier (record v5p's
    graph, as membership's: about 1,500 lines of Lean, membership's being written for its own graph and size); keys
    other than OpenSSL's (the builder's assertions are evaluated at one key); its `μ`, as membership's `msg`, at
    SHAKE256-320's collision resistance.
- Membership: the prover's memory toward 2 GiB (the index and the working buffer at `T`'s commitment).
- leanVM: capacity past 400 signatures (π2's circuit at 94.1% of `2^24` there).
- π1: its stacks' blocks placed from the top (a block of `2^k` words at `2^vars − offset − 2^k`: the selectors'
  complements, the same claims' points), so that the unused lanes head a leaf and their whole SHAKE256 blocks are
  hashed once (`Options::first_lane`, as π2's `Q`): 0.9% of the recursion's prover at 128 signatures. It changes π1's
  transcript, π2's circuits and the Lean's π1.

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
  (`formal/Spec/{Field,Keccak,LeanIsa}.lean`, `formal/Spec/{Verifier,Prover,LeanPcs}`,
  `formal/Security/{Rpm,LeanPcs}.lean`, `formal/Proofs/{leanpcs,fast}`; [`formal/README.md`](formal/README.md),
  "Layout"), and `docs/leanpcs/zk_for_free.tex`, which explains the construction (adapted here to a commitment without
  an out-of-domain answer).
- **From leanVM `42422001`**: `crates/leanvm/flock` (its Flock prover, the last leanVM commit that has one, without
  the BLAKE2s block; new here: the Keccak-f block and the univariate-skip zerocheck; what it uses of `42422001`'s
  `primitives` and `pcs` that `10a632c8`'s lack is copied in: `field`, `lagrange`, `ntt`, `pack`), and
  `crates/leanvm/statement` (from its `crates/verifier`; new here: the transcript chain, the tower-order ring map, the
  Keccak-f terminal, the workloads, the EVM recorder). The `SHA3` table and the workloads follow leanVM `9d50c92a3`,
  which `prover/dump_keccak/` patches to write its traces.
- **From leanVM `651453c6`** (branch `PCS-openings-aggregation`): `crates/membership/quotient` (the protocol of
  `flock::quotient`, its Cantor-basis domain, wiring, transcript; new here: the χ gate, the SHAKE256-320 statement, the
  claims and zero knowledge), `crates/membership/evm` (bytecode generator, recording scalar), and leanVM's Lean
  `formal/quotient`, as `formal/Proofs/base`'s `Base.QuotientSecurity.*`.
- **New here**: `crates/leanvm/{univariate,rec,gf2_linear}`, `crates/mldsa/circuit`, `crates/evm_link`,
  `crates/pcs_claim`, `crates/prover_alloc`, `params/`, and every other file of `formal/`. The workspace `Cargo.toml`
  and `rustfmt.toml` follow leanVM's.
- **Lean**: every git dependency is pinned at leanVM `3f48028f`'s revisions (Lean and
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
  `crates/leanvm/*` (`leanvm_*`; `statement` is `leanvm_statement`; `flock`), `crates/mldsa/*` (`mldsa_*`). What leanVM
  has is vendored at one revision in `crates/upstream`, in leanVM's layout, so that it can be changed here. Design
  documents live in `docs/`, one a line of work, current only (git keeps the history); each crate's README says what it
  is, how to test it, and where its design is.
- **Figures.** Current figures live in "Numbers" above; design documents give the figures their design explains.
- **Names.** A transcript's or IV's tag (`membership-v5g`, `leanvm-rec-pi2v13`, …) names its PIOP's version, not
  leanPCS's: while nothing is deployed, a change of the claim's bytes keeps the tags and the claim's version 1 (a proof
  for other claim bytes fails on its lengths).
- **Committed vectors** (`crates/leanvm/univariate/tests/vectors/*_rec4.txt`) are real proofs: never edit them by
  hand. `tests/evm_vectors.rs` replays them; `tests/prove_real.rs` writes them (`WRITE_VECTORS=<dir>`,
  `VECTOR_FILE`).
- **Lean-facing outputs.** These tests and examples write the inputs of `formal/`'s differential runners, or check
  the files there they generated (`*_lean_is_current`; `LEAN_WRITE=1` or the `write_*` tests rewrite them); a change of
  their output goes with the Lean side ([`formal/README.md`](formal/README.md), "Differential runners"):
  - membership: `crates/membership/quotient/tests/{lean_data,lean_chacha_vectors}.rs`,
    `crates/membership/quotient/examples/v5z_statement_vectors.rs`, `crates/membership/evm/src/{lean5,lean_evm}.rs`;
  - the frame: `crates/pcs_claim/tests/lean_eip_vectors.rs`;
  - π1: `crates/leanvm/univariate/tests/{lean_keccak_vectors,lean_pi1_prover}.rs`,
    `crates/leanvm/statement/tests/{lean_keccak_block,lean_keccak_tables}.rs`;
  - π2: `crates/leanvm/rec/tests/{lean_graph_keccak,lean_statement_keccak,lean_evm_graph,lean_circuit_keccak,
    lean_d8_circuit,lean_pad_counts,lean_pi2_prover}.rs`;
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

# the leanVM line
cargo test --release -p leanvm_univariate -p leanvm_rec
cargo test --release -p leanvm_univariate --test evm_vectors              # the committed real proofs replayed
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_gas                 # π2's circuit, gas
PI2_VECTOR=keccak8_rec4 cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_end_to_end
#   (PI2_VECTOR: keccak8_rec4, keccak128_rec4 by default, keccak_rec4 at 400; PI2_ROWS=32 for S32, here and in pipeline)
cargo test --release -p leanvm_rec --test circuit_audit -- --ignored --nocapture        # the circuit audited
LEANVM_TRACE=<trace> cargo test --release -p leanvm_univariate --test prove_real -- --ignored \
  --nocapture --test-threads 1                                           # π1's prover on a real trace
LEANVM_TRACE=<trace> cargo test --release -p leanvm_rec --test pipeline -- --ignored \
  --nocapture                                                            # trace → π1 → π2, timed

# ML-DSA-87
cargo test --release -p mldsa_circuit                                    # circuit, plain proof, OpenSSL, Lean data
cargo bench -p mldsa_circuit --bench mldsa                               # the prover
cargo test --release -p mldsa_circuit --test gas -- --ignored --nocapture        # the contract's gas (v5p)

# the benchmarks: membership; recursion Slow-Prover/Low-Gas and Fast-Prover/High-Gas, leanVM at XMSS=8 signatures in
# D8t and S32 (the EIP draft's); ML-DSA-87; each proof, then its openings aggregated by mobile/aggregate (writes the
# trace once, ends with the table, prover = proof + aggregation; docs/prover.md)
LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0-7" REPEAT=3 sh bench.sh

# the soundness models
python3 -I params/leanvm_univariate_params.py
python3 -I params/leanvm_rec_params.py
```

A trace is written by leanVM `9d50c92a3` itself, patched by `crates/leanvm/univariate/src/prover/dump_keccak/apply.sh`
([`docs/pi1.md`](docs/pi1.md)). The Lean builds (a Linux machine with 64 GB of RAM for 32 threads, about 3 min, Lean
and Mathlib `v4.36.0`; leave out `.lake` and `.packages` when copying the repository):
[`formal/README.md`](formal/README.md).
