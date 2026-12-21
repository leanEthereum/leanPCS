# AGENTS.md

Notes for contributors (people and agents): what the implementation adds to the design note in
[`README.md`](README.md), where things are, what is proved, tested and measured, what remains, provenance and
licensing, and the conventions. The build and test commands are below ("Build and test"); the design documents,
in [`docs/README.md`](docs/README.md); superseded protocols and figures, in [`docs/HISTORY.md`](docs/HISTORY.md).

## Status (2026-12-19)

- **The Rust** is the deployed system, both lines on **leanPCS** since 2026-12-18: leanVM's 160-bit plain PCS
  (leanVM `10a632c8`, branch `lean-pcs-zk-for-free`, vendored in `crates/upstream` since 2026-12-20; `lean_pcs_verifier` the reference verifier,
  `lean_pcs_prover` every commitment and opening since 2026-12-19, our own WHIR prover `crates/whir` removed): SHAKE256-320 trees, 40-byte roots, one out-of-domain answer a commitment, 40-byte `K320`
  frame payloads. The previous PCS (PCS claim version 1: leanVM `c445e3d5`'s WHIR at 128 bits, Keccak-256 trees,
  32-byte roots and payloads) is removed from the Rust. The night of 2026-12-19 (branch `night-opt`, design notes in
  [`docs/night/`](docs/night/)) changed both protocols and both provers:
  - **Membership**: the protocol **v5c** ([`docs/membership/V5Z.md`](docs/membership/V5Z.md) §0,
    [`docs/night/mgas.md`](docs/night/mgas.md)): v5z (the half domain, three claims on two commitments and the
    circuit's, **zero knowledge over plain WHIR** by masked layouts of `W` and `T` and random padding rows) with the
    copy argument's slot shifted so that three row values are revealed (`X, C, V + Y`, bound by one claim on a conic)
    instead of four; since 2026-12-19 **v5d**, v5c as the PIOP contract of a leanPCS proof frame (the EIP draft's
    model, [`docs/night/eipfaithful.md`](docs/night/eipfaithful.md)): transcript `membership-v5d`, a frame of 386 B
    (claim 98, statement 40, transcript 248), **29,704 gas** (v5c in a frame of claims: 313 B of calldata, 27,656 gas;
    35,776 before the list hash).
    Its masked layouts are **pruned**
    ([`docs/night/mmask.md`](docs/night/mmask.md): `W` 42 lanes of 64 nonzero, `T` 35; the proof format unchanged).
    On leanPCS as [`docs/membership/V5Z160.md`](docs/membership/V5Z160.md) has it. Its statement (the Merkle tree)
    and its own transcript stay Keccak-256, 128-bit. v5z (337 B, 37,312 gas) is history.
  - **leanVM by recursion**: π2 over π1-rec4 ([`docs/leanvm/rec/SPEC-REC.md`](docs/leanvm/rec/SPEC-REC.md); π1's
    three claims hashed into their `K320` payloads in π2's circuit; π1 unchanged), **π2v8**
    ([`docs/leanvm/rec/PI2.md`](docs/leanvm/rec/PI2.md), "π2v8"): the linear copy argument with virtual pushes (LC-VP,
    [`docs/night/rlcvp.md`](docs/night/rlcvp.md): one claim on `Q`, no `P`, `q_P`, `β`), a constant-free circuit and a
    setup committing `σ` alone ([`docs/night/rgas2.md`](docs/night/rgas2.md)), Keccak-f in rows of 8 (**D8t**,
    [`docs/night/rd8t.md`](docs/night/rd8t.md): eight fold values at `t` instead of sixteen), and since the list hash
    **π2v9** (π1's three claims hashed in π2's circuit as one list, two frames: below; 377 B of calldata, 34,376 gas),
    and since the proof-frame model **π2v10** ([`docs/night/eipfaithful.md`](docs/night/eipfaithful.md) §7): π2's
    contract is the PIOP of a leanPCS proof frame, its input the resolved claim (`32 ‖ 32 ‖ piop ‖ bytes(12) ‖
    π1's public input`) and the transcript (π1's three claim hashes `h40("leanPCS-claim", c)`, computed in π2's circuit, then
    π2v9's stream), returning `pcs_statement` of the six claims; transcript `leanvm-rec-pi2v10`, IV tag
    `leanvm-rec-iv-v4`; one proof frame of 570 B, **41,480 gas** (π2v8: 50,552). π2v5 (D16v, 593 B, 67,936 gas) is
    history.
  - **A frame of PCS claims declares a list** (2026-12-19, [`docs/night/listhash.md`](docs/night/listhash.md); the EIP
    draft not yet updated): one 40-byte payload a frame, `K320(claim_1 ‖ … ‖ claim_k)` of the claims' encodings
    concatenated, the frame exactly `1 + 40` bytes; the PCS gas a flat 5,000 a transaction with claims (no 1,000 a
    claim). Membership: one frame, its three claims' list. The recursion: two frames, `i` (π1's three claims' list,
    hashed in π2's circuit, which the contract reads into the seed) and `i + 1` (π2's three, hashed by the contract).
  - **Both contracts** end their calldata with the index of the (first) frame of PCS claims (one transaction may carry
    several proofs, each naming its own frames) and check each frame's exact length, `1 + 40`
    ([`docs/night/fscan.md`](docs/night/fscan.md): the night's frame scan, which dropped the index byte, was reverted).
  - **The provers** (the same proofs byte for byte): the global allocator `crates/prover_alloc` (jemalloc and a
    first-fit arena for the big buffers), the recursion's low-memory mode (the default) and AVX2 + GFNI kernels; since
    2026-12-19 every commitment and opening by leanVM's `lean_pcs_prover` (night `nowhir`,
    [`docs/MINIMAL.md`](docs/MINIMAL.md) §0) ([`docs/night/mprov.md`](docs/night/mprov.md), [`mmem2.md`](docs/night/mmem2.md),
    [`mtsplit.md`](docs/night/mtsplit.md) §4, [`rprov.md`](docs/night/rprov.md), [`rtime.md`](docs/night/rtime.md),
    [`rmem2.md`](docs/night/rmem2.md)): figures in "Numbers".
  - **The security split**, as decided: what is enshrined in Ethereum (leanPCS, the frame's payload) is at 160
    bits; the applications on top (the contracts' PIOPs and transcripts) stay at 128 bits for now.
  - Reviews: each change was reviewed adversarially (soundness, zero knowledge, the contract against the verifier, the
    prover's unsafe code and determinism) before it was merged: v5z as a whole on the previous PCS (2026-12-18), the
    leanPCS switch (both lines, 2026-12-18), and each of the night's protocol changes (v5c, the pruned masks, D8t,
    π2v7, π2v8, the frame scan, whose review found the one-proof-a-transaction regression and the unchecked frame
    length that led to its revert). The provers' speedups ([`docs/PERF_PROVER.md`](docs/PERF_PROVER.md), the night's
    notes) change no proof. The membership protocol before v5z ([`docs/membership/PROTOCOL.md`](docs/membership/PROTOCOL.md),
    transcript `pcs-quotient-kc3`: zero knowledge only over a zero-knowledge PCS) is superseded, its Rust removed
    ([`docs/HISTORY.md`](docs/HISTORY.md)).
- **Lean, v5c (2026-12-19, branch of the night run)**: `formal/` was ported in place from v5z to membership **v5c**
  (docs/night/mgas.md) on the previous PCS, full v5z masks (the pruned masks of docs/night/mmask.md are NOT in the
  Lean: its Theorems 1', 5' and the second-block Merkle hybrid are not proved): the conic witness claim
  (`Kc5.wRead_conic`, `card_conic_le`), the shifted copy slot and pole condition (`Kc5Deployed.p5z_deployed` with
  v5c's owners), knowledge soundness (`V5z.End.ksBound_le`), completeness (2^-143, `Completeness5`'s third challenge
  charged on the oracle log; honest input cells defined as a patch of today's cells), the one-stage reveal
  (`Zk5Reveal.revealedUniform5`, Bad bound |K|^17), `ZK5End`, `Evm5` (frame-index byte kept). Build gate:
  `sh formal/v5z-build.sh` on a build host.
- **The Lean** (`formal/`) **describes both lines on the previous PCS**, not the deployed code: v5z on PCS claim
  version 1 (knowledge soundness with no hypothesis, the contract = the verifier, completeness and zero knowledge over
  plain WHIR under one evaluated hypothesis, `WiringCheck5`; simulation-extractability with the challenge proof
  verified without the simulator's programmed edges, no hypothesis, `formal/SE5`; `formal/V5z` gathers the end
  theorems, `V5z.End.*`) and the recursion as it was on version 1 (π2v4 over π1-rec4: 32-byte roots, Keccak-256
  payloads, four-limb ports). Everything builds, `Evm5` and `V5z` included (2026-12-18, h3, every axiom check): `Evm5`'s
  `Graph.lean` is the previous PCS's contract's, and the Rust test comparing it with the deployed contract's graph
  (`graph5_lean_is_current`) runs again since 2026-12-19: `Evm5`'s `Graph.lean` is v5c's deployed contract's graph with its claims read in the previous PCS's form (`lean5.rs`, `previous_pcs`); the recursion's (`keccak_graph_lean_is_current`) stays ignored. The night added, on
  the previous PCS's model, membership v5c end to end (with v5z's masks, not the deployed pruned ones), D8t's gadget
  and sponge, and π2v8's PIOP and end theorem at rows of 8, conditional on facts about the compiled circuit ("What is
  proved"). **The deployed code rests on tests**: v5c on
  leanPCS (313 B) and π2v8 (D8t, LC-VP, constant-free, `K320`, 40-byte roots) have no end-to-end Lean theorem, and no
  Lean-to-Rust check covers them; the differential runners cannot read leanPCS's openings; WhirBridge's version-1
  vectors are frozen (their Rust writers are removed). The superseded membership protocol's proofs stay in `formal/`
  and build. What the port leaves: [`docs/LEAN_PORT.md`](docs/LEAN_PORT.md).

## What the implementation adds to the design note

- **The out-of-domain answer binds a root to one table**, as the EIP draft has it ([`docs/PCS_CLAIM.md`](docs/PCS_CLAIM.md)).
  WHIR takes no out-of-domain sample at its first commitment, so a root alone binds only to a list of tables. The
  commitment's answer `ood = f(z)`, `z` derived from the root by Keccak-256, singles one out except with probability
  `Q · C(L, 2) · n / 2^192`: with leanPCS's sharp Johnson lists (171 / 86 / 58 at `n = 24 / 26 / 28`), `≤ 2^-173.6` a
  root tried (`≤ 2^-169.0` with leanerVM's coarser `listHi`, 825 / 414 / 277). `formal/WhirBridge` proves it for version 1 (`WhirBridge.Pcs.ood_binding_rom`: leanerVM's certified
  lists, at least 156 bits as `Q/ε`). So claims on one commitment are opened, aggregated and proven separately, one
  opening a claim.
- **The opening's Fiat–Shamir seed** is the claim alone: leanPCS's transcript starts from `SHAKE256-320(PCS_claim)`
  (`lean_pcs_verifier::claim_seed`). Version 1's form (the IV `keccak256(PCS_claim)`, a zero public digest, the root as
  the proof's first two scalars) is the one `formal/WhirBridge` proves sound (`WhirBridge.Pcs.pcs_sound`); its Rust is
  removed.
- **The Fiat–Shamir states need not be in the header**, given the two points above.
- **The forward-compatibility upgrade by one Schwartz–Zippel point** needs the new commitment to bind one table: the
  out-of-domain answer gives it.
- **Zero knowledge over plain WHIR, no zero-knowledge PCS** (the EIP assumes ZK-WHIR; the membership proof does not
  need it, and does not use leanPCS's own zero-knowledge layout). The openings are leanPCS's as is (Merkle roots,
  opened leaves in the clear); what is committed hides
  the witness ([`docs/ZK_PLAIN_WHIR.md`](docs/ZK_PLAIN_WHIR.md), [`docs/membership/V5Z.md`](docs/membership/V5Z.md)
  §4): `W` in the `h, a` masked layout (`2^26` words, Theorem 1), `T` in the kernel layout with partner lanes (`2^28`,
  Theorem 5), both **pruned** to the lanes the constructions use (`W` 42 of 64, `T` 35: ten partner groups, short
  runs; [`docs/night/mmask.md`](docs/night/mmask.md), Lemmas 3' and 6' by triangular separation), and 315,689 random
  padding rows that make v5c's revealed `X, C, V + Y` uniform, in one stage
  ([`docs/membership/V5Z_HIDING.md`](docs/membership/V5Z_HIDING.md) §0). The price against the superseded protocol: one
  more revealed element (+1,536 gas; v5z had two) and `W` at `2^26` instead of `2^24`. Each masked commitment is
  opened once (Security notes).
- **The frame's exact length is checked** (`evm_link::pcs_frame_check`: `FRAMEPARAM(frame, 0x04) = 1 + 40`, one
  payload a frame since the list hash). `FRAMEDATALOAD` pads with zeros, so without it a frame cut inside its payload,
  or with trailing bytes, would pass when the missing bytes are zero ([`docs/night/fscan.md`](docs/night/fscan.md)); the EIP draft
  allows no trailing data.

## Where things are (`crates/`)

Both lines' PIOPs use Keccak-256 Fiat–Shamir (the openings, leanPCS's transcript), and both contracts check that their transaction declares their claims, as the
EIP draft has it (as changed 2026-12-19, [`docs/night/listhash.md`](docs/night/listhash.md)): the list of its claims
as the one payload, `K320` of their encodings concatenated, of a frame of PCS claims (an EIP-8288 dependency
verification frame of scheme `PCS_SCHEME`), which the contract reads with EIP-8141's `FRAMEPARAM` and `FRAMEDATALOAD`,
the frame's index being the last byte of calldata. Every commitment and opening is a PCS claim (`crates/pcs_claim`: a root and an
out-of-domain answer, one point per claim, one opening per claim), **leanPCS**'s in both lines (`pcs_claim::lean_pcs`,
40-byte roots, a frame's payload `K320` of its list of claims, `evm_link::declared_lean_claims`). PCS claim version 1 (32-byte roots, payload
`keccak256(claim)`) is removed (2026-12-18).

**Zero-knowledge Merkle membership** (depth 32, Keccak-256), the protocol **v5c** (in the module `v5z`, v5z's code
with v5c's placement), reduced to three PCS claims by seven field elements, as in leanVM's `flock::quotient` but on a circuit of one χ gate on bits (3,878,615 of 2^22 rows,
the public values packed into eight pinned `K`-words), relabelled on the half domain; zero knowledge with plain WHIR
openings by what is committed; design: [`docs/membership/V5Z.md`](docs/membership/V5Z.md) (§0 v5c, the rest v5z's,
which v5c changes only where §0 says). It is the one membership
prover: the earlier protocol ([`docs/membership/PROTOCOL.md`](docs/membership/PROTOCOL.md)) has no Rust left.

- `crates/membership/quotient`: the circuit (`circuit::membership`), and v5c (`v5z`, transcript `membership-v5d`, its
  label the proof frame's resolved claim, `Statement::resolved_claim`): its
  circuit on the half domain (`half::cell_at`: v5c's placement), index, layouts (pruned masks, `pcs_claim::mask`),
  prover and Rust verifier (`v5z::verifier::reduce`); openings (`opening`): two commitments with out-of-domain answers
  (the witness `W` in its masked layout; the quotient table `T` in its kernel layout) and three one-point claims. Shared: `domain`, `ntt` (the prover's transforms: AVX-512, AVX2 or NEON lanes), `half`, `poly`
  (the prover's novel-basis kernels), `scalar` (the verifier's scalar and channel), `transcript`, `statement`. The
  `v5z::index::Index` keeps what every proof reads (σ on the quotient's coset; the `b` correction is made on `q`'s
  values, [`docs/night/mtsplit.md`](docs/night/mtsplit.md) §4).
- `crates/membership/evm`: the verifier as the PIOP contract of a leanPCS proof frame (the EIP draft's model,
  [`docs/night/eipfaithful.md`](docs/night/eipfaithful.md)), run on revm with `FIELD_MUL` (10 gas) through the mock
  `LEANPCS_VERIFIER` (`evm_link::machine::Chain::leanpcs_verifier`: EIP-8141's pure context, exact gas). ABI in
  `v5z.rs`: the frame's `data` is `20 ‖ 64 ‖ piop ‖ y ‖ root ‖ statement (40) ‖ transcript (248)`; the contract's input
  is the claim then the transcript (334 B); its label absorbs the whole claim; it returns `pcs_statement` of the three
  claims (`W`'s, the index's, `T`'s), which the verifier compares with the frame's statement and the block proves. The
  circuit's commitment is a constant of its code (no storage, no owner, no `setIndexCommitment`: one contract a
  circuit). Input of another length, value, claim lengths other than `20, 64` and degenerate proofs revert.

**leanVM proofs on the EVM, by recursion**: a leaf aggregate of leanXMSS signatures by leanVM's Keccak VM (commit
`9d50c92a3`: leanVM `42422001` with a `SHA3` table, one Keccak-f step a row). Its commitments, openings and claims
are **leanPCS**'s (`pcs_claim::lean_pcs`: 40-byte roots, `K320` frame payloads; its PIOPs and transcripts stay at
128 bits): [`docs/leanvm/rec/LEANPCS.md`](docs/leanvm/rec/LEANPCS.md).

- `crates/leanvm/univariate` (π1): a univariate PIOP for the Keccak VM's statement (two proof commitments and one setup
  commitment, the bus as a grand product in a committed heap, every identity checked at one point, Flock on the
  Keccak-f block, one point claim per commitment), its verifier (`verifier::reduce`, generic over the scalar: on `E` the
  Rust verifier, on the recorder's symbol the graph `contract` compiles), its contract and its prover (`prover/`).
  Variants: `KECCAK_MAIN`; `KECCAK_REC3` (π1-rec3, the inner proof the Lean states); `KECCAK_REC4` (π1-rec4, the
  deployed inner proof: the challenges no message separates drawn from one Keccak-f, 107 Keccak-f in its transcript on leanPCS, 106 on version 1;
  no contract of its own). Design: [`docs/leanvm/univariate/`](docs/leanvm/univariate/) (`SPEC.md`, `FLOCK.md`,
  `KECCAK.md`, `PROVER.md`).
- `crates/leanvm/rec` (π2): a univariate SNARK of π1-rec4's verifier (`leanvm_rec::PI1`) minus its openings: the
  recorded verifier compiled into π2's circuit (`circuit`, D8t: rows of 8, Keccak-f in `keccak8`, `2^24` positions,
  95.5% used at 128 signatures; no constant column, the ones a region's constant formula; π1's three claims hashed in
  it, each `h40("leanPCS-claim", c)` into its own port; the witness replayed per proof from a plan made once per
  circuit, `circuit::plan`; D16v's `keccak16` removed), π2's PIOP (π2v10, transcript `leanvm-rec-pi2v10`: π2v8's, the
  linear copy argument with virtual pushes, one claim on `Q`, the setup `σ` alone, seeded by the proof frame's
  resolved claim, the claim hashes the stream's first reads; the Lean states π2v4 on version 1 with
  `leanvm-rec-pi2v4`, and π2v7's PIOP) and its contract (`pi2`), the PIOP contract of a leanPCS proof frame: it runs
  π2's verifier on `resolved claim ‖ transcript` in the pure context and returns `pcs_statement` of π1's three claims
  (their hashes from the transcript) and π2's three (packed and hashed), which `LEANPCS_VERIFIER` compares with the
  frame's statement (`docs/night/eipfaithful.md` §7).
  The pipeline (`tests/pipeline.rs`) runs in a low-memory mode by default (`Memory::Low`: `Q` committed in parts, its
  codeword not kept, the big-buffer arena). Design: [`SPEC-REC.md`](docs/leanvm/rec/SPEC-REC.md),
  [`PI2.md`](docs/leanvm/rec/PI2.md).
- `crates/leanvm/statement` (`leanvm_statement`): the VM's tables, flushes and constraints, Flock's verifier and the
  Keccak-f block's structured terminal, the Keccak-256 chain, the EVM recorder, code and machine, the workloads.
- `crates/leanvm/gf2_linear`: the prover's GF(2)-linear maps.
- `crates/leanvm/flock` (`flock`): π1's Flock prover, from leanVM `42422001`'s, on leanVM's `primitives` and `parallel`
  (its bit packing's constants in `src/pack.rs`), with the Keccak-f block (`src/keccak.rs`) and the univariate-skip zerocheck
  (`src/zerocheck/skip.rs`).
- **The reference workload is 128 signatures**: `leanvm_rec::REFERENCE` = `leanvm_statement::shapes::reference()`
  (memory `2^20`, bytecode `2^18`), `contract::SetupRoots::REFERENCE`, and the real π1-rec4 proof
  `crates/leanvm/univariate/tests/vectors/keccak128_rec4.txt` (π1-rec3's: `keccak128_rec3.txt`).

**Shared.** `crates/pcs_claim` (the PCS claims, their commitments and openings: `lean_pcs`, leanPCS by `lean_pcs_prover`
(`lean_pcs::Options`: the lanes' shapes, the codeword kept or not, a commitment in parts), checked by `lean_pcs_verifier`; the commitments' machinery at the root); `crates/evm_link` (the compilation and assembly into one
contract, the claims' wire formats and checks, and with the feature `machine` the EVM the contracts run on in tests:
the membership contract, 4,912 B, and π2's, 9,936 B at 128 signatures (10,250 B at 400), fit EIP-170; π1's own, about 86 KB,
does not and is built only to test it against its Rust verifier); `crates/prover_alloc` (the provers' global allocator:
leanVM's jemalloc, and on Linux the allocations of at least 2 MiB (`prover_alloc::set_arena`) from one first-fit arena;
`prover_alloc::release()`; the recursion pipeline's and the membership bench's, the latter with the arena off;
[`docs/night/mmem2.md`](docs/night/mmem2.md)); no WHIR prover of its own (`crates/whir`, from leanVM
`c445e3d5`'s `pcs`, removed on 2026-12-19: [`docs/MINIMAL.md`](docs/MINIMAL.md) §0); leanVM `10a632c8`'s `primitives` and `parallel` (its one prover
tree's, `crates/prover/*`: the provers' fields, kernels and pool), `keccak256`
(through `primitives::hash`), `allocator` (jemalloc), `verifier` (as `leanvm_verifier`), `lean_pcs_prover`, `fiat_shamir_prover`,
`bench_harness` and `pcs` (in `pcs_claim`'s tests), vendored in `crates/upstream` (leanVM's layout and licenses, its README listing the changes); `params/` (WHIR's, π1's and π2's soundness bits);
`formal/` (the Lean 4 proofs, [`formal/README.md`](formal/README.md)).

## Numbers

The single home of the current figures; how they are measured: [`docs/PERF_PROVER.md`](docs/PERF_PROVER.md) and the
night's notes ([`docs/night/`](docs/night/)). Provers: 8 cores, AVX2 first (h2, Intel Core Ultra 7 265, 8 P-cores,
x86-64-v3 + GFNI + 256-bit VPCLMULQDQ), AVX-512 second (8 cores of an AMD EPYC 9355P, `taskset -c 0-7`): medians of 5 runs interleaved with the
night's baseline `4689893f`, `night-opt` `49b857f3`, idle hosts, 2026-12-19
([`docs/night/final-bench.md`](docs/night/final-bench.md)). Gas is transaction gas without the 21,000 base (EIP-7623) and without the frame's
per-frame costs; the PCS gas is a flat 5,000 a transaction with claims, in the floor (since the list hash; the EIP
draft's 5,000 and 1,000 a claim before). The gas figures are measured with the list hash (h6, `gas_report`,
`real_gas`, `real_end_to_end`, 2026-12-19, [`docs/night/listhash.md`](docs/night/listhash.md)); the prover figures
are π2v8's, unchanged by it (h2, interleaved: 3.883 s against 3.889 s). **The prover rows** are measured since
2026-12-19 on the main line with every commitment and opening by `lean_pcs_prover` (night `nowhir`, `crates/whir`
removed; the recursion π2v10): medians of 5 runs interleaved with `7fe83b94` (`crates/whir`'s prover, in
parentheses), same flags, `taskset -c 0-7`, idle hosts under their locks, memory as `/usr/bin/time` max RSS
([`docs/night/nowhir.md`](docs/night/nowhir.md)).

| | ZK Merkle membership (v5c) | leanVM by recursion (128 signatures, π2v9) |
|---|---|---|
| Prover | **2.148 s** on h2, AVX2 (reduction 1.242, openings 0.889; `crates/whir` 2.078; the night's baseline 2.313); 1.085 s on h3, AVX-512 (`crates/whir` 1.073; baseline 1.041); the index's 0.34 s excluded | **3.915 s** on h2, AVX2, low-memory default (π1 1.325, its openings 0.496, π2 1.367, π2's openings 0.724; `crates/whir` 3.888; the night's baseline 4.879); 3.438 s fast (`PIPELINE_FAST=1`; 3.423); h3 AVX-512 2.007 s default, 1.790 s fast (`crates/whir` 2.037, 1.815; baseline 2.289) |
| Prover memory | **2.42 GiB** peak (`crates/whir` 2.39; baseline 4.34) | **3.98 GB** max RSS, low-memory default (`crates/whir` 4.10; baseline 15.8 GB); fast mode 9.8 GB on h2, 10.6 GB on h3 (11.1, 11.5) |
| The EIP's prover column (+ 0.1 s a claim) | 2.4 s (AVX2), 1.4 s (AVX-512) | 4.5 s (AVX2), 2.6 s (AVX-512), π2v10's 6 claims |
| Calldata | **313 B** (2 zero; the last byte the frame's index) | **377 B** (4 zero; two 40-byte roots, eight fold values and `σ(t)`; the last byte the frame's index) |
| Gas without the frame | 16,089 execution (335 `FIELD_MUL`); the PIOP's frame alone 21,073 (its standard binding) | 19,416 execution; the PIOP's frame alone 25,412 (its standard binding; floor 24,128) |
| Claims | 3 | 6 (π1's 3, π2's 3) |
| With the frame and the PCS gas | **27,656** (one frame of 41 B, the three claims' list; 5,000; floor-bound: 64 · (313 + 41) + 5,000; standard 26,729); 35,776 before the list hash | **34,376** (two frames of 41 B: π1's list, π2's; 5,000; floor-bound: 64 · (377 + 82) + 5,000; standard 31,724); 50,552 before the list hash |
| Deployment | 4,812 B of code, 1,138,067 gas | one contract, 8,624 B of code (8,764 B at 400 signatures) |

- **The recursion π2v10, the EIP draft's proof frame** (2026-12-19, [`docs/night/eipfaithful.md`](docs/night/eipfaithful.md)
  §7; the table's recursion calldata and gas rows are π2v9's in the frame-of-claims model): one proof frame of **570 B**
  (claim 66: lengths 2, key 32 (the address, 12 zero bytes), msg π1's public input 32; statement 40; transcript 464:
  π1's three claim hashes 120, π2's stream 344), PIOP execution 21,716 in the pure context (22,384 at 400
  signatures), `limits.execution` 24,316, standard 38,064, floor **41,480** = 64 · 570 + 5,000 (paid; the same at 400); code 9,700 B. π2's circuit fills 95.5%
  of `2^24` at 128 signatures, 97.1% at 400 (each claim hashed on its own, with the tag: 20 Keccak-f, π2v9's list 17).
- **Membership v5d, the EIP draft's proof frame** (2026-12-19, [`docs/night/eipfaithful.md`](docs/night/eipfaithful.md);
  the table's membership calldata and gas rows are v5c's in the frame-of-claims model): one proof frame of **386 B**
  (claim 98: lengths 2, key 32 (the address, 12 zero bytes: `k = 32`), msg `y ‖ root` 64; statement 40; transcript
  248), PIOP execution 12,077 in the pure context (no `SLOAD`: the circuit's commitment in the code), the frame's
  `limits.execution` 14,677 (with `COLD_ACCOUNT_ACCESS`), standard 25,469, floor **29,704** = 64 · 386 + 5,000 (paid);
  no constructor arguments. The prover is unchanged (the label 98 bytes instead of 64).
- **leanPCS's WHIR shape** (2026-12-20, [`crates/upstream/README.md`](crates/upstream/README.md)): after level 0 the
  domain shrinks by 4 bits instead of 3, and later levels fold 5 variables instead of 4 (level 0 unchanged; leanVM's
  own WHIR unchanged). Membership prover on h5, 8 threads (`taskset -c 0-7`), medians of 5 interleaved: 1.068 to
  **0.936 s** (openings 0.437 to 0.304 s, the reduction unchanged), peak memory unchanged; the h2 and h3 rows above
  predate it. Proofs and gas unchanged; the openings grow 11.8%.
- Membership verifier: openings 470.8 / 434.2 / 531.7 KiB (the bench's pinned proof; 421.8 / 386.4 / 476.4 KiB before
  leanPCS's shape of 2026-12-20) (the witness's, the circuit's and `T`'s, leanPCS's bytes;
  the format unchanged by v5c and the pruned masks). The gas:
  `cargo test --release -p evm -- --ignored --nocapture gas_report` ([`V5Z160.md`](docs/membership/V5Z160.md),
  "v5c on leanPCS"); v5z's and the superseded protocols' figures: [`docs/HISTORY.md`](docs/HISTORY.md).
- leanVM at 400 signatures (the real proof, leanPCS): 377 B, 19,712 execution; standard 32,020, floor 34,376: 34,376
  with the frames and the PCS gas (`tests/pi2_real.rs`, `real_gas`, `real_end_to_end`). π2's circuit fills 93.3% of
  `2^24` at 128 signatures (15,652,504 positions, 94 selector pairs, 124 Keccak-f) and 94.9% at 400 (15,916,104), π1's
  three claims hashed into their list's `K320` payload (D8t: 122,880 positions a Keccak-f, 121,344 a digest's; the
  `one` region's 4,096 rows; [`docs/night/rd8t.md`](docs/night/rd8t.md), [`docs/night/rgas2.md`](docs/night/rgas2.md),
  [`docs/night/listhash.md`](docs/night/listhash.md)); a larger shape hashes fewer, the compiler dropping the last
  first while the circuit does not fit, a dropped claim in the second frame's list (tested by bounding the fit: `F`'s
  claim dropped at 128 signatures, 641 B of calldata and 51,272 gas, `dropped_claim_end_to_end`;
  [`SPEC-REC.md`](docs/leanvm/rec/SPEC-REC.md) §2.4.6).
- π1 alone as a contract (the main line, 128 signatures, leanPCS): 8,081 B calldata, 232,243 execution, 3 claims;
  standard 361,179, floor 517,184 (`keccak_gas_report`, measured before the frame's length check, which adds a few
  gas of execution, and before the list hash, which takes 80 B of frame and 3,000 of PCS gas off).
- Capacity: π2's `2^24` positions hold π1-rec4 at 400 signatures with its three claims hashed (94.9%); leanPCS commits
  up to `2^32` words, so π1's `C1` no longer stops at `2^28` (about 470 signatures before,
  [`docs/leanvm/univariate/KECCAK.md`](docs/leanvm/univariate/KECCAK.md)).
- Soundness, as `Q/ε`: membership (v5c) about 126 bits, the PIOP the limit, as v5z's (the same terms at the same
  sizes, the witness claim's conic `≤ 2/|E|`: [`docs/night/mgas.md`](docs/night/mgas.md) §2.1; asserted on leanPCS,
  not proved; v5z's Lean bound on the previous PCS, `V5z.End.ksBound_le`: `(Q + 2^22) · 2^-126 + 2^-378` for
  `Q ≤ 2^64`); zero knowledge about `2^-86.6 + Q · 2^-119` on leanPCS, v5z's bound (an extrapolation in the Lean's
  cost model, not proved; v5c's revealed values uniform in one stage, the pruned masks' Lemmas 3' and 6':
  [`docs/night/mgas.md`](docs/night/mgas.md) §2.2, [`docs/night/mmask.md`](docs/night/mmask.md) §3; v5z's Lean bound
  on the previous PCS, `V5z.End.zkBound_le'`: `(Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123`). The leanVM line
  on leanPCS (its openings at `2^-160` a query, its lists `listHi`): π1-rec4 139.61, **π2v8 148.20** (π2v9 the same, its
  rounds unchanged; the list's `K320` at 160 bits, `docs/night/listhash.md`) (the `t` round:
  `I` of degree `≤ 4N + 1`), the recursion 139.61 bits, π1-rec4's narrow batch challenges the limit
  ([`docs/night/rgas2.md`](docs/night/rgas2.md) §3, `params/`); on the previous PCS's model (what the Lean states),
  π1-rec4 128.79 and π2v7 at `pi2Bound7 ≤ 2^-64` (`formal/README.md`).

## What is proved and tested

**The Lean describes both lines on the previous PCS; the deployed code rests on tests.** Since 2026-12-18 both lines
open their claims with leanPCS (160 bits, SHAKE256-320 trees, 40-byte roots, fold grinds, `K320` payloads); since
2026-12-19 membership is v5c (313 B of calldata, pruned masks, `T`'s masks at `r = 9`) and the recursion π2v8 (377 B,
D8t, LC-VP, constant-free). Every theorem below but the night's (next paragraph) is about the protocols on PCS claim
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
(`keccak_graph_lean_is_current`; membership's `graph5_lean_is_current` compares v5c's graph in the previous PCS's claim form and passes) and the differential runners cannot read leanPCS's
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
- **leanPCS in Lean, vendored from leanVM `3f48028f`** ([`formal/LeanPcs`](formal/LeanPcs/README.md), built on h5, axioms
  `propext`, `Classical.choice`, `Quot.sound`): `LeanPcs.theorems_hold`, leanPCS's extraction (binding), completeness,
  zero-knowledge-layout completeness and zero knowledge, for leanVM's extractor and simulator, with the explanation
  [`docs/leanpcs/zk_for_free.tex`](docs/leanpcs/zk_for_free.tex). It states leanPCS itself, not this repository's two
  lines on top of it (their Lean is still on the previous PCS), at the Rust's WHIR shape (since 2026-12-20: after
  level 0 the domain shrinks by 4 bits, later levels fold 5), its 160-bit tables checked in exact arithmetic
  (`pcsShapeOK`) from certificates the Rust search writes (its README).
- **Argued and tested (current code)**: v5c's soundness and zero knowledge ([`docs/night/mgas.md`](docs/night/mgas.md)
  §2: the conic's binding, the pole condition (P5z) with v5c's owners asserted by `Index::new`, the revealed values'
  rank 9 at full size, `tests/v5z_hiding.rs`), the pruned masks' constructions and tests
  ([`docs/night/mmask.md`](docs/night/mmask.md): rows nonzero exactly in the masked lanes); π2v8's soundness
  ([`docs/night/rgas2.md`](docs/night/rgas2.md) §3, [`docs/night/rlcvp.md`](docs/night/rlcvp.md) §3) and its attack
  tests (`tests/d8t_attacks.rs`: ι skipped, padding ones, constants, a raw change at every role of the Keccak regions);
  the contracts' frame (`v5z::tests::frame_length_is_exact`, `two_proofs_one_transaction`, `pi2_real`'s raw-frame
  cuts, zeroed tails, appended bytes and two frames in either order); the layouts at full size and at leanPCS's query counts (`pcs_claim::mask`,
  from `W` at `2^18` and `T` at `2^20`: the opening's full inventory equal at the same coins but level 0's sibling
  digests, the unopened rows' first block free; ignored, at the real proof's coins), its tables, openings, revealed
  values' uniformity and cheating provers (`cargo test --release -p quotient --lib v5z`,
  [`V5Z.md`](docs/membership/V5Z.md) §7, [`V5Z160.md`](docs/membership/V5Z160.md) §7); every leanPCS opening
  byte-equal to `lean_pcs_prover`'s and accepted by `lean_pcs_verifier` (`pcs_claim::lean_pcs`,
  `tests/lean_pcs_reference.rs`), a claim whose `n` and point disagree rejected cleanly; π2's circuit: its free values
  pinned, its structure audited and targeted cheats rejected (`leanvm_rec`'s `tests/circuit_audit.rs`, ignored),
  `K320` at every length, the root and raw-frame attacks (`pi2_real.rs`); (P5z) evaluated as
  well as proved (`membership-p5z-check`), the two transcriptions of the padded wiring evaluated equal
  (`membership-sigma-agree`; proved too, `PcsQuotient5.paddedSigma_agree`); each contract equals its Rust verifier;
  the real π1 proofs at 32, 128 and 400 signatures (committed vectors) are accepted with their frame
  declaring exactly the claims their openings prove; π2's proof of the real 128-signature π1-rec4 proof is accepted,
  its openings verify, and every calldata byte but the frame's index flipped at bits 0 and 7 and the frame's attacks
  are rejected (`pi2_real.rs`, `frame_and_calldata_attacks`). π1-rec4 has no contract; its vectors are checked against
  the Rust verifier. On the previous PCS only (the runners not yet adapted): the Lean `Statement5` against the Rust v5z
  (`membership-v5z-differential`, the honest prover's stream and three openings included), and the leanVM line's
  differential runs.
- **Trusted**: the deployed Rust provers, for completeness; Keccak-f[1600] as a random permutation; the bytecode
  computes the recorded graph (by tests); for the membership prover's deployed zero knowledge, ChaCha12's
  pseudorandomness under its Keccak-256 KDF's key (zero knowledge is proved for the deployed prover with an ideal
  stream, `V5z.End.zeroKnowledge_plainWhir_stream`).

## Security notes

- **Claims on one commitment may be proven separately**: the out-of-domain answer binds the root, so the block's
  aggregation needs no grouping of declared claims. Soundness only: for zero knowledge, see the next point.
- **leanPCS.** Both lines' openings are leanPCS's (leanVM `10a632c8`), checked by `lean_pcs_verifier` (a git
  dependency, the reference) and made by `lean_pcs_prover` (`pcs_claim`'s options, the lanes' shapes, the codeword
  kept or not, a commitment in parts, byte-equal to its dense commitment and opening: tested at `2^16` and `2^17` by
  default and, ignored, up to `2^32` words, at π1's stacks and on π2's real path:
  `pcs_claim/tests/lean_pcs_reference.rs`, `review_deployed_layouts.rs`). A frame's payload `K320(list)` of its claims' list (their encodings
  concatenated, self-delimiting) is 320 bits from two Keccak-256 calls with distinct suffixes, collisions at `2^160`
  ([`docs/night/listhash.md`](docs/night/listhash.md)). What is enshrined (the PCS, the frame) is at 160 bits; the PIOPs and their transcripts stay at
  128 bits (membership about 126 bits as `Q/ε`, the previous PCS's Lean bound carried over, not proved on leanPCS;
  the recursion's PIOPs limit it, not the PCS, as modelled by `params/`). leanPCS's tables rest
  on [Jo26] and the sharp Johnson list, which `formal/` does not have. 
- **One opening per masked commitment.** The membership proof's `W` and `T` are opened exactly once each, one claim
  each; a second opening of either, or a batching of its claim with another, is outside Theorems 1 and 5 and may leak
  the witness. The API enforces it: `Tables` is opaque and not `Clone`, `verifier::open` takes it by value and opens
  `W` and `T` once each at the caller's claims, `quotient::opening::open` is crate-private, and `prove_with_seed`
  (deterministic) is for tests and vectors only.
- **Hiding.** The openings (leanPCS's, plain) are not zero knowledge; the membership proof is zero knowledge
  over them by its masked layouts and padding rows: argued and tested on leanPCS (the opening's inventory of rows,
  the unopened rows' uniformity), proved in Lean for v5z's full layouts on the previous PCS only, its bound on
  leanPCS an extrapolation ([`V5Z160.md`](docs/membership/V5Z160.md) §5). The deployed layouts are pruned
  ([`docs/night/mmask.md`](docs/night/mmask.md)): their argument (Lemmas 3' and 6', `T`'s Merkle hybrid from a leaf's
  second sponge block) is written and tested, not in Lean; `layout::MASK_EMPTY_GROUPS` restores the masks of `T`'s
  empty groups. Its masks and padding rows come from ChaCha12 keyed by a
  Keccak-256 KDF of an OS seed, the label and the cells' digest (`prover::Randomness::derive`,
  `layout::random_fill`): deployed, zero knowledge is computational (ChaCha12 a PRF); the Lean proves it statistical
  for the prover reading an ideal stream at the same positions (`V5z.End.zeroKnowledge_plainWhir_stream`, on the
  previous PCS).
- **Integrating the membership contract**: deploy with no owner; a proof carries no application context; never
  `DELEGATECALL` it (the superseded protocol's [`PROTOCOL.md`](docs/membership/PROTOCOL.md), "Integration", applies
  to v5c's contract unchanged). Its calldata's last byte names the frame of PCS claims: a transaction may carry
  several proofs, each in its own frame (π2's in its own two).
- **The prover's low-memory paths** make the dense prover's commitments and proofs (differential tests in
  `crates/membership/quotient`; leanPCS's own, `lean_pcs_prover`'s, in leanVM, and `pcs_claim`'s byte equality with
  it across its options).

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
  encoded densely: L19 in leanVM, [`docs/MINIMAL.md`](docs/MINIMAL.md) §0, [`docs/night/nowhir.md`](docs/night/nowhir.md));
  the prover's memory toward 2 GiB (what is left: the index and the working buffer at `T`'s commitment,
  [`docs/night/mmem2.md`](docs/night/mmem2.md) §4; halving `T` needs gas or a new theorem,
  [`docs/night/mtsplit.md`](docs/night/mtsplit.md)); in Lean, `WiringCheck5` by a kernel proof (it is evaluated), zero knowledge's floor `2^-89`,
  simulation-extractability in the fully programmable notion (the challenge proof verified through programmed edges:
  weak not proved, strong false; [`V5Z.md`](docs/membership/V5Z.md) §4.1).
- leanVM in Lean: the model gap (π2's circuit computes π1's Fiat–Shamir at the real Keccak-f[1600], π1's theorems are
  in the random-permutation model); the compiler's IV uniformity (`RecCompose.PatchChecked`) and `IvChecked` at other
  setup commitments; closed bounds at other shapes than the reference ([`formal/README.md`](formal/README.md),
  "Remaining").
- leanVM: capacity past 400 signatures on leanPCS (π2's circuit at 97.1% of `2^24` there); a lower-degree `SHA3` leaf
  by committing its seven address products `fp·o` in `C1` (54.5 → 28.5 pieces, about 11 ms a proof: a π1 format
  change not yet worth it).

## Provenance and licensing

The Rust code under `crates/` is derived from [leanVM](https://github.com/leanEthereum/leanVM) (Copyright (c) 2026
leanEthereum) and is licensed, like leanVM, under the MIT license ([`LICENSE-MIT`](LICENSE-MIT)) or the Apache License
2.0 ([`LICENSE-APACHE`](LICENSE-APACHE)), at your option. Every file says where it comes from in its first lines.

- **Removed: `crates/whir`** (2026-12-19, night `nowhir`), this repository's WHIR prover, derived from leanVM
  `c445e3d5`'s `pcs` (vendored in `crates/vendor/leanvm-c445e3d5/pcs` until 2026-12-18), with low-memory paths, lane
  tensors, trimmed trees and leanPCS's openings: every commitment and opening is `lean_pcs_prover`'s since leanVM
  `10a632c8` ([`docs/MINIMAL.md`](docs/MINIMAL.md) §0); its bit packing (`pack.rs`) moved to `crates/leanvm/flock`,
  unchanged. The workspace `Cargo.toml` and `rustfmt.toml` follow leanVM's.
- **Derived from leanVM `42422001`** (its Flock prover, the last leanVM commit that has one): `crates/leanvm/flock`
  (package `flock`), vendored in `crates/vendor/flock-42422001` until 2026-12-18, on leanVM `10a632c8`'s `primitives`
  and `parallel`. Without the BLAKE2s block; byte rows in the zerocheck, given row weights in the
  lincheck; new here: the Keccak-f block (`src/keccak.rs`) and the univariate-skip zerocheck (`src/zerocheck/skip.rs`).
  What Flock uses of `42422001`'s `primitives` and `pcs` that those lack is copied into the crate: `src/field`
  (GF(2^8), φ₈), `src/lagrange.rs`, `src/ntt`, and of `c445e3d5`'s `pcs` its bit packing, `src/pack.rs` (from
  `crates/whir`, removed); `src/transcript.rs` (new) states the transcript methods as a trait.
- **Adapted from leanVM `651453c6`** (branch `PCS-openings-aggregation`): `crates/membership/quotient` (the protocol of
  `flock::quotient`, its Cantor-basis domain, wiring, transcript; new here: the χ gate, the Keccak-256 statement, the
  claims and zero knowledge), `crates/membership/evm` (bytecode generator, recording scalar; its revm machine now `crates/evm_link/src/machine.rs`), and
  leanVM's Lean proofs `formal/quotient`, ported to this circuit (here `formal/QuotientSecurity`).
- **Adapted from leanVM `42422001`'s `crates/verifier`**: `crates/leanvm/statement` (the same protocol, generic over the
  scalar; new here: the Keccak-256 chain, the tower-order ring map, the Keccak-f terminal, the workloads, the EVM
  recorder). Its `SHA3` table and the workloads follow leanVM **`9d50c92a3`**, which `prover/dump_keccak/` patches to
  write its traces.
- **leanVM `10a632c8`, vendored in `crates/upstream`** (since 2026-12-20, git dependencies before; leanVM, branch `lean-pcs-zk-for-free`, MIT OR Apache-2.0; its README lists the changes against upstream):
  `lean_pcs_verifier` (the reference verifier of `pcs_claim::lean_pcs`; also the elements' bytes); its `verifier`
  crate as `leanvm_verifier` (leanPCS's field, transcript and errors); `primitives` and `parallel` (its one prover
  tree's base, `crates/prover/*`: fields and their conversions to `verifier::E`, kernels, multilinear helpers,
  streaming stores, the pool), `keccak256` (through `primitives::hash`: Keccak-256 and the trees' batched SHAKE256
  from a state) and `allocator`; `fiat_shamir_prover` (the provers' leanPCS transcript and the Merkle openings'
  bytes); `bench_harness` (the benches' and tests' harness); `lean_pcs_prover` (every commitment and opening of
  `pcs_claim::lean_pcs`); `pcs` (its prover's WHIR, in `pcs_claim`'s masked-layout tests only, `src/test_whir.rs`).
- **leanVM `3f48028f`, Lean** (branch `lean-pcs-zk-for-free`, MIT OR Apache-2.0): `formal/LeanPcs` (the import closure of
  leanPCS's end theorems, unchanged but for the trimmed root; origin, changes and build in its README) and
  `docs/leanpcs/zk_for_free.tex` (unchanged).
- **New here**: `crates/leanvm/{univariate,rec,gf2_linear}`, `crates/evm_link`, `crates/pcs_claim`, `params/`,
  `formal/Statement`.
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
  `crates/leanvm/*` (`leanvm_*`; `statement` is `leanvm_statement`; `flock`). What leanVM has is
  vendored at one revision in `crates/upstream`, in leanVM's own layout, so that it can be changed here; its README lists every change against upstream. Design documents live in `docs/`, by
  line; each crate's README says what it is, how to test it, and where its design is.
- **Figures.** Current figures live in this file's "Numbers" and in the README's tables; design documents give the
  figures their design explains; superseded ones go to [`docs/HISTORY.md`](docs/HISTORY.md).
- **Provenance.** Every file says where it comes from in its first lines (summed up above). A derived file lists its
  changes against upstream in its header.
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
  with the Lean side. Since 2026-12-18 those that depend on the PCS write leanPCS's (roots, openings, `K320`), ahead
  of the Lean, which describes the previous PCS until it is adapted: the checked-in `Evm5/Evm5/Graph.lean` and the
  leanVM line's Lean files are still version 1's, and their checks are ignored (membership's `graph5_lean_is_current` excepted: it passes on v5c's graph in the previous PCS's claim form;
  `keccak_graph_lean_is_current`). Since 2026-12-19 the membership ones (`dump_v5z_circuit`, `v5z_statement_vectors`,
  `lean5.rs`, `dump_circuit`) write v5c's circuit and stream, ahead of the Lean, and `crates/leanvm/rec`'s
  `tests/lean_d8_circuit.rs` writes D8t's sponge circuits on π2v8 (byte-equal to `formal/RecCircuit`'s);
  [`docs/LEAN_PORT.md`](docs/LEAN_PORT.md), "Lean-facing files". Frozen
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
cargo test --release -p evm -- --ignored --nocapture gas_report          # the contract's gas (v5c)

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

The Lean builds run on the build hosts (h1, h3, and h4 to h6 where allowed) under `/root/pcs-quotient-fv/` only (the rest
of each host is other work), on Lean `v4.36.0` and Mathlib `v4.36.0`. Copy the repository there (rsync, without `.lake`
and `.packages`). Nothing is linked: what `formal/` uses of leanerVM `mumbai` is vendored in `formal/leanervm` and Clean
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
its own. Build figures of the port to `v4.36.0`: JOBS. The evaluated checks and differential runs:
[`formal/README.md`](formal/README.md), "Building".
