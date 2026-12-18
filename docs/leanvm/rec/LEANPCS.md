<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion on leanPCS: the plan

**Status: plan (2026-12-18), nothing built.** What changes for π1-rec4 and π2v4 ([`SPEC-REC.md`](SPEC-REC.md),
[`PI2.md`](PI2.md)) when every commitment, opening and claim becomes **leanPCS**'s: leanVM's branch
`lean-pcs-zk-for-free` at `acec1409`, `crates/lean_pcs/verifier` (`lib.rs`, `params.rs`, `hash.rs`). The PIOPs, their
Keccak-256 transcripts and their parameters stay at 128 bits as they are; only the PCS underneath moves to 160 bits.
"Measured" figures are from this repository at `2bec254f` (`tests/counts.rs`, `SPEC-REC.md`); "computed" ones from
leanPCS's own parameter search, ported to Python (it reproduces `WHIR_QUERIES` and `WHIR_FOLD_GRINDING` at rate 1/2
exactly); "estimate" means not measured.

## 0. Summary

| at 128 signatures | today | 32-byte payload `keccak256(claim)` | 40-byte payload `K320(claim)`, `N = 2^24` | `K320`, `N = 2^25` |
|---|---:|---:|---:|---:|
| π1's claims hashed in π2's circuit | 3 | 3 | **2** (`C1`, `C2`; the contract encodes `F`) | 3 |
| π2's positions (estimate) | 16,413,312 (97.8%) | ≈ 16.55M (98.6%) | ≈ 16.14M (96.2%) | ≈ 16.94M (50.5% of `2^25`) |
| calldata | 577 B | 593 B | 857 B | 593 B |
| frame (1 + 7 payloads) | 225 B | 225 B | 281 B | 281 B |
| gas with the frame and `pcs_gas` 12,000 (floor) | 63,328 | **64,352** | **84,832** | **67,936** |
| prover, trace → π2 and openings (estimate) | 2.29 s, 15.6 GB | ≈ 2.33–2.40 s, +0.25 GB | the same | ≈ 3.5 s, ≈ 27 GB |
| soundness as `Q/ε` at `Q = 2^64` (modelled) | 127.86 | 139.6 (144.1) | 139.6 (144.1) | 139.6 (144.1) |

At 400 signatures the 32-byte payload does not fit `2^24` with the three claims hashed (≈ 42K positions over, §2.3):
the rule drops `F` there (81,248 gas). The soundness is limited by π1-rec4's PIOP (its narrow batch challenges), no
longer by the PCS (§5).

## 1. What leanPCS changes underneath

| | today (PCS version 1 of `c445e3d5`) | leanPCS |
|---|---|---|
| target | each WHIR group `≤ 2^-128` (`269 · 2^-137` a query) | each verifier message `≤ 2^-160` (a ground one after its grind) |
| Merkle hash, root | Keccak-256, 32 B | SHAKE256-320, **40 B** (same Keccak-f count: rate 136 B both; a 512-B leaf 4 blocks, a node 1) |
| claim | `1 ‖ n ‖ root(32) ‖ ood(24) ‖ point ‖ value`, `82 + 24n` B | `1 ‖ n ‖ root(40) ‖ ood(24) ‖ point ‖ value`, **`90 + 24n` B** |
| out-of-domain point | `keccak256("leanPCS-ood" ‖ 1 ‖ n ‖ root ‖ j)`, low 24 B | the same over the 40-byte root |
| opening seed | `keccak256(claim)` | `SHAKE256-320(claim)` |
| `n` | 15 … 28 | **16 … 32**: π2's quotient table is no longer capped at `2^28` |
| level-0 queries (rate 1/2) | 223–225 | 287–289 |
| fold grind | none | up to 16 bits before each fold challenge |
| level-0 list (jl / `listHi`) | 4,473 at `2^27`, 6,296 at `2^26`, 9,952 at `2^24`, 3,564 at `2^28` (`listHi`) | 86 / 414 at `2^25..27`, 171 / 824–825 at `2^23..24`, 58 / 277 at `2^28..29` |

Every commitment of the line is within 16 … 32 variables: π1's `C1` 27 (28 at 400 signatures), `C2` 26 (28), `F` 23;
π2's `W` 24, setup 25, `Q` 28.

## 2. π1-rec4 and π2's circuit

### 2.1 π1's transcript

- **Roots of 40 bytes in the stream**, as they are (`KeccakWriter::send_root`, `Channel::next_root`: `root[0..16]` as
  a 128-bit element and `root[16..40]` as a 24-byte one; the recorder's `Node::Input`). The out-of-domain answers stay
  24-byte scalars. The stream grows by 16 B (9,280 → 9,296 at 128 signatures).
- **One more Keccak-f.** The call that absorbs `C2`'s commitment (measured: 1,592 B of data and the 32-byte state,
  12 permutations) reaches 1,632 B with the 8 bytes more: the padding byte no longer fits 12 blocks, so **13**. The
  call that absorbs `C1`'s (192 B) stays at 2. π1-rec4: **107 Keccak-f** (106), 60 calls. One byte less in that call
  would avoid it; nothing in it is redundant (the bus's 47 fingerprints and leaf products, Flock's 17 slices, `C2`'s
  root and answer, all before `t`).
- **π1's IV** binds the setup commitment `F` (`contract::SetupRoots`): its root becomes 40 B. The PCS needs no other
  binding: the claims' bytes and the IV change with it.

### 2.2 π1's claims in π2's circuit

A claim is now `90 + 24n` bytes: 738 (`C1`, 27), 714 (`C2`, 26), 642 (`F`, 23); 762 at 28. **Its Keccak-256 takes as
many permutations as today** (6, 6, 5; 6 at 28): the 8 bytes cross no block boundary. What the circuit hashes depends on
the payload:

- **32-byte payload** `keccak256(claim)`: unchanged but for the root's 8 more stream bits (forwarded) and the
  40-byte constant `F` root. +≈ 0.5K positions.
- **40-byte payload** `K320(claim) = keccak256(claim ‖ 0x00) ‖ keccak256(claim ‖ 0x01)[0..8]`: two Keccak-256 of
  `len + 1` bytes. **They share every block but the last** (the claim's full blocks: 5, 5, 4), so the second costs one
  permutation (its last, trimmed to plane 0: 126,848 positions) and its last block's XOR units, not six: **≈ 130K
  positions a claim** (a new `Sponge` gadget that forks the state after the shared blocks; without it, +6 permutations
  a claim, ≈ 0.8M, and two claims would have to leave the circuit). The digest becomes **five** 64-bit words, a
  five-limb port, fingerprint `(L_0 + Y L_1 + Y² L_2) + γ (L_3 + Y L_4)` (degree 1 in `γ`, as the four-limb one).
- **π2's own verifier** absorbs `W`'s and `Q`'s 40-byte roots whole (+16 B in its chain), so that its challenges bind
  the commitments its claims name.

### 2.3 The row budget (`2^24` = 16,777,216; today 16,413,312 used at 128 signatures, 16,684,592 at 400)

| change (positions, estimate from the measured unit costs) | 128 | 400 |
|---|---:|---:|
| π1's 13th block in the `C2` call: a Keccak-f (130,944) and a block's XOR units (≈ 2,176) | +133K | +133K |
| 16 more stream bytes, the 8 more root bytes of each hashed claim | +0.5K | +0.5K |
| **32-byte payload, three claims hashed** | **≈ 16.55M (98.6%)** | **≈ 16.82M: over by ≈ 42K** |
| `K320`: the second Keccak-256 of each hashed claim (forked state) | +130K a claim | +130K a claim |
| `K320`, three claims hashed | ≈ 16.94M: over by ≈ 160K | over by ≈ 430K |
| `F` left to the contract: its 5 permutations (650,624), 23 coordinates' and its value's free bits and packings (≈ 11.5K), its 4 later blocks' XORs (≈ 8.7K), its second hash (≈ 130K); +13 element ports (≈ 0.3K) | −800K | −800K |
| **`K320`, `C1` and `C2` hashed** | **≈ 16.14M (96.2%)** | **≈ 16.41M (97.8%)** |

So:

- **32-byte payload**: the three claims fit at 128 signatures with ≈ 230K to spare (more than at 400 signatures
  today, 99.4%); at 400 signatures `F` leaves the circuit. `compile::hashed_claims` becomes "as many as fit", the last
  dropped first, instead of a fixed list by shape (the compiler refuses a circuit past `2^24` today).
- **`K320`**: at `2^24`, by SPEC-REC's rule, `F` leaves the circuit at both shapes. The other savings found are too
  small: the shared coordinates' free bits (≈ 28K, SPEC-REC §3) and the 13th block (133K, if a byte of that call could
  go) together do not cover the 160K. **`N = 2^25` holds all three**, now that leanPCS commits up to `2^32` words
  (`Q`'s sixteen slots, `2^29`; SPEC-REC rejected `2^25` only for WHIR's `2^28`), at twice π2's prover.

## 3. π2's contract

- **ABI**: no selector; π1's public input (32), `W` and `Q` as root (40) and answer (24) each, the 18 values (432),
  and for a claim the circuit does not hash its distinct elements, then the frame's index (1). For `F`: its 12 narrow
  challenges (`z_1 … z_12`, 20 B each, `Read::Narrow`: its 23 coordinates are the pairs' `y_0, y_1` and the twelfth's
  `y_0`) and its value (24): **+264 B**. `F`'s root and answer are the contract's constants.
- **The frame**: π1's claims at payloads 0 … 2 and π2's four at 3 … 6, 32 or 40 B each. π2's seed reads π1's hashed
  claims' payloads (`Read::Frame`, 32 or 40 B); for `F` the contract encodes its 642 bytes, hashes them (one or two
  `KECCAK256`) and compares. π2's four claims: packed as today with 40-byte roots, then hashed once (32 B) or twice
  (`K320`, ≈ 170 gas more a claim).
- **Gas** (floor-bound in every case: `64 · (calldata + frame) + 5,000 + 1,000 · 7`):

| | calldata | frame | with the frame | execution (estimate) |
|---|---:|---:|---:|---:|
| today | 577 | 225 | 63,328 | 31,212 |
| 32 B, three hashed (128 signatures) | 593 | 225 | **64,352** (+1,024) | ≈ 31,400 |
| 32 B, `F` encoded (400 signatures) | 857 | 225 | 81,248 | ≈ 39,300 |
| `K320`, `F` encoded (`2^24`) | 857 | 281 | **84,832** (+21,504) | ≈ 35,700 |
| `K320`, three hashed (`2^25`) | 593 | 281 | **67,936** (+4,608) | ≈ 32,000 |

The payload's own price is `7 · 8 · 64 = 3,584` gas; at `2^24` the real difference between the payloads is the
circuit's room: `K320` costs `F`'s 264 calldata bytes too, **20,480 gas** more than the 32-byte payload at 128
signatures. Encoding `F` costs ≈ 4K of execution (its pairs' 24 products, its 642 bytes in memory, its hash, 13 ports'
fractions), below the floor.

## 4. The prover

- **Commitments**: the same Keccak-f count (SHAKE256-320 and Keccak-256 have the same rate); the trees' nodes are
  40 B: +25% of tree memory (`Q`'s +128 MiB, `C1`'s +64, `C2`'s +32): ≈ +0.25 GB at the peak (estimate).
- **Openings**: 1.29× the queried rows and paths (level 0: 288 against 224), and the fold grinds: expected Keccak-f
  `Σ_level folds · 2^g`: π1's `C1` 599K, `C2` 242K, `F` 199K; π2's `W` 399K, setup 118K, `Q`'s two 347K each: **2.25M**
  beside today's 17-bit query grinds (≈ 4.6M). The sumchecks and the later levels' commitments do not change. π1's
  openings (0.18 s) and π2's (0.51 s): ≈ +0.04–0.1 s together (estimate). Openings ≈ +40% in size (not calldata).
- **π1 and π2's circuit**: one Keccak-f more in π1's transcript, `N` unchanged at `2^24`: no change in time.
- **Total**: ≈ 2.33–2.40 s (2.29 s); at `N = 2^25` π2 and its openings double: ≈ 3.5 s, ≈ 27 GB (estimate).

## 5. Soundness

Modelled with `params/` (`leanvm_univariate_params.py`, `leanvm_rec_params.py`), leanPCS's level-0 lists in place of
leanerVM's and its openings charged once at `2^-160` a query. The rounds' Schwartz–Zippel errors are unchanged; the
lists shrink 11 to 15 times (`listHi`), 50 to 75 (`jl`). Bits as `Q/ε` at `Q = 2^64` with `listHi` (leanerVM's bound, what a Lean port would
use); with leanPCS's Johnson list `jl` in brackets:

| | weakest round after its lists | today | leanPCS |
|---|---|---:|---:|
| π1-rec4, 128 signatures | the batch's 13 narrow pairs, `8/2^160 · L_C1 L_C2` | 132.3 → 128.79 with WHIR | **139.6** (144.1) |
| π1-rec4, 400 signatures | the same, 14 pairs | 133.4 → 128.86 | 140.8 (145.3) |
| π2 (`N = 2^24`) | `t`, `5N/2^192 · L_W L_Q` | 140.6 → 128.93 | 147.9 (152.4) |
| **the recursion** (π2 + π1-rec4 + the merge hazard `2^16/2^192`) | | **127.86** | **139.6** (144.1) |

- **The PIOPs limit it, not the PCS.** Today WHIR's `2^-128.93` a query set every figure (and was charged twice in
  the recursion, hence 127.86). With leanPCS's `2^-160` the weakest term is π1-rec4's paired batch: 160-bit narrow
  challenges at degree 8 (`2^-157` before the lists, so at most 157 bits whatever the PCS), then `t`'s identities
  (150.5 after the lists). Charging the openings twice no longer matters.
- **What stays at 128 bits, by decision**: π1's and π2's Keccak-256 transcripts (collisions after `2^128` calls),
  the 32-byte payload if kept (collisions at `2^128`; `K320` at `2^160`), the narrow challenges. The figure above is
  per query at `Q = 2^64`; the design target remains 128 bits.
- The Lean (`formal/`) states the previous PCS until it is adapted: `WhirBridge`'s `269 · 2^-137`, 32-byte digests,
  the 128-bit lists. Not touched here.

## 6. The work (phase 2, on the foundation)

1. `leanvm_statement`: 40-byte roots in the channel, the writer, the recorder and the codegen; frame words of the
   payload's width; the transcript tests.
2. `leanvm_univariate`: commitments and openings through the foundation's `pcs_claim` (`commit_words`,
   keep-codeword commits, `open`, `verify_claim`, `wire_proof`); `SetupRoots` of 40 B; the IV; π1's own contract (test
   only) on the new frame.
3. `leanvm_rec`: the claim bytes; the forked `K320` sponge (if chosen); `hashed_claims` by fit; five-limb ports;
   `F`'s encoding in the contract (`Read::Narrow` ports); π2's commitments, IV (`leanvm-rec-iv-v4`) and transcript
   (`leanvm-rec-pi2v5`); the witness plan.
4. Vectors regenerated by the real prover (`tests/prove_real.rs`, `WRITE_VECTORS`): the traces exist on h2
   (`~/leanpcs-work/traces/xmss{32,128,400}`) and h3 (`~/pcs-perf/traces/xmss128`), none on h4.
5. `pi2_real.rs` (`real_end_to_end`, `frame_and_calldata_attacks`, `real_gas`), `bench.sh` on h4, before and after;
   `params/` updated; `SPEC-REC.md`, `PI2.md`, `AGENTS.md`'s leanVM column.

## 7. Open questions

1. **The payload**: `keccak256(claim)` (32 B: 64,352 gas, three claims hashed at 128 signatures) or `K320` (40 B:
   84,832 at `2^24`, or 67,936 at `2^25` with ≈ +1.2 s of prover).
2. If `K320`: `2^24` with `F` encoded, or `2^25` with the three hashed.
3. If 32 B: at 400 signatures `F` leaves the circuit (81,248 gas there), unless a byte of π1's `C2` call can go.
4. From the foundation (`crates/pcs_claim`, `crates/evm_link`): the claim's 40-byte root in `evm_link::Claim<Word>`
   and its packing; a frame read of the payload's width for π2's seed; `claim_len(n) = 90 + 24n`; the prover API the
   line uses today (`commit_words`, `commit_keeping_codeword`'s kept codeword, `open`, `open_batch`,
   `evaluate_lanes`, `wire_proof`, `Codeword::Free`, `PcsClaim::of_words`, `verify_claim`).
