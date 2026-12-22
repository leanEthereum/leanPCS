<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion on leanPCS

**Status: the switch of 2026-12-18; π2 since superseded.** π1-rec4 and π2 ([`SPEC-REC.md`](SPEC-REC.md),
[`PI2.md`](PI2.md)) commit, open and claim with **leanPCS**, leanVM's 160-bit plain PCS (then leanVM `7ded2a60`, a git
dependency; since 2026-12-20 leanVM `10a632c8`, vendored in `crates/upstream`; `crates/pcs_claim`'s `lean_pcs`,
checked by `lean_pcs_verifier`). The PIOPs, their Keccak-256 transcripts and their parameters stay at 128 bits, by
decision; what is enshrined in Ethereum is at 160 bits. "Measured" figures are from this branch's tests and runs on an
AMD EPYC 9355P; "modelled", from `params/leanvm_rec_params.py`.

This note describes π2v5 on D16v, the switch's π2: its frame of PCS claims with `K320` payloads (§0, §1) and D16v's
`k4` rows and fused later-block XORs (§3) are history. **π2 is now π2v10 on D8t** ([`PI2.md`](PI2.md)): the same
leanPCS layer (40-byte roots, five-limb ports, π1's three claims hashed in π2's circuit), but each claim hashed with
its tag, `h40("leanPCS-claim", c)`, into the statement of one leanPCS proof frame; 570 B, **41,480 gas**, three openings
of π2 (`W`, the setup's `σ` at `2^24` words, `Q`), π2 at 148.20 bits as `Q/ε` (the recursion 139.61, unchanged).
π1-rec4's part (§1; §2's roots and π1's transcript; §5) is current.

## 0. Before and after, 128 signatures (the EIP draft's benchmark)

| | before (PCS version 1, `2bec254f`) | after (leanPCS) |
|---|---:|---:|
| prover, trace → π1-rec4 → π2 and openings (the pipeline: median of 5 runs interleaved with the other column's, each the median of 5 warm passes, 8 threads, `taskset -c 0-7`, the EPYC, 2026-12-18) | 2.382 s | **2.406 s** |
| of which π1-rec4 / its openings / π2 / its openings (one run) | 0.885 / 0.183 / 0.784 / 0.521 s | 0.900 / 0.200 / 0.758 / 0.547 s |
| peak RSS | 15.35 GB | 15.76 GB |
| calldata | 577 B | **593 B** (two roots of 40 bytes) |
| execution | 31,212 | 34,345 |
| frame of PCS claims | 225 B (1 + 7 · 32) | 281 B (1 + 7 · 40) |
| gas with the frame and `pcs_gas` 12,000 (floor-bound) | 63,328 | **67,936** (+4,608) |
| claims | 7 (π1's 3 hashed in π2's circuit, π2's 4) | 7 (the same) |
| π2's circuit | 16,413,312 positions (97.8% of `2^24`) | 16,450,528 (98.1%) |
| π1-rec4's openings / π2's (bytes, not calldata) | — | 451 + 434 + 361 KB / 396 + 414 + 485 + 487 KB |
| soundness as `Q/ε` at `Q = 2^64` (modelled) | 127.86 | **139.6** (`listHi`), 144.1 (`jl`) |

At 400 signatures (the real proof): 593 B, 42,605 execution, 68,481 gas (the standard rate binds: 305 selector
pairs), π2 at 16,714,528 positions (99.6%), the three claims hashed. π1-rec3 (`C1`'s claim alone hashed): 965 B,
91,744 gas. The 4,608 gas are the frame's 8 bytes a claim (3,584) and the roots' 16 calldata bytes (1,024).

## 1. What leanPCS changes underneath

| | PCS version 1 (`c445e3d5`) | leanPCS |
|---|---|---|
| target | each WHIR group `≤ 2^-128` (`269 · 2^-137` a query) | each verifier message `≤ 2^-160` (a ground one after its grind) |
| Merkle hash, root | Keccak-256, 32 B | SHAKE256-320, **40 B** (the same Keccak-f count) |
| claim | `1 ‖ n ‖ root(32) ‖ ood(24) ‖ point ‖ value`, `82 + 24n` B | `1 ‖ n ‖ root(40) ‖ ood(24) ‖ point ‖ value`, **`90 + 24n` B** |
| frame payload (then) | `keccak256(claim)`, 32 B | **`K320(claim) = keccak256(claim ‖ 0x00) ‖ keccak256(claim ‖ 0x01)[0..8]`**, 40 B (π2v10: `h40("leanPCS-claim", claim) = K320("leanPCS-claim" ‖ claim)`, into the statement) |
| opening seed | `keccak256(claim)` | `SHAKE256-320(claim)` |
| `n` | 15 … 28 | 16 … 32 |
| level-0 queries (rate 1/2), fold grinds | 223–225, none | 287–289, up to 16 bits before each fold challenge |
| level-0 list (`listHi` / `jl`) | 4,473 at `2^27`, 6,296 at `2^26`, 9,952 at `2^24`, 3,564 at `2^28` | 414 / 86 at `2^25..27`, 825 / 171 at `2^24`, 277 / 58 at `2^28..29` |

## 2. What changed in the line

- **Roots of 40 bytes** in both streams (`transcript::ROOT_BYTES`; `Channel::next_root` reads a root as its bytes
  `0..16`, a 128-bit element, then `16..40`, a scalar), in π1's IV (`SetupRoots`: `F`'s root), in π2's IV (tag
  `leanvm-rec-iv-v4`) and transcript (then `leanvm-rec-pi2v5`, now `leanvm-rec-pi2v10`), which absorb `W`'s and `Q`'s whole roots.
- **Claims and contracts** (π2v5's frame, history): `evm_link::LeanClaim` (a root as two words: its first 32 bytes, then its last 8 on top of a
  word), `declared_lean_claims` (removed 2026-12-21); π2's seed reads π1's three `K320` payloads (five 64-bit words each, `PAYLOAD_WORDS`,
  two `FRAMEDATALOAD`s a payload).
- **π1's transcript** takes one Keccak-f more (107): the call that absorbs `C2`'s commitment (1,592 B and the state)
  reaches 1,632 B, one byte past 12 blocks. Its slices and `C2`'s commitment must all precede `t`, so the block stays.
- **π2's circuit** (π2v5; π2v10 hashes each claim with its tag) hashes π1's three claims into their `K320` payloads (`Sponge::k320`): the two Keccak-256 share every
  block within the claim, absorbed once; the second's last block reads copies of that state, so a payload costs one
  permutation more than a hash, not a second hash. Payloads and roots are five-limb ports, fingerprint
  `(L_0 + Y L_1 + Y² L_2) + γ (L_3 + Y L_4)` (degree 1 in `γ`, as the four-limb one).
- **Tests on leanPCS**: the five committed π1 vectors regenerated by the real prover on leanVM `9d50c92a3`'s traces;
  `prove_real.rs`, `evm_vectors.rs`, `circuit.rs`, `witness_plan.rs`, `pi2.rs`, `pi2_real.rs` (`real_end_to_end`,
  `frame_and_calldata_attacks`, `real_gas`) and the pipeline pass. π2's smallest stack is leanPCS's `2^16`.

## 3. The row budget: option C, the three claims hashed at `2^24`

`K320` and the 40-byte roots would have cost π2's circuit about 523K positions (π1's 13th block 133K, a second hash's
last permutation and its copies about 130K a claim), which did not fit at 97.8%. Two changes to D16v, each keeping the
circuit's meaning (the real proofs end to end, every mutation caught, `Circuit::check`), free 476K at 128 signatures:

| measured, positions of `2^24` | 128 signatures | 400 signatures |
|---|---:|---:|
| before (PCS version 1) | 16,413,312 (97.8%), 176 pairs | 16,684,592 (99.4%), 232 pairs |
| **plane 4 makes a fifth of the D values** (`keccak16`, region `k4`: plane 4's spare role 15 pushes `D_(j+1)[0][z] = C_(j+1)[4][z] + C_(j+1)[1][z−1]`, its own row's `P_4[4]` and one pull; `kd` falls from 344 to 160 rows a permutation: 128,000 positions, 130,944 before) | 16,051,200 (−362,112) | 16,316,592 (−368,000) |
| **a later block's free bit XORs at its own slot** (`units::Bools::bit_fused`: the self-loop and a slot pushing the bit plus its pull, where the sponge places the state bit; 2 positions a bit, 4 before) | 15,937,440 (−113,760) | 16,200,272 (−116,320) |
| leanPCS: 40-byte roots (π1's 13th block, 8 more bytes a claim), `K320` on π1's three claims, five-limb ports | **16,450,528 (98.1%)**, 197 pairs | **16,714,528 (99.6%)**, 305 pairs |

The verifier's formula terms grow from 330 to 454 (`k4`'s and the fused units' formulas), and the selector pairs at 400
signatures from 232 to 305 (less room to pad): execution 34,345 at 128 signatures (31,212), 42,605 at 400 (35,452).
At 400 signatures the circuit is 58 rows under `2^20` once padded, π1-rec4's three claims hashed; a larger shape
hashes fewer, the compiler dropping the last first while the circuit does not fit (SPEC-REC §2.4.6).

**Lean-facing outputs that change** (the Lean is not adapted): π2's circuit (`k4`, `bit+xor`, `port5`, `K320`, 40-byte
roots) and π1's recorded graph (40-byte roots), which `crates/leanvm/rec/tests/lean_graph_keccak.rs` checks and
`lean_circuit_keccak.rs`, `lean_statement_keccak.rs`, `lean_pi2_prover.rs` (ignored runs) write for `formal/`'s
differential runners; `keccak_graph_lean_is_current` is ignored until `formal/` states leanPCS. The univariate
vectors' Lean files (`crates/leanvm/univariate/tests/lean_keccak_vectors.rs`) change with the vectors.

## 4. The prover

+0.024 s (+1.0%: 2.406 s against 2.382 s; an earlier series, before the foundation's release of the level-0 leaf
digests, 2.389 s against 2.386 s): the commitments hash as many Keccak-f (SHAKE256-320 and Keccak-256 share the rate);
the openings take 1.29 times the queried rows and the fold grinds (about 2.25M expected Keccak-f over the seven
openings), +0.017 s (π1's) and +0.026 s (π2's); π2's proof is 0.026 s faster (its circuit's changes). Peak memory
+0.41 GB (40-byte tree nodes). The openings are 1.3 to 1.4 times larger (not calldata).

## 5. Soundness (modelled)

`python3 -I params/leanvm_rec_params.py`, section "on leanPCS": the rounds' Schwartz–Zippel errors are unchanged, the
lists are leanPCS's, its openings charged once at `2^-160` a query. As `Q/ε` at `Q = 2^64`:

| | weakest round after its lists | before | leanPCS, `listHi` (`jl`) |
|---|---|---:|---:|
| π1-rec4, 128 signatures | the batch's 13 narrow pairs, `8/2^160 · L_C1 L_C2` | 128.79 | **139.61** (144.15) |
| π1-rec4, 400 signatures | the same, 14 pairs | 128.86 | 140.77 (145.28) |
| π2v5 (`N = 2^24`; π2v10: 148.20, [`PI2.md`](PI2.md)) | `t`, `5N/2^192 · L_W L_Q` | 128.93 | 147.88 (152.39) |
| **the recursion** (π2, π1-rec4 and the merge hazard `2^16/2^192`) | | 127.86 | **139.61** (144.14) |

- **The PIOPs limit it, not the PCS.** Before, WHIR's `2^-128.93` a query set every figure (charged twice in the
  recursion: 127.86). With leanPCS the weakest term is π1-rec4's paired batch, 160-bit narrow challenges at degree 8
  (`2^-157` before the lists: at most 157 bits whatever the PCS).
- **At 128 bits, by decision**: π1's and π2's Keccak-256 transcripts (collisions after `2^128` calls) and the narrow
  challenges; the per-query figures above are at `Q = 2^64`. The frame's payloads were `K320`'s (collisions at
  `2^160`), and the in-circuit payloads with them; π2v10's claim hashes and statement are `h40`'s, the same bound.
- The Lean (`formal/`) states the previous PCS (`WhirBridge`'s `269 · 2^-137`, 32-byte digests and roots, the 128-bit
  lists) until it is adapted.

## 6. What is left

- Past 400 signatures π2's circuit (D8t: 97.1% of `2^24` at 400) hashes fewer of π1's claims, the last dropped first
  (SPEC-REC §2.4.6).
- `formal/` on leanPCS, and the Lean-facing outputs of §3 with it.

## 7. The previous PCS's code, removed

Once both lines ran on leanPCS (2026-12-18), the previous PCS's Rust went: PCS claim version 1 (`pcs_claim`'s root,
`evm_link`'s `Item::DeclaredClaim` and 32-byte payloads), leanVM `c445e3d5`'s own WHIR profile, transcript and
Keccak-256 trees in the vendored `pcs`, and the vendored `verifier`, `fiat_shamir` and `bench` (but its allocator),
replaced by leanVM `7ded2a60`'s `verifier`, `fiat_shamir_prover` and `bench_harness` (git dependencies at that
commit; leanVM `10a632c8`'s, vendored in `crates/upstream`, since 2026-12-20). Every
proof, vector and gas figure above is unchanged ([`AGENTS.md`](../../../AGENTS.md), "Provenance").
