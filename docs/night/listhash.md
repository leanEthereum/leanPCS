<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# One hash of a list of PCS claims a frame (`listhash`, 2026-12-19)

The user's change, implementation first (the EIP draft `eip-draft_leanPCS.md` is **not** edited here: the user will
update it later). Before, a frame of PCS claims carried one 40-byte payload a claim, `K320(claim)`, and a transaction
paid `pcs_gas = 5,000 + 1,000` a claim. Now:

- **A frame of PCS claims declares a list of claims by one payload**, the **flat** hash of the list:
  `payload = K320(claim_1 ‖ claim_2 ‖ … ‖ claim_k)`, each claim's bytes as before (`0x01 ‖ n ‖ root (40) ‖ ood (24) ‖
  point (24 n) ‖ value (24)`, `90 + 24 n` bytes). The frame is `PCS_SCHEME ‖ payload`, exactly `1 + 40` bytes whatever
  `k`. `K320(m) = keccak256(m ‖ 0x00) ‖ keccak256(m ‖ 0x01)[0..8]`, as before.
- **The PCS gas is a flat 5,000 a transaction with PCS claims**, however many claims and frames (no per-claim term).
- **The block's side** (the mock `evm_link::machine::PcsFrame` stands for it): a frame is valid iff its one payload
  is `K320` of the concatenation of a list of claims each of which the block proves by its opening. The list is
  self-delimiting (each claim's length is `90 + 24 n`, `n` its second byte), so the block (or anyone given the list's
  bytes) splits it back (`evm_link::wire::split_claims`, `pcs_claim::lean_pcs::decode_list`).

## Implementation

- `evm_link`: `Item::DeclaredLeanClaims(Vec<LeanClaimWords>)` packs the list (the last claim first: a claim's packing
  writes the 30 bytes before its start, which are the previous claim's tail, packed after it), writes the suffix byte,
  hashes twice and compares with `FRAMEDATALOAD(1)` and the top 8 bytes of `FRAMEDATALOAD(33)`.
  `LeanClaim::frame` (the frame counted from the one calldata names) replaces the payload index.
  `pcs_frame_check(calldata_len, frame)` checks mode, scheme and the exact length `1 + 40`; `frame_index(.., frame)`
  pushes `calldata[last] + frame`; `declared_lean_claims(calldata_len, frames, claims)` checks `frames` frames and each
  frame's list. The machine's `PcsFrame` holds a list a frame (`PcsFrame::k320`, `lists`, `then`), records the lists
  the contract checked split into their claims (`Outcome::claims`), and its gas model is `pcs_gas(has_claims)` =
  `PCS_GAS` = 5,000 and `frame_tx_gas(calldata, execution, frames' data, has_claims)`.
- `pcs_claim::lean_pcs`: `encode_list`, `decode_list`, `list_payload`.
- **Membership** (v5c): one frame, the list of its three claims (`W`'s, the index's, `T`'s), computed by the contract.
  The ABI is unchanged (313 B, the last byte the frame's index).
- **Recursion** (π2v9, transcript `leanvm-rec-pi2v9`): π2's circuit cannot hash π2's own claims (they depend on π2's
  commitments), so a proof uses **two frames, `i` and `i + 1`**, `i` the calldata's last byte (the one index byte kept,
  so a transaction may carry several proofs: proof A names frames 0 and 1, proof B frames 2 and 3, or any order):
  - frame `i`: `K320` of the list of π1's three claims, **computed inside π2's circuit** as one five-limb port
    (`Source::ClaimHash(0)`, replacing the three per-claim ports), which the contract reads (`Read::Frame(0)`) into the
    seed: the seed hashes `NAME ‖ IV ‖ public input ‖ payload`;
  - frame `i + 1`: `K320` of the list of π2's three claims (`W`, the setup, `Q`), packed and hashed by the contract.
  Both frames are checked (mode, scheme, exact length). **The dropped-claim fallback is kept** (it stays simple): if a
  shape's circuit does not fit with π1's three claims hashed, the compiler drops the last first as before; the dropped
  claims go, encoded by the contract, to frame `i + 1`'s list before π2's three. A circuit hashing none has one frame
  of all six (the main line, π1-rec3 at some shapes). `contract::block(inst, claims)` builds the frames,
  `contract::claims_frame` and `contract::frames` say which.
- The transcript's name changes (`leanvm-rec-pi2v8` → `leanvm-rec-pi2v9`): the seed's frame word is now the list's
  hash, one payload instead of three. The IV changes with the circuit's digest anyway.

## Gas, before and after (measured)

`gas_report` (membership), `real_gas` and `real_end_to_end` (recursion), h6, 2026-12-19. Transaction gas without the
21,000 base and the per-frame costs, as `AGENTS.md` "Numbers".

| | membership (v5c) before | **after** | recursion (128 sig.) before | **after** | 400 sig. before | **after** |
|---|---:|---:|---:|---:|---:|---:|
| calldata | 313 B | 313 B | 377 B | 377 B | 377 B | 377 B |
| frames of PCS claims | 1 · 121 B | **1 · 41 B** | 1 · 241 B | **2 · 41 B** | 241 B | **82 B** |
| PCS gas | 8,000 | **5,000** | 11,000 | **5,000** | 11,000 | **5,000** |
| execution | 16,232 | **16,089** | 21,932 | **19,416** | 22,599 | **19,712** |
| standard | 31,152 | 26,729 | 42,772 | 31,724 | 43,439 | 32,020 |
| floor (paid) | **35,776** | **27,656** | **50,552** | **34,376** | **50,552** | **34,376** |
| saving | | **−8,120 (−22.7%)** | | **−16,176 (−32.0%)** | | **−16,176** |
| contract code | 4,912 B | 4,812 B | 9,936 B | 8,624 B | 10,250 B | 8,764 B |

Both stay floor-bound: membership `64 · (313 + 41) + 5,000 = 27,656`, recursion `64 · (377 + 82) + 5,000 = 34,376`.
The recursion's execution drops by 2,516 gas: two fewer ports (119 → 94 selector pairs at 128 signatures, 128 → 98 at
400; the indicators' denominators 5,450 → 3,708), the seed hashing one payload instead of three; the contract hashes
one list instead of three claims (its `claims` phase 3,457 → 3,418). The membership contract's memory grows from 183
to 226 words (the three claims packed together). With the dropped-claim fallback at 128 signatures (`F`'s claim
encoded by the contract, `dropped_claim_end_to_end`): 641 B of calldata, 51,272 gas.

π1's own contract (not deployed): its vectors' `gas_straight` re-taken with `UPDATE_VECTOR_GAS=1` only (224,138 →
224,063 for `keccak`, 232,720 → 232,638, 238,794 → 238,738).

## π2's circuit

π1's three claims (`C1` at 27 variables at 128 signatures, `C2` at 26, `F` at 23; 28, 28, 23 at 400) are one message
of about 2,100 bytes: 16 sponge blocks, the last one twice for `K320`'s two suffixes. Keccak-f in the circuit: 127 →
**124** at 128 signatures, 129 → **126** at 400 (three fewer: the per-claim hashes each ended in a partial block).
Positions used of `2^24`: **93.3%** at 128 signatures (15,652,504; was 95.5%, 16,023,880) and **94.9%** at 400
(15,916,104; was 97.1%, 16,287,464): more room for larger shapes.

## The prover (h2, AVX2, measured)

The pipeline (trace → π1-rec4 → π2 and openings, low-memory default), h2 (8 P-cores, `taskset -c 0-7`,
`LEANVM_NUM_THREADS=8`, x86-64-v3 + GFNI + VPCLMULQDQ), under `/root/night-bench.lock`, 4 rounds interleaved with the
base `fafa930f`, each run the median of 3 warm passes; medians of the 4:

| | base `fafa930f` | listhash |
|---|---:|---:|
| π1-rec4 proof | 1.310 s | 1.311 s |
| π1's openings | 0.495 s | 0.495 s |
| π2's proof | 1.339 s | 1.331 s |
| π2's openings | 0.744 s | 0.745 s |
| total | **3.889 s** | **3.883 s** |
| peak RSS | 4.04 GB | 4.03 GB |

No regression (the circuit is 2.2% smaller; the difference is within the noise).

## Soundness

**The list's binding.** The encoding of a list is injective: a claim's first two bytes (`0x01`, `n`) fix its length
`90 + 24 n`, so the concatenation is uniquely decodable (prefix-free per claim). Two different lists, or a list and
its reordering, are two different byte strings. `K320` is a random function to 320 bits when Keccak-256 is a random
oracle (two distinct inputs per message); a frame declaring a list `L` while the contract (or π2's circuit) computes
`L' ≠ L` with the same payload is a `K320` collision: `Q² / 2^321` for `Q` hash calls, `2^-193` at `Q = 2^64`. The
adversary chooses both lists, so collisions (not second preimages) are what matter: **160 bits**, as per-claim
payloads had. Everything enshrined stays at 160 bits.

**What the contract proves.** Membership: the contract accepts iff the Rust verifier accepts and the named frame's
list is exactly `(W's claim, the index's, T's)`, in order; the block proves each claim of a valid frame's list, so the
three claims hold, as before. Order and multiplicity are fixed by the hash (a reordered, shortened or extended list
is another string). No extra assumption: the per-claim argument applied to the one list.

**The recursion.** π2's statement now includes: the five limbs of the public port `ClaimHash(0)` are `K320` of the
concatenated encodings of π1's claims as π1's verifier (recorded in π2's circuit) computes them. The contract reads
frame `i`'s payload into π2's seed and π2's public side, so an accepting π2 proof with a valid frame `i` gives
`K320(list_circuit) = payload = K320(list_block)`, the block proving each claim of `list_block`; off a `K320` collision
the lists are equal, so π1's claims (as π1's verifier leaves them) are proven. Frame `i + 1` is the membership
argument for π2's own three claims. The extraction is the one of `SPEC-REC.md` §5 with the per-claim collision event
replaced by one on the list (the in-circuit hash has the same Keccak-f[1600] as before, now on one message). The
PIOP's rounds are unchanged (the copy argument's error `(2N + 2J + 1)/2^192` has fewer ports `J`): π2 stays at
**148.2 bits** as `Q/ε`, the recursion at π1-rec4's **139.61**.

**Two frames a proof.** The contract checks both frames' mode, scheme and exact length; frame `i`'s payload is read
only through the seed (no check of its own is needed: a wrong list changes the seed, hence every challenge, and π2's
public side). Frames may be shared between proofs of one transaction (each proof's contract checks the content it
needs); a frame index naming a non-PCS frame, a frame cut, extended or zeroed, the frames swapped, a claim moved from
one frame to the other, or one frame alone are rejected (tests below).

**Zero knowledge (membership)**: unchanged. The three claims were already public (the frame's payloads are their
hashes; the block sees the claims); one hash of their concatenation reveals no more than three hashes.

## Tests

- `crates/pcs_claim/tests/evm_lean_packing.rs`: the list packed as `encode_list` and hashed once; reordered, missing,
  extra (repeated, foreign) and changed claims rejected; the frame cut, zeroed and cut, extended, or a payload a claim
  (the old format) rejected; claims in two frames (swapped, a claim moved, one frame, the second missing, named past
  another frame).
- `crates/membership/evm` (`v5z.rs`, `adversarial.rs`): the contract = the Rust verifier (unchanged tests), the
  declared-claims tests with a claim more, a payload a claim and the list split over two frames, the exact frame length
  `1 + 40`, two proofs a transaction, the bytecode pin re-taken.
- `crates/leanvm/rec/tests/pi2_real.rs` (`real_end_to_end`, `frame_and_calldata_attacks`): the frames swapped, π1's
  frame alone, one frame of all six, claims swapped within and across the lists, the lists split elsewhere, every
  claim's fields changed, each raw frame's payload bits, cuts, zeroed tails and appended bytes, a payload a claim in
  the second frame, a non-PCS frame before, two proofs' frames in either order, mode-1 frames; the pins (π2's stream,
  roots, openings, bytecode, gas) re-taken. `dropped_claim_end_to_end` passes with the fallback. `circuit.rs`,
  `circuit_audit.rs`, `review_recursion.rs` check the circuit's payload against `K320` of the claims' list.

## For the Lean (not edited here)

What moves, for the agents who port `formal/` later:
- `Evm5`: the contract's claims check is one `K320` of the three claims' concatenation against the frame's one
  payload, and the frame's length `1 + 40` (the model `pcsOpen` of a declared claim becomes a declared list). The
  check `graph5_lean_is_current` was already ignored (leanPCS); the recorded graph itself is unchanged (the check is
  emitted by `evm_link`, not recorded).
- The recursion: π2's circuit has one `ClaimHash` port over the list (`formal/RecCircuit`'s compiler hashes each
  claim); `Read::Frame(0)` once; the transcript name `leanvm-rec-pi2v9`; `RecCompose`'s collision adversary is on the
  list's hash. `keccak_statement_data8_is_current` (`Data8.lean`) is stale and marked so (ignored, as before);
  `lean_pi2_prover`'s vectors (an ignored writer) carry the new name.

## The EIP (for the user's later update)

The draft's per-claim payloads become one payload a frame, `K320` of the concatenated claims; `pcs_gas` becomes a flat
5,000 a transaction with PCS claims; a frame's `data` is exactly `PCS_SCHEME ‖ 40 bytes`. The block parses each list
by the claims' lengths.
