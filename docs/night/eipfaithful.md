<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The prototype on the EIP draft's proof-frame model (`eipfaithful`, 2026-12-19)

The EIP draft (`eip-draft_leanPCS.md`) replaces the frame of PCS claims (a dependency
frame whose payload a contract checks with `FRAMEDATALOAD`) by **one leanPCS proof frame a STARK**: the frame names
the protocol verifier `LEANPCS_VERIFIER`, which runs the PIOP contract in EIP-8141's pure context and accepts iff the
contract returns the frame's 40-byte **statement**, `pcs_statement` of the claims, which the block proves. This note
says what the prototype does, the gas before and after, the soundness and zero-knowledge argument of the change, and
where the prototype still differs from the draft: §1–§6 the shared core and membership (v5d), §7 the recursion
(π2v10). This is the current model; the frame of PCS claims it replaced (`fscan.md`, `listhash.md`) is history.

## 1. What changed

**Claims** (`crates/pcs_claim`, `evm_link::wire`): already the draft's. `PCS_claim = version ‖ n ‖ root (40) ‖ ood (24)
‖ point ‖ value`, `90 + 24 n` bytes; an element `a + bX + cX²` as the low 24 bytes, big-endian, of `a | b << 64 |
c << 128`, i.e. `c ‖ b ‖ a`; the out-of-domain point's coordinate `j` the last 24 bytes of `keccak256("leanPCS-ood" ‖
version ‖ n ‖ root ‖ j)`. Both are `lean_pcs_verifier`'s (`element_bytes`, `ood_point`, `PcsClaim::encode`), which
we call: no conversion is needed, leanVM's claim bytes are the draft's (its transcript, `claim_seed`, absorbs the same
bytes). `tests/eip_vectors.rs` reproduces **every vector of the draft's Test Cases**: the SHAKE256-320 leaves `left`,
`right` and `root`, `z_0`, `h40("leanPCS-claim", c_0)` and `c_1`, `pcs_statement` in both orders and its five `K`
words, and the claims at `n = 7, 24, 32`. One difference of scope: the draft's well-formedness is `1 ≤ n ≤ 32`;
leanPCS's verifier (`decode`) also asks `n` in its tables (`16..=32`). `evm_link::wire::well_formed` is the draft's.

**The statement** (`evm_link::wire`): `h40(tag, x) = keccak256(tag32 ‖ x ‖ 0x00) ‖ keccak256(tag32 ‖ x ‖ 0x01)[:8]` (`tag32` the tag then zeros to 32 bytes, since 2026-12-22),
`claim_hash(c) = h40("leanPCS-claim", c)`, `pcs_statement(claims) = h40("leanPCS-statement", claim_hash(c_1) ‖ … ‖
claim_hash(c_k))`, `1 ≤ k ≤ MAX_PCS_CLAIMS_PER_STATEMENT = 16` (one named constant in `evm_link::wire`, provisional:
leanVM has not measured it; 256 until 2026-12-21); `pcs_claim::lean_pcs::{PcsClaim::hash, pcs_statement,
block_proves}`.

**In contracts** (`evm_link::Item::Statement`, `StatementSpec`, `Ending::Statement`; `front::Source::statement`): the
code packs each claim from output words after its tag (the header word `"leanPCS-claim" ‖ 0x01 ‖ n`, then root,
answer, point, value), hashes it twice into its slot of the hash list (after `given` claim hashes copied from
calldata, for a recursion's inner claims hashed in its circuit), then hashes the list after `"leanPCS-statement"` and
returns the 40 bytes. `tests/evm_statement.rs`: the contract's statement is the Rust `pcs_statement` (one to six claims,
`n` from 1 to 32, given hashes first or alone).

**The proof frame and `LEANPCS_VERIFIER`** (`evm_link::frame`, `evm_link::machine`):
- `frame::proof_frame(key, msg, statement, transcript)`: `data = k ‖ m ‖ key ‖ msg ‖ statement (40) ‖ transcript`;
  `frame::proof_start` is the draft's (`k` of 20, 52 or 60, `32 ≤ m ≤ 64`, a nonzero key, room for the statement);
  `frame::statement(data)` the dependency `(LEANPCS_SCHEME, statement, PCS_VK_HASH)`, read without running the EVM
  (`frame::dependency_record` its 104-byte record).
- `Chain::leanpcs_verifier(data, gas)`: `proof_start`; `piop = data[2..22]`, not a precompile, not the verifier, not
  empty or delegated code; `COLD_ACCOUNT_ACCESS` (2,600) charged; the PIOP run in the **pure context**
  (`Chain::execute_pure`: `ADDRESS`–`CALLER`, `GASPRICE`–`EXTCODECOPY`, `EXTCODEHASH`, `BLOCKHASH`–`SLOTNUM`, `SLOAD`,
  `TLOAD`, `APPROVE`, `TXPARAM`–`HASCLAIM`, every call, `SSTORE`, `TSTORE`, logs, creations and `SELFDESTRUCT` halt) on
  `claim ‖ transcript` with exactly the rest of the gas; accepted iff it succeeds and returns exactly the statement.
  `Chain::proof_frame_execution(data)` is the frame's `limits.execution` a sender sets: `2,600` + the PIOP's gas.
- The block: `frame::block_proves(statement, claims, verify)` (`1 ≤ k ≤ 16`, each well-formed with a successful
  `pcs_verify`, `pcs_statement(claims) = statement`); `pcs_claim::lean_pcs::block_proves` with `lean_pcs_verifier`.
- **Gas** (`frame::proof_frame_gas`): EIP-8141's tokens of a proof frame (the claim at 4 tokens a nonzero byte and 1
  a zero byte, the proof at 4 tokens a byte whatever its value: a proof is elided from the signature hash) at 4 gas a
  token, plus the execution, plus `PCS_GAS = 5,000` (EIP-8288's `dependency_proof_gas`); the floor `64 · len(data)
  + 5,000` (EIP-7976); the larger paid. Per-transaction and per-frame costs left out, as before.

**Membership v5d** (`crates/membership/{quotient,evm}`): v5c's protocol in a proof frame.
- `key = piop ‖ bytes(12)` (the contract's 20-byte address, then an empty `piop_key`, 12 zero bytes: `k = 32`, as the
  draft now has it; the circuit's commitment is in the code; `quotient::statement::KEY_BYTES`, one constant), `msg = y
  ‖ root` (64 bytes, the membership statement: what a consumer tests with `HASCLAIM(LEANPCS_VERIFIER, p, 98)`, the
  transcript carrying the rest), so the resolved claim is `0x20 ‖ 0x40 ‖ piop ‖ bytes(12) ‖ y ‖ root` (98 bytes).
- The contract's input is `claim ‖ transcript` (346 bytes: the claim, `W`'s and `T`'s roots, seven scalars). Its entry
  reverts on another length, on value, or on lengths other than `32, 64` (`k = 52, m = 44` has the same total length);
  then the transcript's seed absorbs `"membership-v5d" ‖ index root ‖ index ood ‖ claim` (the whole resolved claim,
  both lengths included, before any challenge: the draft's Security Considerations); it returns `pcs_statement` of
  its three claims (`W`'s, the index's, `T`'s).
- **Pure context**: no storage. The circuit's commitment (64 bytes) is two constants of the code, so one contract a
  circuit commitment; `setIndexCommitment`, the owner and the constructor's arguments are **removed** (changing the
  circuit means deploying a new PIOP contract, a new `piop_id`, which is what the draft's pure context asks).
- `quotient::statement::Statement` carries `piop` (`Statement::resolved_claim`, `Statement::msg`,
  `Secret::statement_for`): the prover and the Rust verifier absorb the same claim (`v5z::verifier::label`).

**Removed** (membership): its frame-of-claims checks (`FRAMEPARAM`/`FRAMEDATALOAD`, the frame-index byte, the frame's
length check), the storage slots, `setIndexCommitment`. π2 and π1's test contract moved off the frame of claims too
(§7), so no contract uses `evm_link`'s frame-of-claims machinery (`Item::DeclaredLeanClaims`, `declared_lean_claims`,
`pcs_frame_check`, `machine::PcsFrame`'s lists, `FRAMEDATALOAD`) any more; only its own tests did, and it was removed
on 2026-12-21.

## 2. Gas, before and after (measured, membership)

`gas_report` on an AMD EPYC 9575F (Zen 5, AVX-512), 2026-12-19 (one proof frame; without the per-transaction and per-frame costs):

| | v5c, frame of claims (listhash) | **v5d, proof frame** |
|---|---:|---:|
| bytes | calldata 313 + frame 41 = 354 | **386** = claim 98 (lengths 2, key 32, msg 64) + statement 40 + transcript 248 |
| PIOP execution | 16,089 (two cold `SLOAD`s 4,200, frame checks) | **12,077** (pure: constants, no frame reads; 6 + 2 hashes for the statement) |
| frame execution (`limits.execution`) | — | 14,677 (`COLD_ACCOUNT_ACCESS` 2,600 + PIOP) |
| PCS gas | 5,000 | 5,000 |
| standard | 26,729 | 25,469 |
| **floor (paid)** | **27,656** | **29,704** = 64 · 386 + 5,000 |
| contract code | 4,812 B | 4,995 B |

+2,048 gas: the 32-byte key (the PIOP's address and 12 zero bytes, which the draft's claim carries and the old frame
did not) at 64 a byte (with `k = 20`: 374 B, 28,936); the statement's 40 bytes replace the old frame's 41. The draft's "Why `PCS_GAS` is 5000" counts those 40 bytes
inside `PCS_GAS`'s half; we charge them as frame data too (the draft's formula, as written, has both).

## 3. Soundness and zero knowledge

**What the frame proves.** Accepted, the frame says: the PIOP contract at `piop`, on `claim ‖ transcript`, returns
`S`, and the block proves `S = pcs_statement(L)` for a list `L` of claims that hold. The contract returns
`pcs_statement(L')`, `L'` the three claims the Rust verifier leaves on `(y, root, piop, transcript)` (the contract =
the Rust verifier: tests). So `pcs_statement(L) = pcs_statement(L')`. If `L ≠ L'`: either the two hash lists differ
(different lengths, or a position where `claim_hash` differs) and the outer `h40` collides on two distinct strings
(the lists are concatenations of 40-byte hashes, so distinct lists of hashes are distinct strings), or the lists are
equal and some `claim_hash(c) = claim_hash(c')` with `c ≠ c'`. `h40` is 320 bits from two Keccak-256 calls on
distinct inputs; in the random-oracle model a collision among `Q` queries has probability `≤ Q² / 2^321`; the tags
make the two uses disjoint (`"leanPCS-claim"` and `"leanPCS-statement"` differ at byte 8, so no input of one is an
input of the other). So off a `2^-193` event at `Q = 2^64` (**160 bits**, the enshrined target), `L = L'` and v5c's
three claims hold: v5c's knowledge soundness applies unchanged, **about 126 bits as `Q/ε`** (its rounds are the same;
the label is longer, which a random-oracle argument does not see).

**Binding the claim.** The label absorbs `k, m, piop, y, root` before the first challenge, so a transcript is tied to
its statement and its contract: replaying it with another `msg` or key changes every challenge (the attack tests
check every byte). The entry pins `k = 32, m = 64`, so the 98 bytes parse one way only (`k = 52, m = 44`, the same
length, reverts). The entry also requires the key's `piop_key` empty (its 12 bytes after the address zero; the Rust
verifier rejects the same, `VerifyError::Key`): the contract has one `piop_id`, `piop ‖ bytes(12)`. A consumer must test `HASCLAIM(LEANPCS_VERIFIER, …)`, never the PIOP contract's claim (the draft's
first Security Consideration), and must put its own context in what it checks: the membership `msg` is only `y ‖
root` (as the old calldata was), so anyone can copy a pending frame into another transaction (the draft's second
Security Consideration; an application binds its action through its own `y`, or through an echo-PIOP).

**Pure context.** The contract reads only its input and its code (no `SLOAD`, no call; the walk in `adversarial.rs`
panics on any other instruction). Its result does not depend on its gas (straight-line code, no `GAS`): with enough
gas it returns the statement, with one gas less it halts (`the_frame_proves_the_statement`).

**Zero knowledge** is unchanged: the claim's bytes (key, statement) are public, the masks' key still derives from
the seed, the label and the cells (`Randomness::derive`), and the three claims are what the old frame's payload
hashed. The statement `pcs_statement` is a hash of the claims, which the block sees anyway.

## 4. Tests

- `pcs_claim/tests/eip_vectors.rs` (every draft vector; the element order), `tests/evm_statement.rs` (the contract's
  statement, the verifier: exact gas, every statement byte, cut frame, no code, a precompile, a delegation, `SLOAD`
  halting; the block: openings verified, another order, a false claim, one claim missing, none).
- `crates/evm_link`: `frame::tests` (`proof_start`, the gas's token counts).
- `crates/membership/evm` (`v5z_tests.rs`): the claims contract = the Rust verifier on every input byte flipped (bits 0
  and 7; every bit in `every_input_bit_is_the_verifiers`); the honest frame accepted with exactly its gas, its
  statement proven by the three real openings (`lean_pcs_verifier`); attacks: every statement byte, the lengths, the
  key, every `msg` and transcript byte (bits 0, 7) rejected with the honest statement, and with their own statement
  accepted exactly when the Rust verifier accepts, while the honest openings prove none of those claims (the block
  rejects); degenerate proofs; deployment and size; bytecode pins. `adversarial.rs`: random and bit-flipped inputs
  at every size, the claim's lengths, the walk's hashes (three claims of `13 + 90 + 24 n + 1` bytes twice, the
  statement's `17 + 120 + 1` twice) and revm's gas = the walk's.
- `quotient`: `proofs_are_pinned` re-taken (the label changed).

## 5. Where the prototype still differs from the draft

- **EIP-8141's `k`**: the linked EIP-8141 asks `32 ≤ k ≤ 64`; the draft (and we) take `k ∈ {20, 52, 60}` (an
  unpadded address), as the draft says it assumes.
- **`STATICCALL` to a stateless precompile** is allowed in the pure context; the mock halts every `STATICCALL` (no
  PIOP here calls a precompile). `is_precompile` is approximated by the addresses `0x01..=0x11`.
- **Not modelled**: `HASCLAIM`, `resolve_claim`'s signing-hash substitution (our `msg` is 64 explicit bytes, never
  substituted), the wrappers, `DEPS_HASH`, the mempool rules, per-transaction and per-frame costs.
- **The membership contract checks `CALLVALUE`** (always zero in the pure context; harmless).
- **π1's own contract** (the main line, not deployed, `crates/leanvm/univariate`) is called directly, not as a proof
  frame's PIOP: it returns `pcs_statement` of its three claims, but its fixed transcript hashes the public input, not
  a resolved claim (§7).

## 6. For the Lean (not edited here)

`formal/Evm5` states v5c with its claims declared in a frame and the commitment in storage. v5d changes: the label
(`"membership-v5d"`, the resolved claim instead of `y ‖ root`), the input offsets (`+22`), the commitment as code
constants, and the ending (`pcs_statement` returned, compared by the verifier; the block's `pcsOpen` becomes "the
statement is `pcs_statement` of true claims", with `h40`'s collision resistance in the model). `graph5_lean_is_current`
is ignored (`lean5.rs` still renders the graph in `Evm5`'s form); `v5z_statement_vectors` writes v5d's streams.

## 7. The recursion: π2v10

π2 is the PIOP contract of a leanPCS proof frame. π1 is unchanged (its PIOP, proof, commitments and claims).

**The frame.** `key = piop ‖ bytes(12)` (π2's contract's 20-byte address, then an empty `piop_key`, 12 zero bytes,
`k = 32`, as the draft now has it: the setup's commitment and the IV are constants of the code;
`pi2::verifier::KEY_BYTES`, one constant), `msg` = π1's public input (32 bytes): the resolved claim `0x20 ‖ 0x20 ‖
piop ‖ bytes(12) ‖ public input` (66 bytes, `verifier::resolved_claim`). The
contract's input is `claim ‖ transcript`; its entry reverts on another length, on value, on lengths other than
`32, 32`, or on a nonempty `piop_key` (the key's 12 bytes after the address not all zero; the Rust verifier rejects the
same, `RecClaim`). The transcript (464 B at 128 and 400 signatures): **π1's three claim hashes** `h40("leanPCS-claim", c_i)`
(120 B), then π2v9's stream (`W`'s and `Q`'s commitments, the 8 fold values, `σ(t)`). It returns the statement
(`Ending::Statement`, the three hashes `given` from calldata, then π2's three claims packed and hashed).

**The circuit.** π2's circuit hashes each of π1's three claims on its own, the tag first (`Sponge::k320` of
`"leanPCS-claim" ‖ claim`: 751, 727 and 655 bytes at 128 signatures, 6 + 6 + 5 blocks, 20 Keccak-f), into three
five-limb ports `ClaimHash(0..3)` (π2v9: one port, `K320` of the list). Positions used of `2^24`: **95.5%** at 128
signatures (16,024,504; π2v9 93.3%) and **97.1%** at 400 (16,288,088; π2v9 94.9%): three more Keccak-f than π2v9's
list (each claim's hash ends in a partial block), π2v8's count.

**The transcript** `leanvm-rec-pi2v10` (IV tag `leanvm-rec-iv-v4`): seed `keccak256(NAME ‖ IV ‖ resolved claim)`, so
the claim (both lengths, the key, π1's public input, which π2's statement port reads) is absorbed before any
challenge; the claim hashes are the stream's first reads (`Read::Hash`, five big-endian words each), absorbed with the
first challenge. `verifier::statement` is the Rust side: `pcs_statement` of the stream's hashes, then of the claims the
contract encodes (π1's the circuit does not hash, then π2's three).

**Gas** (`real_end_to_end`, `real_gas`, Intel Xeon 6787P, 2026-12-19; one proof frame, without per-transaction and per-frame costs):

| | π2v9 (listhash: two frames of claims) | **π2v10 (one proof frame)** |
|---|---:|---:|
| bytes | 377 calldata + 82 frames = 459 | **570** frame data (claim 66, statement 40, transcript 464) |
| execution | 19,416 | PIOP **21,716**; `limits.execution` 24,316 (+ `COLD_ACCOUNT_ACCESS`) |
| PCS gas | 5,000 | 5,000 (`PCS_GAS`) |
| standard | 31,724 | 38,064 |
| floor (paid) | **34,376** | **41,480** = 64 · 570 + 5,000 |
| at 400 signatures | 34,376 | **41,480** (PIOP 22,384, standard 38,732) |
| contract code | 8,624 B | 9,700 B (10,017 at 400, measuring builds 9,702 / 10,017) |

+7,104 gas, all of it bytes (+111 B at the floor): the transcript's 120 B of claim hashes (the draft's statement must
hash π1's claims, which only the circuit computes), the claim's 66 B instead of the public input's 32 and the index
byte, the statement's 40 B, less the two frames' 82 B. (With a 20-byte key, `k = 20`, it was 558 B and 40,712.) The
PIOP's +2,300 execution (the claims packed and hashed with
their tags, the statement hashed) stays under the floor. With the dropped-claim fallback (`F`'s claim encoded by the
contract): 794 B, **55,816** (PIOP 22,219).

**Soundness.** The contract returns `S = h40("leanPCS-statement", H_1 ‖ H_2 ‖ H_3 ‖ h(c_4) ‖ h(c_5) ‖ h(c_6))`, `H_i`
the transcript's hashes, `c_4..c_6` π2's claims (`h = h40("leanPCS-claim", ·)`); `LEANPCS_VERIFIER` accepts iff the
frame's statement is `S`, and the block proves `S = pcs_statement(L)` for a list `L` of claims that hold. Off an `h40`
collision (both hashes are `K320`-shaped, 320 bits: `Q² / 2^321`, **160 bits** as collisions), `L = (c'_1, c'_2,
c'_3, c_4, c_5, c_6)` with `h(c'_i) = H_i`: π2's three claims hold, so (π2's knowledge soundness, unchanged: its
rounds are π2v9's, the copy argument's `(2N + 2J + 1)/2^192` with two more ports) π2's circuit is satisfied with the
public ports `ClaimHash(i) = H_i`, i.e. `H_i = h(c_i)` for π1's claims `c_i` as π1's verifier (recorded in the
circuit) leaves them on the statement port's public input; off a second collision `c'_i = c_i`, so π1's claims hold
and π1 is sound. The `H_i` and the public input are bound before the first challenge (the seed hashes the claim; the
hashes are read before `α`), as π2v9's frame word was. **π2 stays at 148.2 bits** as `Q/ε`, the recursion at
π1-rec4's **139.61**. The order is the draft's: a reordered, shortened or extended list is another statement. The
contract is pure (no storage: the setup's root and answer are code constants), its result independent of its gas.
The key is absorbed, not compared with `ADDRESS` (the verifier selected the code by it; another address with the same
code is another `piop_id`). `msg` is explicit, so the frame binds no transaction: what a consumer authorizes must be in
π1's public input (the draft's "An explicit message is not tied to its transaction").

**Tests.** `pi2.rs` (synthetic circuits): contract = Rust verifier word for word (parity), the statement of the
honest proof, every byte of the resolved claim and calldata cut or extended rejected. `pi2_real.rs`
(`real_end_to_end` at 128 and 400, `dropped_claim_end_to_end`): the transcript's hashes are the vector's claims';
the contract's statement = the Rust verifier's = `pcs_statement` of the six claims the openings prove (π2's three
verified by `lean_pcs_verifier`, `evm_link::frame::block_proves`; one changed fails); `LEANPCS_VERIFIER` accepts the
frame with exactly its `limits.execution`, not one less; claims swapped, changed (value, point, answer, root bytes),
missing or appended give another statement; every calldata byte flipped at bits 0 and 7 gives no honest statement;
the frame's 40 statement bytes, cuts, claim lengths (52/32, 20/33, 20/64, 60/32), a zero key and another PIOP address
rejected. `circuit.rs`: each claim hash flipped, untagged (π2v9's `K320` of the claim) or two swapped fail the
circuit's public side; `circuit_audit.rs` (`audit_rec4_128`): the hashes are `h40` of independent encodings on real,
flipped and random streams; `review_recursion.rs` (`false_statements_end_to_end`): every false statement leaves a false
claim on `Q`, a changed claim hash included. Pins re-taken (π2's stream, roots, openings, bytecode, gas).

**Prover** (Intel Core Ultra 7 265, AVX2, 8 P-cores, `taskset -c 0-7`, x86-64-v3 + GFNI + VPCLMULQDQ; the pipeline trace → π1-rec4 → π2
and openings, low-memory default; 4 rounds interleaved with π2v9's binary, each the median of 3 warm passes; medians
of the 4):

| | π2v9 | π2v10 |
|---|---:|---:|
| π1-rec4 proof | 1.308 s | 1.310 s |
| π1's openings | 0.495 s | 0.496 s |
| π2's proof | 1.332 s | 1.342 s |
| π2's openings | 0.745 s | 0.750 s |
| total | **3.882 s** | **3.899 s** (+0.4%) |
| peak RSS | 4.03 GB | 4.04 GB |

The 2.4% more positions (three more Keccak-f in π2's circuit) cost about 10 ms in π2's proof; no other change.

**π1's own contract** (`crates/leanvm/univariate`, not deployed, built to test it against its Rust verifier) moved off
the frame of PCS claims too: its calldata is the public input and the stream (no frame index), and it returns
`pcs_statement` of its three claims (`Ending::Statement`, nothing given). It is not a proof frame's PIOP: π1's
transcript (fixed) hashes the public input alone, not a resolved claim. Its vectors' `gas_straight` re-taken with
`UPDATE_VECTOR_GAS=1` (224,063 → 224,116 for `keccak`, 232,638 → 232,700, 238,738 → 238,798). `leanvm_statement`'s
codegen has no frame code left (`Entry::frame`, `Ending::Claims`, the frame words in the seed removed;
`KeccakChannel::frame` removed). With it, the frame-of-claims machinery in `evm_link` has no contract left, only its
own tests (`pcs_claim/tests/evm_lean_packing.rs`) and the machine's `call` signatures (all removed on 2026-12-21).

**For the Lean** (not edited): `RecCircuit`'s compiler hashes each claim with the tag into its own port;
`Read::Frame` becomes `Read::Hash` (in the stream); the seed hashes `"leanvm-rec-pi2v10" ‖ IV ‖ resolved claim`;
`RecCompose`'s collision adversary is on `h40` (claims and statement). `Data8.lean` and `lean_pi2_prover`'s vectors
(now with a `CLAIM` line) are stale (ignored checks, noted in the tests).
