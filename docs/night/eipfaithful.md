<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The prototype on the EIP draft's proof-frame model (`eipfaithful`, 2026-12-19)

The EIP draft (`eip-draft_leanPCS.md`, the user's current version) replaces the frame of PCS claims (a dependency
frame whose payload a contract checks with `FRAMEDATALOAD`) by **one leanPCS proof frame a STARK**: the frame names
the protocol verifier `LEANPCS_VERIFIER`, which runs the PIOP contract in EIP-8141's pure context and accepts iff the
contract returns the frame's 40-byte **statement**, `pcs_statement` of the claims, which the block proves. This note
says what the prototype now does, the gas before and after, the soundness and zero-knowledge argument of the
change, and where the prototype still differs from the draft. Scope here: the shared core and membership; the
recursion's π2 (π2v10) is the agent `eiprec`'s.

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

**The statement** (`evm_link::wire`): `h40(tag, x) = keccak256(tag ‖ x ‖ 0x00) ‖ keccak256(tag ‖ x ‖ 0x01)[:8]`,
`claim_hash(c) = h40("leanPCS-claim", c)`, `pcs_statement(claims) = h40("leanPCS-statement", claim_hash(c_1) ‖ … ‖
claim_hash(c_k))`, `1 ≤ k ≤ 256`; `pcs_claim::lean_pcs::{PcsClaim::hash, pcs_statement, block_proves}`.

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
- The block: `frame::block_proves(statement, claims, verify)` (`1 ≤ k ≤ 256`, each well-formed with a successful
  `pcs_verify`, `pcs_statement(claims) = statement`); `pcs_claim::lean_pcs::block_proves` with `lean_pcs_verifier`.
- **Gas** (`frame::proof_frame_gas`): EIP-8141's tokens of a proof frame (the claim at 4 tokens a nonzero byte and 1
  a zero byte, the proof at 4 tokens a byte whatever its value: a proof is elided from the signature hash) at 4 gas a
  token, plus the execution, plus `PCS_GAS = 5,000` (EIP-8288's `dependency_proof_gas`); the floor `64 · len(data)
  + 5,000` (EIP-7976); the larger paid. Per-transaction and per-frame costs left out, as before.

**Membership v5d** (`crates/membership/{quotient,evm}`): v5c's protocol in a proof frame.
- `key = piop` (the contract's 20-byte address; `piop_key` empty: the circuit's commitment is in the code), `msg = y ‖
  root` (64 bytes, the membership statement: what a consumer tests with `HASCLAIM(LEANPCS_VERIFIER, p, 86)`, the
  transcript carrying the rest), so the resolved claim is `0x14 ‖ 0x40 ‖ piop ‖ y ‖ root` (86 bytes).
- The contract's input is `claim ‖ transcript` (334 bytes: the claim, `W`'s and `T`'s roots, seven scalars). Its entry
  reverts on another length, on value, or on lengths other than `20, 64` (`k = 52, m = 32` has the same total length);
  then the transcript's seed absorbs `"membership-v5d" ‖ index root ‖ index ood ‖ claim` (the whole resolved claim,
  both lengths included, before any challenge: the draft's Security Considerations); it returns `pcs_statement` of
  its three claims (`W`'s, the index's, `T`'s).
- **Pure context**: no storage. The circuit's commitment (64 bytes) is two constants of the code, so one contract a
  circuit commitment; `setIndexCommitment`, the owner and the constructor's arguments are **removed** (changing the
  circuit means deploying a new PIOP contract, a new `piop_id`, which is what the draft's pure context asks).
- `quotient::statement::Statement` carries `piop` (`Statement::resolved_claim`, `Statement::msg`,
  `Secret::statement_for`): the prover and the Rust verifier absorb the same claim (`v5z::verifier::label`).

**Removed** (membership): its frame-of-claims checks (`FRAMEPARAM`/`FRAMEDATALOAD`, the frame-index byte, the frame's
length check), the storage slots, `setIndexCommitment`. **Kept for now** in `evm_link` (the old frame-of-claims
machinery, `Item::DeclaredLeanClaims`, `declared_lean_claims`, `pcs_frame_check`, `machine::PcsFrame`,
`FRAMEDATALOAD`): π1's test contract (`crates/leanvm/univariate`, `crates/leanvm/statement`) and π2 (until `eiprec`
lands) still use it; the last user to move removes it.

## 2. Gas, before and after (measured, membership)

`gas_report` on h5, 2026-12-19 (one proof frame; without the per-transaction and per-frame costs):

| | v5c, frame of claims (listhash) | **v5d, proof frame** |
|---|---:|---:|
| bytes | calldata 313 + frame 41 = 354 | **374** = claim 86 (lengths 2, key 20, msg 64) + statement 40 + transcript 248 |
| PIOP execution | 16,089 (two cold `SLOAD`s 4,200, frame checks) | **12,055** (pure: constants, no frame reads; 6 + 2 hashes for the statement) |
| frame execution (`limits.execution`) | — | 14,655 (`COLD_ACCOUNT_ACCESS` 2,600 + PIOP) |
| PCS gas | 5,000 | 5,000 |
| standard | 26,729 | 25,399 |
| **floor (paid)** | **27,656** | **28,936** = 64 · 374 + 5,000 |
| contract code | 4,812 B | 4,981 B (1,129,207 gas to deploy, no arguments) |

+1,280 gas: the 20-byte key (the PIOP's address, which the draft's claim carries and the old frame did not) at 64 a
byte; the statement's 40 bytes replace the old frame's 41. The draft's "Why `PCS_GAS` is 5000" counts those 40 bytes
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
check every byte). The entry pins `k = 20, m = 64`, so the 86 bytes parse one way only (`k = 52, m = 32`, the same
length, reverts). A consumer must test `HASCLAIM(LEANPCS_VERIFIER, …)`, never the PIOP contract's claim (the draft's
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
- **π1's own contract** (the main line, not deployed, `crates/leanvm/univariate`) still declares its claims in a
  frame of PCS claims and is called directly; the recursion's π2 moves in π2v10 (`eiprec`).

## 6. For the Lean (not edited here)

`formal/Evm5` states v5c with its claims declared in a frame and the commitment in storage. v5d changes: the label
(`"membership-v5d"`, the resolved claim instead of `y ‖ root`), the input offsets (`+22`), the commitment as code
constants, and the ending (`pcs_statement` returned, compared by the verifier; the block's `pcsOpen` becomes "the
statement is `pcs_statement` of true claims", with `h40`'s collision resistance in the model). `graph5_lean_is_current`
is ignored (`lean5.rs` still renders the graph in `Evm5`'s form); `v5z_statement_vectors` writes v5d's streams.
