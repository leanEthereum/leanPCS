<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The leanPCS proof frame

How both lines meet the EIP draft (`eip-draft_leanPCS.md`): one leanPCS proof frame a proof. The frame names the
protocol verifier `LEANPCS_VERIFIER`, which runs the frame's PIOP contract in EIP-8141's pure context and accepts iff
the contract returns the frame's 40-byte **statement**; the block proves the statement from the openings. Code:
`evm_link::{wire, frame, machine}`, `pcs_claim::lean_pcs`. The PCS claim itself: [`pcs.md`](pcs.md).

## 1. The statement

- `h40(tag, x) = SHAKE256(tag32 ‖ x)[:40]`, `tag32` the tag then zeros to one 32-byte word (so `x` starts on a word,
  in the EVM and in leanVM's Keccak-f): SHAKE256-320, leanPCS's tree hash, one sponge call. 320 bits.
- `claim_hash(c) = h40("leanPCS-claim", c)`;
  `pcs_statement(c_1, …, c_k) = h40("leanPCS-statement", claim_hash(c_1) ‖ … ‖ claim_hash(c_k) ‖ k)`, the count `k`
  one byte (so the input, `33 + 40k` bytes, is odd), `1 ≤ k ≤ MAX_PCS_CLAIMS_PER_STATEMENT = 16` (one named
  constant, `evm_link::wire`; provisional, set by leanVM's aggregation: a node verifies at most 16 raw openings).
- Rust: `pcs_claim::lean_pcs::{PcsClaim::hash, pcs_statement, block_proves}`; `evm_link::wire::well_formed` is the
  draft's `1 ≤ n ≤ 32` (leanPCS's own `decode` also asks `n` in its tables, `16..=32`).
- **In contracts** (`evm_link::Item::Statement`, `Ending::Statement`): each claim packed from output words, its
  header `VERSION ‖ n` the low 2 bytes of a word and then root, answer, point, value (a 40-byte root as two words, its
  first 32 bytes and a word whose top 8 bytes are its last 8); hashed by the SHAKE256 sponge on EIP-8563's
  `KECCAKF1600` (`evm_link::sponge::Sponge`: `tag32("leanPCS-claim")` absorbed as a constant, then the packed claim
  read from memory, into one 200-byte state placed at the claim's slot of the hash list, so its first 40 bytes are the
  hash; the padding a constant, no capacity byte written), after `given` hashes copied from calldata (π1's claims,
  hashed in π2's circuit); the list hashed after `tag32("leanPCS-statement")`, likewise a constant, then the count, a
  constant of the contract folded into the padding's (`Sponge::finish_with_const`), the state's first 40 bytes
  returned. `pcs_claim/tests/evm_statement.rs`: the contract's statement is the Rust `pcs_statement` and
  SHAKE256-320 of `tag32 ‖ hashes ‖ k` (one to sixteen claims, `n` from 1 to 32, given hashes first or alone);
  `pcs_claim/tests/eip_vectors.rs` reproduces every vector of the draft's Test Cases.

## 2. The frame and `LEANPCS_VERIFIER`

- `frame::proof_frame(key, msg, statement, transcript)`: `data = k ‖ m ‖ key ‖ msg ‖ statement (40) ‖ transcript`;
  `frame::proof_start` is the draft's (`k ∈ {32, 52, 60}`, `32 ≤ m ≤ 64`, a nonzero key, room for the statement).
  Both lines use `key = piop ‖ bytes(12)` (the PIOP contract's 20-byte address, then an empty `piop_key`: `k = 32`).
  The **resolved claim** is `k ‖ m ‖ key ‖ msg`; `frame::statement(data)` the dependency
  `(LEANPCS_SCHEME, statement, PCS_VK_HASH)`, read without running the EVM.
- `Chain::leanpcs_verifier(data, gas)` (`evm_link::machine`, feature `machine`: revm with `FIELD_MUL` at 10 gas and
  EIP-8563's `KECCAKF1600` at 60 gas and the memory's expansion):
  `proof_start`; `piop = data[2..22]`, not a precompile, not the verifier, not empty or delegated code;
  `COLD_ACCOUNT_ACCESS` (2,600) charged; the PIOP run in the **pure context** (`Chain::execute_pure`: every
  environment, storage, transient-storage, call, log, creation and `SELFDESTRUCT` opcode halts) on
  `claim ‖ transcript` with exactly the rest of the gas; accepted iff it succeeds and returns exactly the statement.
  `Chain::proof_frame_execution(data)` is the frame's `limits.execution`: 2,600 plus the PIOP's gas.
- The block: `frame::block_proves(statement, claims, verify)`: `1 ≤ k ≤ 16`, each claim well-formed with a successful
  `pcs_verify`, `pcs_statement(claims) = statement`. With `lean_pcs_verifier`: `pcs_claim::lean_pcs::block_proves`.
- Each PIOP contract reads only its input and its code (no storage, no call: its commitments are code constants, one
  contract a circuit), is straight-line (no `GAS`), needs the draft's `MULFIELD` and EIP-8563's `KECCAKF1600` (its
  transcript's chain and the statement's `h40`), and reverts on input of another length, on value, on claim
  lengths other than its own, and on a nonempty `piop_key`. Its label absorbs the whole resolved claim (both lengths
  included) before the first challenge.

## 3. Gas

`frame::proof_frame_gas`: EIP-8141's tokens of a proof frame (the claim at 4 tokens a nonzero byte and 1 a zero byte,
the rest at 4 tokens a byte whatever its value: a proof is elided from the signature hash) at 4 gas a token, plus the
execution, plus `PCS_GAS = 5,000` (EIP-8288's `dependency_proof_gas`, flat a frame); the floor
`64 · len(data) + 5,000` (EIP-7976); **the larger is paid**. The 21,000 base and the per-transaction and per-frame
costs are left out. Every figure assumes EIP-8563 as in its PR 12961 (`KECCAKF1600` at `0x21`, 60 gas: provisional).
Membership's and Slow-Prover/Low-Gas's frames are floor-bound (their bytes set the price).
Fast-Prover/High-Gas's standard gas is above its floor (its transcript's chain and statement's SHAKE256 on `KECCAKF1600`
cost more execution), so it pays the standard gas, which depends on the zero bytes of its claim (the PIOP's address
and the public input: 12 gas each); the figures take an address of 20 nonzero bytes. The figures: `AGENTS.md`,
"Numbers"; measured by `gas_report` (membership), `real_gas` and `real_end_to_end` (the recursion).

## 4. Soundness of the frame

Accepted, a frame says: the PIOP contract at `piop`, on `claim ‖ transcript`, returns `S`, and the block proves
`S = pcs_statement(L)` for a list `L` of true claims. The contract returns `pcs_statement(L')`, `L'` the claims its
verifier leaves (the contract = the Rust verifier, by tests). If `L ≠ L'`, either the two hash lists differ (another
length, or a position where `claim_hash` differs) and the outer `h40` collides on two distinct strings (the inputs are
40-byte hashes then the count), or the lists are equal and `claim_hash` collides. `h40` is one SHAKE256 call: with
Keccak-f[1600] a random permutation, two distinct inputs collide on 320 output bits among `T` permutation calls with
probability about `T² / 2^320` (the Lean's `PcsUse.statementCollision_le`: `T·T/2^320` for the outputs, plus the
sponge's inner collisions, 512-bit capacity, `T² / 2^508`-order); the tags differ within the first word, so no input
of one use is an input of the other. `h40` is leanPCS's tree hash too, but no statement or claim input is a tree's:
a statement's is odd (`33 + 40k` bytes) and a claim's `2 mod 8` (`32 + 90 + 24n`, at least 146), never a leaf's
(whole 8-byte words) nor a parent's (80 bytes). So off that event (**160.0 bits**, the worst case over every number of
calls `T` as `−log₂ sup min(1, ε)/T`; the enshrined target is 160) `L = L'`, and the PIOP's knowledge soundness applies
unchanged. Order matters: a reordered, shortened or extended list is another statement.

**The chain.** The PIOPs' Fiat–Shamir chain (π1's, π2's, membership's; `evm_link::chain`) runs on the same
Keccak-f[1600] as leanPCS's hashes and `h40`, kept apart by its padding, not by lengths: it is SHAKE256's sponge with
its own domain byte `0x02` in place of SHAKE's `0x1F` (the byte right after the message, `0x80` in the block's last
byte, one byte `0x82` when they meet). A padded message's last nonzero byte before `pad10*1`'s last bit is its domain
byte, so a message padded with one domain byte is never a message padded with another: no chain input is a tree,
claim-seed or `h40` input, at any length; a chain call and a SHAKE256 call are distinct sponge inputs (distinct queries
of the hash oracle; as in any sponge, a non-final block of one may equal a final block of the other, which the Lean's
sponge-to-permutation step charges), and a step may absorb any number of bytes. The byte follows TurboSHAKE's convention
(`0x01 ..= 0x7F`: suffix bits, then `pad10*1`'s first bit); `0x02` is the suffix `0`, which no FIPS 202 or SP 800-185
function uses on byte strings (Keccak-256 `0x01`, SHA-3 `0x06`, SHAKE `0x1F`, cSHAKE `0x04`, RawSHAKE `0x07`).

For the recursion the contract is given π1's three hashes `H_i` (the transcript's first 120 bytes) and hashes π2's
three claims itself: off an `h40` collision `L = (c'_1, c'_2, c'_3, c_4, c_5, c_6)` with `claim_hash(c'_i) = H_i`;
π2's claims hold, so π2's circuit is satisfied with its public ports equal to the `H_i`, i.e. `H_i` is the hash of
π1's claim `c_i` as π1's verifier leaves it; off a second collision `c'_i = c_i`, π1's claims hold
([`recursion.md`](recursion.md) §7).

**Binding the claim.** The label absorbs `k, m, key, msg` before any challenge, so a transcript is tied to its
statement and its contract; the entry pins the lengths (a header `32, 64` or `60, 40` on a membership frame still
gives the contract a 322-byte input, the frame less its statement, and it reverts) and an empty `piop_key`. The key
is absorbed, not compared with `ADDRESS`: another address with the same code is another `piop_id`.

## 5. What a consumer must know

- Test `HASCLAIM(LEANPCS_VERIFIER, …)`, never the PIOP contract's own claim (the draft's first Security
  Consideration).
- **The frame binds no transaction.** `msg` is explicit: membership's is `h40("membership-msg", y ‖ root)`, π2's is
  π1's public input. Anyone can copy a pending frame into another transaction; what a consumer authorizes must be in
  `msg` (its own `y`, or an echo-PIOP). EIP-8141 substitutes the signing hash for an all-zero `msg`; membership's, an
  `h40` output, is zero with probability `2^-320` only.
- **A membership consumer** holds the tree's `root` (in its storage), reads `y` (40 bytes) from its own calldata,
  recomputes `msg = h40("membership-msg", y ‖ root)` (one `KECCAKF1600`: the tag's word, `y`, `root`, 112 bytes) and
  tests `HASCLAIM(LEANPCS_VERIFIER, …)` on the claim `32 ‖ 40 ‖ key ‖ msg`, `key` the membership contract's address
  and 12 zero bytes. A frame for another `y` or `root` has another `msg` except for a SHAKE256-320 collision. The test
  EVM's consumer (`crates/membership/evm`'s `a_consumer_recomputes_the_message`) does exactly this, `HASCLAIM` aside
  (not modelled): it builds the claim of the real frame `LEANPCS_VERIFIER` accepts.
- **The root is 40 bytes: store and compare it whole.** A root keyed by `keccak256(root)` (any Solidity mapping
  key) or cut to `bytes32` brings the tree back to `2^128` collisions; a root history is an indexed array of roots
  of two slots each.
- The result does not depend on the gas: with enough it returns the statement, with one gas less it halts
  (`the_frame_proves_the_statement`).

## 6. Where the prototype differs from the draft

- EIP-8141 as linked asks `32 ≤ k ≤ 64`; the draft (and we) take only `k ∈ {32, 52, 60}` of it: the 20-byte address
  then a `piop_key` of 12 zero bytes (none), 32 or 40 bytes.
- `STATICCALL` to a stateless precompile is allowed in the pure context; the mock halts every `STATICCALL` (no PIOP
  here calls one); `is_precompile` is approximated by `0x01..=0x11` and P256VERIFY's `0x100`.
- Not modelled: `HASCLAIM`, `resolve_claim`'s signing-hash substitution, the wrappers, `DEPS_HASH`, the mempool rules,
  per-transaction and per-frame costs.
- The membership contract checks `CALLVALUE` (always zero in the pure context; harmless).
- The draft counts the statement's 40 bytes inside `PCS_GAS`; we charge them as frame data too (the draft's formula,
  as written, has both).
