---
title: leanPCS
description: Cheap verification of STARKs thanks to aggregation of PCS openings
author: Greg Hirsch
discussions-to: https://ethereum-magicians.org/t/TBD
status: Draft
type: Standards Track
category: Core
created: 2026-11-01
requires: 8141, 8288
---

## Abstract

This EIP lets [EIP-8141](./eip-8141.md) transactions use STARKs (post-quantum, hash-based SNARKs) cheaply, including STARKs that sign their transaction. A STARK check splits into a cheap part (the PIOP), run by a **PIOP contract** in the EVM, and a heavy part (PCS openings, "PCS" for "Polynomial Commitment Scheme"), which every block aggregates into one STARK with [EIP-8288](./eip-8288.md). One new verifier, `LEANPCS_VERIFIER`, ties the two together: a proof frame that names it proves a whole STARK, and contracts test for its claim with `HASCLAIM`, like a signature's. The companion [`MULFIELD`](./eip-draft-mulfield.md) instruction makes the PIOP's $\mathrm{GF}(2^{192})$ arithmetic cheap.

## Motivation

Today, verifying a pre-quantum SNARK onchain costs about 200,000 gas thanks to the elliptic-curve precompiles. Post-quantum STARKs are much larger, and much more expensive to verify. Recursive aggregation amortizes this cost: a single STARK per block proves all the others. [EIP-8288](./eip-8288.md) was initially designed to aggregate whole STARKs, which would require enshrining a STARK-friendly ISA such as RISC-V.

Most of a STARK verification, in proof size and in verification time, is simply PCS openings. With this EIP, Ethereum aggregates this heavy part, and smart contracts run the cheap remaining part of the STARK verification in the EVM. This rest is called the "polynomial interactive oracle proof" (PIOP). The PIOP mostly computes a few hashes (for Fiat-Shamir) and does arithmetic in some finite field. We pick binary fields for their simplicity and their state of the art performance. The EVM can already add field elements with `XOR` (`0x18`). For efficient field multiplication, contracts use the companion [`MULFIELD`](./eip-draft-mulfield.md) instruction.

The goal of this EIP is to get most of the benefits (cheap onchain STARK verification) from [EIP-8288](./eip-8288.md) without the complexity of enshrining a new ISA.

## Specification

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in [RFC 2119](https://www.rfc-editor.org/rfc/rfc2119) and [RFC 8174](https://www.rfc-editor.org/rfc/rfc8174).

| Constant                       | Value             |
|--------------------------------|-------------------|
| `LEANPCS_VERIFIER`             | TBD               |
| `MAX_PCS_VARIABLES`            | `32`              |
| `MAX_PCS_CLAIMS_PER_STATEMENT` | `256`             |
| `MAX_PCS_STATEMENTS_PER_WRAPPER` | `1024` (provisional) |
| `PCS_STATEMENT_GAS`            | `60000` (provisional; benchmark TBD) |
| `PCS_VERIFY_GAS`               | `30000` (provisional, mempool only; benchmark TBD) |
| `LEANPCS_SCHEME`               | `0x12`            |
| `PCS_VK_HASH`                  | TBD (32 bytes)    |

This draft assumes [EIP-8141 with length-prefixed claims and the 40-byte signing hash](https://github.com/soispoke/EIPs/blob/3930777c446a076a55a6c792e18e6db9c5dfd8a6/EIPS/eip-8141.md) and [EIP-8288's dependency triples, wrappers and recursive STARK](https://github.com/ethereum/EIPs/blob/7188434ff8a816c192663fb8b150ae344ad52fa3/EIPS/eip-8288.md) rebased on proof frames. Byte slices below start at zero and exclude the end index. Quoted hash prefixes are ASCII without a terminator.

### Fields

Let $K = \mathrm{GF}(2)[Y] / (Y^{64} + Y^4 + Y^3 + Y + 1)$ and $E = K[X] / (X^3 + X + 1)$, a field of $2^{192}$ elements. This is leanVM's field; leanVM writes $x$ for $Y$ and $y$ for $X$. An element of $K$ is encoded as a 64-bit integer whose bit $j$ is the coefficient of $Y^j$. As in [`MULFIELD`](./eip-draft-mulfield.md#fields), an element $a + bX + cX^2$ of $E$, with $a, b, c \in K$, is encoded as the word `a | (b << 64) | (c << 128)`. Claims use the low 24 bytes of that word, big-endian (`c || b || a`), not leanVM's little-endian transport encoding.

### PCS claims

A PCS claim states that the multilinear polynomial $f$ over $K$ in `n` variables committed to as `commitment` takes the value `value` (in $E$) at `point` (in $E^n$), under PCS version `version`:

```
PCS_claim = version (1 byte) || n (1 byte) || commitment (88 bytes) || point_0 || ... || point_{n-1} (24 bytes each) || value (24 bytes)
```

- **The polynomial.** $f(x) = \sum_i f_i \prod_j \ell_j(i, x)$, where $f_i \in K$ is the $i$-th of the $2^n$ committed values, and $\ell_j(i, x)$ is $x_j$ if bit $j$ of $i$ is 1 and $1 - x_j$ otherwise (bit 0 is the least significant).
- **The commitment.** `commitment = root (40 bytes) || ood (48 bytes)`. `root` is the Merkle root of the PCS version's encoding of $f$. `ood = ood_0 || ood_1` holds two out-of-domain answers, $f(z^{(0)})$ and $f(z^{(1)})$, 24 bytes each. For `k` in `0..1` and `j` in `0..n-1`, inclusive, $z^{(k)}_j$ is the element encoded by the last 24 bytes of `keccak256("leanPCS-ood" || version || n || root || k || j)`, using the full root and one byte each for `version`, `n`, `k` and `j`.
- **Well-formedness.** A PCS claim is well-formed if `version` is supported, `1 <= n <= MAX_PCS_VARIABLES`, and it is `114 + 24 * n` bytes long.

Each PCS version defines a verifier `pcs_verify(PCS_claim, opening_proof)`. It MUST return false if `PCS_claim` is not well-formed, MUST guarantee that every entry $f_i$ of the bound polynomial lies in $K$, and MUST check, in one opening, $f(z^{(0)})$ = `ood_0`, $f(z^{(1)})$ = `ood_1` and $f$(`point`) = `value`. The first two checks are what tie a commitment to one polynomial: in the list-decoding regime, a root alone fits a list of polynomials, and the answers at $z^{(0)}$ and $z^{(1)}$, two points drawn from the root, single one out.

We start at version `1`: the zero-knowledge variant (ZK-WHIR) of leanVM's WHIR over $E$, at rate 1/2 in the list-decoding regime. Its binary Merkle trees use the first 40 output bytes of [SHAKE256](https://doi.org/10.6028/NIST.FIPS.202) at every level. Hash each encoded leaf directly. For a parent, hash `left || right`, the concatenation of its two 40-byte child hashes. The leaf encoding MUST NOT produce 80-byte strings.

Version `1` still has to specify the leaf encoding, tree shapes, supported `n` and opening protocol. Its verifier returns false for any `n` it does not support. The prototype (`crates/pcs_claim` at `bb2da7f0`) uses the same field but a 32-byte root, one out-of-domain answer and no `k` byte in the point derivation. It supports `15 <= n <= 28` and is not zero knowledge.

### leanPCS claims

`LEANPCS_VERIFIER` runs the **PIOP contract** named in the frame's key. The contract must return the proof's **statement**, a 40-byte hash of the ordered PCS claims that the block's recursive STARK proves. Using Ethereum's `keccak256`:

```python
def h40(tag, x):
    tagged = tag + x
    return keccak256(tagged + b"\x00") + keccak256(tagged + b"\x01")[:8]

def pcs_statement(claims):
    assert 1 <= len(claims) <= MAX_PCS_CLAIMS_PER_STATEMENT
    hashes = b"".join(h40(b"leanPCS-claim", c) for c in claims)
    return h40(b"leanPCS-statement", hashes)
```

Each `c` is the complete `PCS_claim` encoding. Keep duplicates and do not sort. A statement is **true** if it is the result of `pcs_statement` on a list of well-formed claims that all hold.

#### The proof frame

A **leanPCS proof frame** targets the EIP-8141 protocol verifier `LEANPCS_VERIFIER`. Its `data` consists of a **leanPCS claim** and a proof:

```
key   = piop_id = piop (20 bytes) || piop_key (32 or 40 bytes)
claim = k (1 byte) || m (1 byte) || key (k bytes) || msg (m bytes)
proof = statement (40 bytes) || transcript
data  = claim || proof
```

`piop` is the unpadded contract address inside a composite key. The contract defines the meaning of `piop_key`, for example a verification key hash. Before extracting dependencies, validate each frame with the following rule. `claim_length` is EIP-8141's check, including a nonzero key and `32 <= m <= 64`. A failed assertion invalidates the transaction.

```python
def proof_start(data):
    end = claim_length(data)
    assert data[0] in (52, 60) and len(data) >= end + 40
    return end
```

EIP-8141 signs the claim and the proof length. A PIOP with variable transcript length pads it to a length fixed before signing and rejects non-canonical padding.

The verifier receives EIP-8141's `resolve_claim` output (including both lengths) followed by the proof, and the frame's remaining gas. It passes the resolved claim and transcript to the PIOP, omitting the statement. The return data must be exactly the 40 statement bytes, without ABI padding.

```python
def leanpcs_verifier(input, gas) -> bool:
    end = proof_start(input)
    piop = input[2:22]
    statement, transcript = input[end:end+40], input[end+40:]
    # COLD_ACCOUNT_ACCESS is the cold access cost EIP-8141 charges a contract verifier.
    if is_precompile(piop) or is_protocol_verifier(piop) or gas < COLD_ACCOUNT_ACCESS:
        return False
    gas -= COLD_ACCOUNT_ACCESS
    ok, output = execute_pure(piop, input[:end] + transcript, gas)
    return ok and output == statement
```

`execute_pure` runs `piop`'s code in EIP-8141's pure context with exactly `gas` (no call charge, no 63/64 reduction) and returns whether the call succeeded and its return data. It fails on empty or delegated code, as a contract verifier does. The verifier does not check that `statement` is true: the block's dependency proof does ([Proving statements](#proving-statements)), so a block with a false statement is invalid.

#### Proving statements

- **Dependency.** Every leanPCS proof frame adds `(LEANPCS_SCHEME, statement, PCS_VK_HASH)` to `dependencies(tx)`. Read `statement` from `data[end:end+40]` with `end = proof_start(data)`, without running the EVM. It is literal even if all zero. Neither `LEANPCS_SCHEME` nor the reserved `LEANSTARK_SCHEME` is valid in a dependency frame.
- **Verification.** For `LEANPCS_SCHEME`, direct wrapper verification and recursive aggregation both require the fork's `PCS_VK_HASH` and verify a STARK for the PCS circuit on all 40 bytes of `statement` (five successive 8-byte big-endian $K$ words, in order). The PCS circuit checks `1 <= len(claims) <= MAX_PCS_CLAIMS_PER_STATEMENT`, one successful `pcs_verify` per claim with its opening proof, and `pcs_statement(claims) == statement`.
- **Encoding.** Encode each triple as `scheme || data_hash || verification_key_hash`, with 31 zero bytes before the scheme byte. `LEANPCS_SCHEME` takes a 40-byte statement and a 32-byte verification key hash (104 bytes total). `LEANSPHINCS_SCHEME` keeps EIP-8288's widths (32 and 32 bytes in the linked draft, 96 total). Reject other schemes, wrong widths or nonzero padding. Sort bytewise and deduplicate on the entire record. This applies to transactions, both wrapper modes, nested proofs and blocks.
- **Dependency digest.** Replace `get_deps_hash` everywhere, including singleton hashes for discards, with `DEPS_HASH` of the concatenated canonical records. Its output and the block header field remain 32 bytes. Both wrapper modes retain EIP-8288's dependency union check.
- **Gas.** Each leanPCS proof frame adds `PCS_STATEMENT_GAS`, not `LEANSTARK_VERIFICATION_GAS`, to EIP-8288's `dependency_proof_gas(tx)`. No other EIP-8288 gas applies to leanPCS proof frames.
- **Mempool limits.** A wrapper's `deps` holds at most `MAX_PCS_STATEMENTS_PER_WRAPPER` statement triples and `MAX_LEANSIG_DEPS_PER_WRAPPER` other triples, duplicates included, and its proofs total at most `MAX_DEPENDENCY_PROOF_BYTES`; a node checks these before hashing `deps` or verifying any proof. A node whose active transactions do not fit one wrapper rotates fitting subsets across intervals. Statements do not count toward EIP-8288's `MAX_STARKS_PER_TX` or `MAX_LEANSTARK_DEPS_PER_WRAPPER`.

#### EIP-8141 integration

- **Block access list.** If [EIP-7928](./eip-7928.md) is active, `piop` and every precompile the PIOP calls are accessed addresses, recorded as for an EIP-8141 contract verifier. Evaluating a leanPCS proof frame does not add `LEANPCS_VERIFIER`.
- **Mempool.** For structural rule 6 and acceptance step 3, each distinct statement adds `PCS_VERIFY_GAS` to the validation prefix's `limits.execution` sum, even if the node holds its proof. After step 4 and before step 9, a node verifies the wrapper's proof of each of the transaction's dependencies for which it holds no verified proof (in mode `1`, its single proof, once), overriding EIP-8288's verification on receipt. It applies EIP-8141's mempool rules on a proof frame's verifier to `piop`. A node that rejects a transaction for a missing or invalid wrapper proof does not mark the transaction invalid, since that proof is not part of the transaction.

## Rationale

### Benchmarks

These figures used an earlier design with 32-byte hashes, the PIOP in a frame and one out-of-domain answer per commitment. They have to be measured again. *PIOP* is that frame's gas, without per-transaction and per-frame overheads; each leanPCS proof frame also pays `PCS_STATEMENT_GAS`. *Prover* adds 0.1 s per claim for aggregating, client side, every PCS opening, into a common STARK.

| Application | Prover (Apple M4 Max) | Calldata | PIOP | PCS claims |
|---|---|---|---|---|
| Zero-knowledge membership in a Keccak-256 Merkle tree of depth 32 | 1.7 s | 273 bytes | 20,085 gas | 3 |
| leanVM verification (here 128 leanXMSS signatures), i.e. any computation thanks to recursion | 3.6 s | 577 bytes | 40,396 gas | 7 |

### Why one verifier with a PIOP contract

A STARK's PCS claims are computed from its transcript, so signed data cannot hold them when the STARK signs its transaction. Something must compute them after signing: here, the PIOP contract. Making "PIOP plus PCS openings" one verifier changes no transaction format:

- **Few new concepts.** One verifier, its PIOP contract and its statement. A proof frame names a verifier and a key, as for any other verifier. Contracts test for the claim with `HASCLAIM` like any other, and other verifiers keep their rules.
- **Known before execution.** The frame's gas and proof length are signed. Mempools and builders read each statement from its proof, so they know what the block must prove before running any PIOP.
- **Fails closed.** The protocol compares the PIOP's output with `statement`. A PIOP that returns anything else fails, so a proof cannot be skipped.
- **Permissionless.** Anyone can deploy a PIOP contract, for ML-DSA, Falcon or an application, without a new fork.

Two alternatives were considered. A contract verifier could call a PCS verifier that records each claim for later: the block learns how many claims to prove only by running the verifier, and a verifier that ignores the call's result passes without a proof. A proof frame could carry an extra field naming the verifier of a derived claim: that adds a field to every proof frame and gives other verifiers' return data a meaning.

### How applications use leanPCS claims

Both examples require `HASCLAIM(LEANPCS_VERIFIER, p, length)` on the exact resolved claim in memory at `p`, excluding the proof.

- **A proof that signs its transaction.** For a 40-byte application key, the account stores the 60-byte `piop_id`. The frame uses 40 zero message bytes. In `VERIFY`, write `0x3c28 || piop_id` at `p`, then `MSTORE(p+62, TXPARAM(0x08))` and `MSTORE(p+70, TXPARAM(0x10))`. The overlapping stores write the 40-byte signing hash. Check `length = 102`. The proof frame counts toward `MAX_VERIFY_GAS`.
- **An application proof.** The application runs its own PIOP with state access, binds the public inputs, checks the transcript and derives `statement`. It pins an **echo PIOP** at `ECHO_PIOP`. The resolved claim is `0x3429 || ECHO_PIOP || bytes(32) || 0x01 || statement` (`length = 95`), where `bytes(32)` denotes 32 zero bytes. The `0x01` prefix makes `msg` 41 bytes, so even an all-zero statement stays literal. The proof is just `statement`. The echo contract checks the length, the `0x3429` header and `bytes(32) || 0x01` at `[22:55]`, then returns `calldata[55:95]`. The verifier used `[2:22]` to select the contract. This proves only that the statement is true, not that anyone is authorized.

### Why one statement, proven only in aggregate

The sender proves the openings of its transaction's statements client side, as one STARK per statement or one recursive STARK, and sends them in an EIP-8288 wrapper. The mempool and the block then aggregate at most one STARK per statement, whatever its number of PCS claims, so a fixed `PCS_STATEMENT_GAS` per leanPCS proof frame pays for this work, as EIP-8288's frame charge and `dependency_proof_gas` together do for one leanSTARK. Raw opening proofs are large, so they never reach a transaction or a block.

### How a proof signs its transaction

An account can be protected by a proof instead of a signature. A `msg` of 32 or 40 zero bytes selects the signing hash of that length. The statement and transcript depend on this hash, so the signing preimage replaces the proof with its length.

The sender:

1. writes the transaction, with the proof frame's `limits.execution` and the proof's length;
2. computes the selected signing hash;
3. builds the proof, which attests to this hash, and its statement;
4. fills in the proof;
5. proves the statement's openings and broadcasts the transaction in an EIP-8288 wrapper.

### Why a 192-bit field, with two out-of-domain answers

Contracts hard-code the field through `MULFIELD` and the claim layout. A cubic extension of $K$ matches leanVM and fits in one EVM word. It leaves room for the degree of the polynomial when targeting 160 bits for leanPCS's field checks: for example, a false identity of degree $2^{22}$ passes at a uniform point with probability at most $2^{-170}$. This is a bound on one test, not on the whole proof.

A root can fit a list of up to $L$ polynomials. For a fixed list of distinct polynomials, the probability that some pair agrees at one uniform point is at most $\binom{L}{2} n / 2^{192}$. For $n = 32$ and $L = 2^{16}$ this bound is about $2^{-156}$. A second answer costs 24 bytes per commitment and lowers the bound to $\binom{L}{2} (n / 2^{192})^2$ for two independent points, below $2^{-343}$ in this example. These bounds are per root in the random oracle model; a prover can try many roots offline.

### Why 40-byte hashes and a direct key

Changing the Merkle hash changes stored commitments. Changing the claim or statement hash changes PIOP contracts. A 40-byte hash targets 160 bits of generic classical collision resistance in the random oracle model. Widening only the root or the outer statement would preserve collisions in the shorter hashes underneath.

The tree uses SHAKE256. Only parents hash 80 bytes, so the input length distinguishes leaves from parents without a prefix.

Contracts compute claim and statement hashes with `KECCAK256`, which returns 32 bytes. `h40` hashes the full tagged input twice, appending `0x00` or `0x01` rather than rehashing a 32-byte digest. Implementations with access to Keccak-f can process the full 136-byte blocks of `tag || x` once for both hashes. `h40` is neither SHAKE256 nor the extended signing hash in EIP-8141. Its cost in contracts and in the recursive circuit needs benchmarking.

The address and application key fit together in the frame key. Comparing the pair directly avoids an extra hash and lets the proof omit both fields. It does not strengthen a hash inside the application key or establish that the contract is trustworthy.

These choices do not give the system 160-bit soundness. The 32-byte dependency digest offers at most 128 bits of generic classical collision resistance. A fork can change that digest without changing stored PCS commitments or PIOP contracts. [leanVM aggregation](https://github.com/leanEthereum/leanVM/blob/5e8ac0ac34d008f1debbac9957de3803b3fb7864/README.md#security) targets 128-bit ROM (64-bit QROM) soundness. The opening protocol needs its own analysis.

### Upgrades

The field cannot change, but the PCS can: a future fork can add a version $v + 1$ that brings the latest performance improvements of PCSs. A PIOP that reads its witness commitments' version from the transcript can move them to the new version without changing its `piop_id`. Commitments stored in contracts, typically circuit verification keys, can be migrated, following this idea of JD:

To migrate a stored commitment `com` (version $v$) to `com'` (version $v + 1$, same `n`), a contract derives two independent points $r^{(0)}, r^{(1)}$ from both commitments by Fiat-Shamir, takes from the prover the values $y^{(0)}, y^{(1)}$, and requires a claim (with the [echo PIOP](#how-applications-use-leanpcs-claims)) whose statement hashes the four PCS claims that `com` and `com'` both take value $y^{(k)}$ at $r^{(k)}$. Distinct polynomials pass with probability at most $(n / 2^{192})^2$ per attempt (Schwartz–Zippel). To keep migration trustless, the contract should add `com'` to its accepted commitments rather than replace `com` (see [Security Considerations](#security-considerations)).

## Backwards Compatibility

This EIP uses the length-prefixed EIP-8141 frame format without changing it. It adds a protocol verifier that runs a contract's code and changes EIP-8288's dependency encoding and `AGGREGATED_VK`.

## Test Cases

These are encoding tests, not opening proofs. Hash the one-byte encoded leaves `0x00` and `0x01` to get `left` and `right`, respectively. Use their parent hash as `root`.

Use `version = 1`, `n = 1` and `j = 0` for both out-of-domain points. For the claim hashes, use zero answers and values: `c_i = 0x0101 || root || bytes(48) || i.to_bytes(24, "big") || bytes(24)` for `i` in `{0, 1}`.

```text
left                         b8d01df855f7075882c636f6ddeacf41e5de0bbf30042ef0a86e36f4b8600d546c516501a6a3c821
right                        94da6280b240ea6a2ab2cfdf0fb301fd77153d5b748baf796190856803d977ba5cc356e16eea587f
root                         cfb91657fdb6811fc595cea5c2faf48aa6afa670677db0e7b54387a138d65625a90be13cba746d91
z^(0)_0                      6049d4359b553d9c89db1952689f535fa8a06ebf29399cc9
z^(1)_0                      0c41f68c072dfee67e00f620059e4a78855cd8c03876668e
h40("leanPCS-claim", c_0)    fdda5bd720d82e6183394ca2adea1813b252e7b829bb97e091497b8f21ece4d46d267a6b140104b0
h40("leanPCS-claim", c_1)    69d02867f7891c9f1da4a49125bbd21c62a55a694c143de8209cccedb09bff206c02b81f2c3fe322
pcs_statement([c_0, c_1])    4eee44dfbb81a97ce81f9eed19adecf5d500b943a89138a95003c38a1903a5fa7e91f9da38f21e06
pcs_statement([c_1, c_0])    427108fc62ea9743d9405bd4bfe8842438dbf28b84d1d61e5ef4d147b1205a18fecb2fb8e423c16c
```

The five $K$ words of `pcs_statement([c_0, c_1])`, in circuit input order, are `0x4eee44dfbb81a97c`, `0xe81f9eed19adecf5`, `0xd500b943a89138a9`, `0x5003c38a1903a5fa`, `0x7e91f9da38f21e06`.

For `n = 6` and `n = 23`, the final byte fills a 136-byte Keccak block, so padding starts a new block. The last case uses the maximum `n = 32`.

```text
c                       h40("leanPCS-claim", c)
0x0106 || bytes(256)    12072eef784950dd5b928329f2f451a418fbcb3290bd6bc85e9bc4ea3f1fc64e4aacf5e03f78b95d
0x0117 || bytes(664)    ad413f4510f4273a1f71e60541b102d9ad9400ac341aa9f601a12de74f249e15ac6b880250ede2b4
0x0120 || bytes(880)    929f19a6bb6050ba4061c313a04844e715a0813b432b2d9ba667cfbf9ff46d8f593aa61df8cb0824
```

A list with one 96-byte signature record and two 104-byte statement records occupies 304 bytes before `DEPS_HASH`. Two statements differing only in their last byte remain distinct. Changing that byte only in the frame proof fails the PIOP return check. Changing it only in the wrapper's `deps` fails the comparison with the transactions' dependencies.

## Reference Implementation

**TODO:** replace with a reference implementation of version `1` before submission. Until then, the prototype [`crates/pcs_claim`](./crates/pcs_claim) covers PCS claims: encoding, commitment, opening and `pcs_verify`. [PCS claims](#pcs-claims) states how it differs from version `1`.

## Security Considerations

**Name `LEANPCS_VERIFIER` in `HASCLAIM`, never the PIOP contract.** The claim of a proof frame whose verifier is the PIOP contract holds whenever the call succeeds, with no PCS claim proven. If an echo PIOP can return a different statement from the one in `msg`, a prover can satisfy the application's claim with an unrelated true statement.

**An explicit message is not tied to its transaction.** A proof frame with an explicit `msg` only says that the PIOP contract accepts `msg` under `piop_key` and that the statement holds. Anyone who sees a pending transaction can copy the frame into another transaction. What the proof authorizes (a payment, a call) has to be part of `msg`, with a domain, the action and a nonce the application consumes. A transcript binds it only for an application that checks that transcript itself, as with the echo PIOP: other code cannot read a proof frame's data. A `msg` of 32 or 40 zero bytes instead binds the frame to its transaction through the signing hash.

**The PIOP contract must bind its inputs.** The protocol checks what the PIOP returns, not how it computed it. A PIOP must check the proof against the exact resolved claim, including both lengths, absorb that claim into its transcript before drawing any challenge, derive every PCS claim itself, and return `statement` only once the PIOP checks pass. Its result must not depend on its gas, which the transaction chooses. A PIOP that skips any of this accepts proofs it should reject, and every contract trusting its `piop_id` inherits the flaw. With the echo PIOP, these duties fall on the application, with its public inputs in place of the resolved claim. When [EIP-8298](./eip-8298.md) is active, trusting a `piop_id`, including the echo PIOP's, also means trusting every code its PIOP can adopt: trust only a PIOP whose code contains no `SETCODEFROM` instruction, as EIP-8141's Verifier Trust says of contract verifiers.

**Absorb the whole commitment.** A root alone can match several polynomials, and `ood` picks out one of them. When a commitment comes from the proof rather than from the contract, the application must hash both `root` and `ood` into its transcript before it draws any challenge that depends on the commitment, and use that `ood` in every claim on that commitment. If it hashes only the root, the prover chooses `ood` after seeing the challenges, and the application's soundness error is multiplied by up to the number of polynomials the root matches.

**Out-of-domain answers are public.** `ood_0`, `ood_1` and every claim's `value` are evaluations of $f$ itself, which no opening hides, at public points. An observer can compute them for each candidate witness, for example each leaf of a public Merkle tree, and compare. Entries lie in $K$ and values in $E$, so each revealed value gives three $K$-linear combinations of the entries. A zero-knowledge PIOP MUST mask every committed $f$ holding witness data with fresh uniform entries of $K$ such that, over all proofs that open $f$, every $K$-linear combination of the revealed coordinates that cancels the fresh entries depends on the witness only through the public inputs, except with negligible probability over the points. If the rest of the transcript reveals nothing about the fresh entries, full row rank on them suffices, and takes at least three of them per revealed value of $E$. The PIOP MUST NOT reopen $f$ if a new value would break this. A claim at a Boolean point reveals one entry, whatever the masking.

**Migration can lock a contract to the migrator.** The migration check in [Upgrades](#upgrades) proves that `com'` binds the same polynomial as `com`, so nobody can cheat on the polynomial. It does not prove that anyone else can open `com'`. Opening requires the exact data behind `com'`, and many commitments bind the same polynomial: a migrator can commit with secret blinding (as in ZK-WHIR), or in a code-based PCS like WHIR change one leaf of the encoding to a secret value that opening queries miss. Nobody else knows that secret, so nobody else can produce openings for `com'`. If a contract overwrites `com` with `com'`, only the migrator can open it from then on. Even if the contract keeps `com`, keeping only a single `com'` causes the same lock once the old version is dropped. Migration stays trustless if the contract stores a set of accepted commitments instead of a single one, so anyone can add a commitment they can open before the old version is dropped. Alternatively, a contract can restrict migration to a trusted account.

**Challenge soundness.** A false polynomial identity of total degree $d$ fixed before a uniform challenge over $E$ holds with probability at most $d / 2^{192}$ per attempt. Check for exceptional challenges too: a uniform element of $E$ lies in $K$ with probability $2^{-128}$ and in the largest proper subfield, $\mathrm{GF}(2^{96})$, with probability $2^{-96}$. If a prover can pass whenever the challenge falls in one of these subfields, that event alone bounds the check's security. An application can repeat the check at independent challenges drawn together, once the transcript fixes everything the check tests, which multiplies the error probabilities, or add proof of work. Repetitions separated by a prover message can be ground one at a time, which adds the attacker's work instead of multiplying it.

**Unpaid mempool work.** Nodes may verify wrapper proofs before any payer approves, as EIP-8141 simulates validation prefixes, so anyone can make them verify a copied or invalid statement proof in a transaction that never pays. Each such attempt stays within `MAX_VERIFY_GAS`, as for any non-approving prefix, if `PCS_VERIFY_GAS`, priced like EIP-8141's protocol verifiers, covers natively verifying one proof of `MAX_DEPENDENCY_PROOF_BYTES`, including `get_deps_hash` over a full wrapper's `deps`; repeated attempts, and proofs of other dependencies, are not bounded.

## Copyright

Copyright and related rights waived via [CC0](../LICENSE.md).
