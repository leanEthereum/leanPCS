---
title: leanPCS
description: Cheap verification of STARKs thanks to aggregation of PCS openings
author: Greg Hirsch
discussions-to: https://ethereum-magicians.org/t/TBD
status: Draft
type: Standards Track
category: Core
created: 2026-11-01
requires: 8141, 8288, 8563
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
| `MAX_PCS_CLAIMS_PER_STATEMENT` | `16` (provisional) |
| `MAX_PCS_STATEMENTS_PER_WRAPPER` | `1024` (provisional) |
| `PCS_GAS`                      | `5000`            |
| `LEANPCS_SCHEME`               | `0x12`            |
| `PCS_VK_HASH`                  | TBD (32 bytes)    |

This draft assumes [EIP-8141 with length-prefixed claims and the 40-byte signing hash](https://github.com/soispoke/EIPs/blob/3930777c446a076a55a6c792e18e6db9c5dfd8a6/EIPS/eip-8141.md) and [EIP-8288's dependency triples, wrappers and recursive STARK](https://github.com/ethereum/EIPs/blob/7188434ff8a816c192663fb8b150ae344ad52fa3/EIPS/eip-8288.md) rebased on proof frames. PIOP contracts need two opcodes: `MULFIELD`, products in $E$ ([MULFIELD draft](https://github.com/leanEthereum/leanPCS/blob/zk-with-basic-WHIR/eip-draft-mulfield.md)), and `KECCAKF1600`, the Keccak-f[1600] permutation for SHAKE256 ([EIP-8563](https://github.com/ethereum/EIPs/pull/12961)). Byte slices below start at zero and exclude the end index. Quoted hash prefixes are ASCII without a terminator.

### Fields

Let $K = \mathrm{GF}(2)[Y] / (Y^{64} + Y^4 + Y^3 + Y + 1)$ and $E = K[X] / (X^3 + X + 1)$, a field of $2^{192}$ elements. This is leanVM's field; leanVM writes $x$ for $Y$ and $y$ for $X$. An element of $K$ is encoded as a 64-bit integer whose bit $j$ is the coefficient of $Y^j$. As in [`MULFIELD`](./eip-draft-mulfield.md#fields), an element $a + bX + cX^2$ of $E$, with $a, b, c \in K$, is encoded as the word `a | (b << 64) | (c << 128)`. Claims use the low 24 bytes of that word, big-endian (`c || b || a`), not leanVM's little-endian transport encoding.

### PCS claims

A PCS claim states that the multilinear polynomial $f$ over $K$ in `n` variables committed to as `commitment` takes the value `value` (in $E$) at `point` (in $E^n$), under PCS version `version`:

```
PCS_claim = version (1 byte) || n (1 byte) || commitment (64 bytes) || point_0 || ... || point_{n-1} (24 bytes each) || value (24 bytes)
```

- **The polynomial.** $f(x) = \sum_i f_i \prod_j \ell_j(i, x)$, where $f_i \in K$ is the $i$-th of the $2^n$ committed values, and $\ell_j(i, x)$ is $x_j$ if bit $j$ of $i$ is 1 and $1 - x_j$ otherwise (bit 0 is the least significant).
- **The commitment.** `commitment = root (40 bytes) || ood (24 bytes)`. `root` is the Merkle root of the PCS version's encoding of $f$. `ood` is the out-of-domain answer $f(z)$. For `j` in `0..n-1`, inclusive, $z_j$ is the element encoded by the last 24 bytes of `keccak256("leanPCS-ood" || version || n || root || j)`, using the full root and one byte each for `version`, `n` and `j`.
- **Well-formedness.** A PCS claim is well-formed if `version` is supported, `1 <= n <= MAX_PCS_VARIABLES`, and it is `90 + 24 * n` bytes long.

Each PCS version defines a verifier `pcs_verify(PCS_claim, opening_proof)`. It MUST return false if `PCS_claim` is not well-formed, MUST guarantee that every entry $f_i$ of the bound polynomial lies in $K$, and MUST check, in one opening, $f(z)$ = `ood` and $f$(`point`) = `value`. The first check is what ties a commitment to one polynomial: in the list-decoding regime, a root alone fits a list of polynomials, and the answer at $z$, a point drawn from the root, singles one out.

We start at version `1`: leanVM's WHIR over $E$, at rate 1/2 in the list-decoding regime, for `16 <= n <= 32`; its `pcs_verify` returns false for other `n`. It is not zero knowledge: applications that need it get it [for free](https://github.com/leanEthereum/leanPCS/releases/download/zk-for-free/zk_for_free.pdf), by padding their data with random words. Its binary Merkle trees use the first 40 output bytes of [SHAKE256](https://doi.org/10.6028/NIST.FIPS.202) at every level, for 160-bit security.

### leanPCS claims

`LEANPCS_VERIFIER` runs the **PIOP contract** named in the frame's key. The contract must return the proof's **statement**, a 40-byte hash of the ordered PCS claims that the block's recursive STARK proves. With `shake256(data, n)` the first `n` output bytes of SHAKE256:

```python
def tag32(tag):
    assert len(tag) <= 32
    return tag.ljust(32, b"\x00")

def claim_hash(c):
    return shake256(tag32(b"leanPCS-claim") + c, 40)

def pcs_statement(claims):
    assert 1 <= len(claims) <= MAX_PCS_CLAIMS_PER_STATEMENT
    hashes = b"".join(claim_hash(c) for c in claims)
    return shake256(tag32(b"leanPCS-statement") + hashes + bytes([len(claims)]), 40)
```

Each `c` is the complete `PCS_claim` encoding. Keep duplicates and do not sort. The last byte of the hashed input is the number of claims. A statement is **true** if it is the result of `pcs_statement` on a list of well-formed claims that all hold.

#### The proof frame

A **leanPCS proof frame** targets the EIP-8141 protocol verifier `LEANPCS_VERIFIER`. Its `data` consists of a **leanPCS claim** and a proof:

```
key   = piop_id = piop (20 bytes) || piop_key (12, 32 or 40 bytes)
claim = k (1 byte) || m (1 byte) || key (k bytes) || msg (m bytes)
proof = statement (40 bytes) || transcript
data  = claim || proof
```

`piop` is the unpadded contract address inside a composite key. The contract defines the meaning of `piop_key`, for example a verification key hash; a contract that needs none uses 12 zero bytes (TODO: is this 12 bytes thing a good idea? (EIP-8141 forces key>=32 bytes, but this seems ugly)). Before extracting dependencies, validate each frame with the following rule. `claim_length` is EIP-8141's check, including a nonzero key and `32 <= m <= 64`. A failed assertion invalidates the transaction.

```python
def proof_start(data):
    end = claim_length(data)
    assert data[0] in (32, 52, 60) and len(data) >= end + 40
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
- **Verification.** For `LEANPCS_SCHEME`, direct wrapper verification and recursive aggregation both require the fork's `PCS_VK_HASH` and verify a STARK for the PCS circuit on all 40 bytes of `statement` (five successive 8-byte little-endian $K$ words, in order). The PCS circuit checks `1 <= len(claims) <= MAX_PCS_CLAIMS_PER_STATEMENT`, one successful `pcs_verify` per claim with its opening proof, and `pcs_statement(claims) == statement`.
- **Encoding.** Encode each triple as `scheme || data_hash || verification_key_hash`, with 31 zero bytes before the scheme byte. `LEANPCS_SCHEME` takes a 40-byte statement and a 32-byte verification key hash (104 bytes total). `LEANSPHINCS_SCHEME` keeps EIP-8288's widths (32 and 32 bytes in the linked draft, 96 total). Reject other schemes, wrong widths or nonzero padding. Sort bytewise and deduplicate on the entire record. This applies to transactions, both wrapper modes, nested proofs and blocks.
- **Dependency digest.** Replace `get_deps_hash` everywhere, including singleton hashes for discards, with `DEPS_HASH` of the concatenated canonical records. Its output and the block header field remain 32 bytes. Both wrapper modes retain EIP-8288's dependency union check.
- **Gas.** Each leanPCS proof frame adds `PCS_GAS`, not `LEANSTARK_VERIFICATION_GAS`, to EIP-8288's `dependency_proof_gas(tx)`, whatever its number of PCS claims ([Why `PCS_GAS` is 5000](#why-pcs_gas-is-5000)). No other EIP-8288 gas applies to leanPCS proof frames.
- **Mempool limits.** A wrapper's `deps` holds at most `MAX_PCS_STATEMENTS_PER_WRAPPER` statement triples and `MAX_LEANSIG_DEPS_PER_WRAPPER` other triples, duplicates included, and its proofs total at most `MAX_DEPENDENCY_PROOF_BYTES`; a node checks these before hashing `deps` or verifying any proof. A node whose active transactions do not fit one wrapper rotates fitting subsets across intervals. Statements do not count toward EIP-8288's `MAX_STARKS_PER_TX` or `MAX_LEANSTARK_DEPS_PER_WRAPPER`.

#### EIP-8141 integration

- **Block access list.** If [EIP-7928](./eip-7928.md) is active, `piop` and every precompile the PIOP calls are accessed addresses, recorded as for an EIP-8141 contract verifier. Evaluating a leanPCS proof frame does not add `LEANPCS_VERIFIER`.
- **Mempool.** For structural rule 6 and acceptance step 3, each distinct statement adds `PCS_GAS` to the validation prefix's `limits.execution` sum, even if the node holds its proof. After step 4 and before step 9, a node verifies the wrapper's proof of each of the transaction's dependencies for which it holds no verified proof (in mode `1`, its single proof, once), overriding EIP-8288's verification on receipt. It applies EIP-8141's mempool rules on a proof frame's verifier to `piop`. A node that rejects a transaction for a missing or invalid wrapper proof does not mark the transaction invalid, since that proof is not part of the transaction.

## Rationale

### Benchmarks

Measured with version `1`, one leanPCS proof frame each, a 32-byte key. *Gas* is what the proof frame adds to its transaction: the larger of its calldata floor, 64 gas per byte of frame data, and its calldata and execution gas, plus `PCS_GAS`. It excludes the transaction's 21,000 base, EIP-8141's per-transaction and per-frame costs, and the transaction's other frames. Only Fast-Prover/High-Gas pays more than its calldata floor, so its gas depends on its claim's zero bytes; the figure takes a PIOP address with none.

| Application | Frame data | Gas | PCS claims | Soundness | Zero knowledge |
|---|---|---|---|---|---|
| Membership: zero-knowledge membership in a SHAKE256-320 Merkle tree of depth 32; `msg` is a hash of the member's tag and the root, which the consumer recomputes | 362 bytes | 28,168 | 3 | 157 bits | 152 bits |
| Recursion, Slow-Prover/Low-Gas: a leanVM proof (here of 8 leanXMSS signatures), so any computation | 570 bytes | 41,480 | 6 | 155 bits | none |
| Recursion, Fast-Prover/High-Gas: the same | 834 bytes | 59,865 | 6 | 155 bits | none |

*Prover* is the time to make the proof and to aggregate its openings into one leanVM proof, client side:

| Device | Membership | Recursion, Slow-Prover/Low-Gas | Recursion, Fast-Prover/High-Gas |
|---|---|---|---|
| Laptop (Apple M4 Max, 8 threads) | 2.4 s | 2.6 s | 1.9 s |
| Fast phone (Galaxy S25, 2025) | 5.6 s | 6.3 s | 4.5 s |
| Mid-range phone (Pixel 8a, 2024) | 13.0 s | 17.3 s | 12.6 s |
| Old phone (Pixel 3a, 2019, 4 GB) | 50.9 s | 88.3 s | 46.6 s |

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

The sender proves the openings of its transaction's statements client side, as one STARK per statement or one recursive STARK, and sends them in an EIP-8288 wrapper. The mempool and the block then aggregate at most one STARK per statement, whatever its number of PCS claims, so a fixed `PCS_GAS` per leanPCS proof frame pays for this work, as EIP-8288's frame charge and `dependency_proof_gas` together do for one leanSTARK. Raw opening proofs are large, so they never reach a transaction or a block.

### Why `PCS_GAS` is 5000

2560 gas pays for the statement's 40 bytes at the calldata floor of [EIP-7976](./eip-7976.md), the only data the PCS adds (the dependency record is derived from the statement and two constants). The rest pays for the mempool verifying the statement's proof once.

### How a proof signs its transaction

An account can be protected by a proof instead of a signature. A `msg` of 32 or 40 zero bytes selects the signing hash of that length. The statement and transcript depend on this hash, so the signing preimage replaces the proof with its length.

The sender:

1. writes the transaction, with the proof frame's `limits.execution` and the proof's length;
2. computes the selected signing hash;
3. builds the proof, which attests to this hash, and its statement;
4. fills in the proof;
5. proves the statement's openings and broadcasts the transaction in an EIP-8288 wrapper.

### Why a 192-bit field, with one out-of-domain answer

A cubic extension of $K$ matches leanVM, fits in one EVM word, and leaves room for 160-bit field checks: a false identity of degree $2^{22}$ passes a uniform point with probability at most $2^{-170}$.

One out-of-domain answer suffices: version `1`'s lists hold at most 2073 polynomials, so a root binds one polynomial except with probability below $2^{-166}$.

### Why 40-byte hashes and a direct key

Changing the Merkle hash changes stored commitments. Changing the claim or statement hash changes PIOP contracts. A 40-byte hash targets 160 bits of generic classical collision resistance in the random oracle model. Widening only the root or the outer statement would preserve collisions in the shorter hashes underneath.

The tree uses SHAKE256. Only parents hash 80 bytes, so the input length distinguishes leaves from parents without a prefix.

Claims and statements are hashed with SHAKE256 to 320 bits, the tree's hash, which gives 160 bits of collision resistance. Contracts compute it with `KECCAKF1600`. The tag is zero-padded to one 32-byte word, so the hashed data starts on a word boundary in contracts and in a circuit's Keccak input. No tagged input is a tree's input: a statement's input ends with its one-byte claim count, so its length, 33 + 40k, is odd, and a claim's, 122 + 24n, is 2 mod 8; neither is 80 bytes, a parent's input, nor a multiple of 8, a leaf's. The odd length also keeps a statement's input from ending on a SHAKE256 block.

The address and application key fit together in the frame key. Comparing the pair directly avoids an extra hash and lets the proof omit both fields. It does not strengthen a hash inside the application key or establish that the contract is trustworthy.

These choices do not give the system 160-bit soundness. The 32-byte dependency digest offers at most 128 bits of generic classical collision resistance. A fork can change that digest without changing stored PCS commitments or PIOP contracts. [leanVM aggregation](https://github.com/leanEthereum/leanVM/blob/5e8ac0ac34d008f1debbac9957de3803b3fb7864/README.md#security) targets 128-bit ROM (64-bit QROM) soundness. The opening protocol needs its own analysis.

### Upgrades

The field cannot change, but the PCS can: a future fork can add a version $v + 1$ that brings the latest performance improvements of PCSs. A PIOP that reads its witness commitments' version from the transcript can move them to the new version without changing its `piop_id`. Commitments stored in contracts, typically circuit verification keys, can be migrated, following this idea of JD:

To migrate a stored commitment `com` (version $v$) to `com'` (version $v + 1$, same `n`), a contract derives two independent points $r^{(0)}, r^{(1)}$ from both commitments by Fiat-Shamir, takes from the prover the values $y^{(0)}, y^{(1)}$, and requires a claim (with the [echo PIOP](#how-applications-use-leanpcs-claims)) whose statement hashes the four PCS claims that `com` and `com'` both take value $y^{(k)}$ at $r^{(k)}$. Distinct polynomials pass with probability at most $(n / 2^{192})^2$ per attempt (Schwartz–Zippel). To keep migration trustless, the contract should add `com'` to its accepted commitments rather than replace `com` (see [Security Considerations](#security-considerations)).

## Backwards Compatibility

This EIP uses the length-prefixed EIP-8141 frame format without changing it. It adds a protocol verifier that runs a contract's code and changes EIP-8288's dependency encoding and `AGGREGATED_VK`.

## Test Cases

These are encoding tests, not opening proofs. Hash the one-byte encoded leaves `0x00` and `0x01` to get `left` and `right`, respectively. Use their parent hash as `root`.

Use `version = 1`, `n = 1` and `j = 0` for the out-of-domain point. For the claim hashes, use a zero answer and value: `c_i = 0x0101 || root || bytes(24) || i.to_bytes(24, "big") || bytes(24)` for `i` in `{0, 1}`.

```text
left                         b8d01df855f7075882c636f6ddeacf41e5de0bbf30042ef0a86e36f4b8600d546c516501a6a3c821
right                        94da6280b240ea6a2ab2cfdf0fb301fd77153d5b748baf796190856803d977ba5cc356e16eea587f
root                         cfb91657fdb6811fc595cea5c2faf48aa6afa670677db0e7b54387a138d65625a90be13cba746d91
z_0                          a0466945fbc06cdd46464a539ce2cc13899000ba7624787e
claim_hash(c_0)              5eb39581ed6702bfe0351b3a7b7ffa019b8ac2850af80928bdb61ed3857875914fc0b6a7120ecc13
claim_hash(c_1)              5fbcf7e1f601d6677db864eb513a1e1fab67fd6565ce603514b6ed97e458b269132473a2c3794962
pcs_statement([c_0, c_1])    e7c231278fbd573505a1dc6b740905dbe19601d092e561ea6349100f87a3c129a452ac976c344f52
pcs_statement([c_1, c_0])    c56c57aefc96f6c4a9c4a135a3ded5a05957402a628d9e0b05c606a7c6fa610d7a75566af3cfe131
```

The five $K$ words of `pcs_statement([c_0, c_1])`, in circuit input order, are `0x3557bd8f2731c2e7`, `0xdb0509746bdca105`, `0xea61e592d00196e1`, `0x29c1a3870f104963`, `0x524f346c97ac52a4`.

The cases below use `n = 7`, `n = 24` and the maximum `n = 32`.

```text
c                       claim_hash(c)
0x0107 || bytes(256)    7ca0f26bd7ccf703f167cffd56360deb89c7810bd81691514e2a7154f946e395b0d567ca0af56cbb
0x0118 || bytes(664)    f5dc098d1f63f3ec811c2fec5269c12d62f68a895bab0a66ca1023e33f31a1c03b452f86e515abbf
0x0120 || bytes(856)    66aaeb2da7f6a42a76641de0d552bab7572eb602cb84dbb4d6808bbe1f5675d4c0fa5de1465e8b16
```

A list with one 96-byte signature record and two 104-byte statement records occupies 304 bytes before `DEPS_HASH`. Two statements differing only in their last byte remain distinct. Changing that byte only in the frame proof fails the PIOP return check. Changing it only in the wrapper's `deps` fails the comparison with the transactions' dependencies.

## Reference Implementation

Version `1`: [`lean_pcs`](https://github.com/leanEthereum/leanPCS/tree/zk-with-basic-WHIR/crates/upstream/lean_pcs), leanVM's with the statement hash above.

## Security Considerations

**Name `LEANPCS_VERIFIER` in `HASCLAIM`, never the PIOP contract.** The claim of a proof frame whose verifier is the PIOP contract holds whenever the call succeeds, with no PCS claim proven. If an echo PIOP can return a different statement from the one in `msg`, a prover can satisfy the application's claim with an unrelated true statement.

**An explicit message is not tied to its transaction.** A proof frame with an explicit `msg` only says that the PIOP contract accepts `msg` under `piop_key` and that the statement holds. Anyone who sees a pending transaction can copy the frame into another transaction. What the proof authorizes (a payment, a call) has to be part of `msg`, with a domain, the action and a nonce the application consumes. A transcript binds it only for an application that checks that transcript itself, as with the echo PIOP: other code cannot read a proof frame's data. A `msg` of 32 or 40 zero bytes instead binds the frame to its transaction through the signing hash.

**The PIOP contract must bind its inputs.** The protocol checks what the PIOP returns, not how it computed it. A PIOP must check the proof against the exact resolved claim, including both lengths, absorb that claim into its transcript before drawing any challenge, derive every PCS claim itself, and return `statement` only once the PIOP checks pass. Its result must not depend on its gas, which the transaction chooses. A PIOP that skips any of this accepts proofs it should reject, and every contract trusting its `piop_id` inherits the flaw. With the echo PIOP, these duties fall on the application, with its public inputs in place of the resolved claim. When [EIP-8298](./eip-8298.md) is active, trusting a `piop_id`, including the echo PIOP's, also means trusting every code its PIOP can adopt: trust only a PIOP whose code contains no `SETCODEFROM` instruction, as EIP-8141's Verifier Trust says of contract verifiers.

**Absorb the whole commitment.** A root alone can match several polynomials, and `ood` picks out one of them. When a commitment comes from the proof rather than from the contract, the application must hash both `root` and `ood` into its transcript before it draws any challenge that depends on the commitment, and use that `ood` in every claim on that commitment. If it hashes only the root, the prover chooses `ood` after seeing the challenges, and the application's soundness error is multiplied by up to the number of polynomials the root matches.

**Out-of-domain answers are public.** `ood` and every claim's `value` are evaluations of $f$ itself, which no opening hides, at public points. An observer can compute them for each candidate witness, for example each leaf of a public Merkle tree, and compare. Entries lie in $K$ and values in $E$, so each revealed value gives three $K$-linear combinations of the entries. A zero-knowledge PIOP MUST mask every committed $f$ holding witness data with fresh uniform entries of $K$ such that, over all proofs that open $f$, every $K$-linear combination of the revealed coordinates that cancels the fresh entries depends on the witness only through the public inputs, except with negligible probability over the points. If the rest of the transcript reveals nothing about the fresh entries, full row rank on them suffices, and takes at least three of them per revealed value of $E$. The PIOP MUST NOT reopen $f$ if a new value would break this. A claim at a Boolean point reveals one entry, whatever the masking.

**Migration can lock a contract to the migrator.** The migration check in [Upgrades](#upgrades) proves that `com'` binds the same polynomial as `com`, so nobody can cheat on the polynomial. It does not prove that anyone else can open `com'`. Opening requires the exact data behind `com'`, and many commitments bind the same polynomial: a migrator can commit with secret blinding, or in a code-based PCS like WHIR change one leaf of the encoding to a secret value that opening queries miss. Nobody else knows that secret, so nobody else can produce openings for `com'`. If a contract overwrites `com` with `com'`, only the migrator can open it from then on. Even if the contract keeps `com`, keeping only a single `com'` causes the same lock once the old version is dropped. Migration stays trustless if the contract stores a set of accepted commitments instead of a single one, so anyone can add a commitment they can open before the old version is dropped. Alternatively, a contract can restrict migration to a trusted account.

**Challenge soundness.** A false polynomial identity of total degree $d$ fixed before a uniform challenge over $E$ holds with probability at most $d / 2^{192}$ per attempt. Check for exceptional challenges too: a uniform element of $E$ lies in $K$ with probability $2^{-128}$ and in the largest proper subfield, $\mathrm{GF}(2^{96})$, with probability $2^{-96}$. If a prover can pass whenever the challenge falls in one of these subfields, that event alone bounds the check's security. An application can repeat the check at independent challenges drawn together, once the transcript fixes everything the check tests, which multiplies the error probabilities, or add proof of work. Repetitions separated by a prover message can be ground one at a time, which adds the attacker's work instead of multiplying it.

**Unpaid mempool work.** Nodes may verify wrapper proofs before any payer approves, as EIP-8141 simulates validation prefixes, so anyone can make them verify a copied or invalid statement proof in a transaction that never pays. Each distinct statement counts only `PCS_GAS` toward `MAX_VERIFY_GAS`, less than verifying a full-size proof costs, so a node verifies each statement's proof once and may wait until a payer approves. Repeated attempts are not bounded.

## Copyright

Copyright and related rights waived via [CC0](../LICENSE.md).
