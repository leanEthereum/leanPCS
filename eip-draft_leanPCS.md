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
| `PCS_VK_HASH`                  | TBD               |

Proof frames, protocol verifiers, the pure context, the canonical signature hash and `HASCLAIM` come from EIP-8141; the recursive STARK, its mempool wrappers and the block's dependency proof come from EIP-8288, assumed rebased on proof frames.

### Fields

Let $K = \mathrm{GF}(2)[Y] / (Y^{64} + Y^4 + Y^3 + Y + 1)$ and $E = K[X] / (X^3 + X + 1)$, a field of $2^{192}$ elements. This is leanVM's field; leanVM writes $x$ for $Y$ and $y$ for $X$. An element of $K$ is encoded as a 64-bit integer whose bit $j$ is the coefficient of $Y^j$. As in [`MULFIELD`](./eip-draft-mulfield.md#fields), an element $a + bX + cX^2$ of $E$, with $a, b, c \in K$, is encoded as the word `a | (b << 64) | (c << 128)`. Claims use the low 24 bytes of that word, big-endian (`c || b || a`), not leanVM's little-endian transport encoding.

### PCS claims

A PCS claim states that the multilinear polynomial $f$ over $K$ in `n` variables committed to as `commitment` takes the value `value` (in $E$) at `point` (in $E^n$), under PCS version `version`:

```
PCS_claim = version (1 byte) || n (1 byte) || commitment (64 bytes) || point_0 || ... || point_{n-1} (24 bytes each) || value (24 bytes)
```

- **The polynomial.** $f(x) = \sum_i f_i \prod_j \ell_j(i, x)$, where $f_i \in K$ is the $i$-th of the $2^n$ committed values, and $\ell_j(i, x)$ is $x_j$ if bit $j$ of $i$ is 1 and $1 - x_j$ otherwise (bit 0 is the least significant).
- **The commitment.** `commitment = root (40 bytes) || ood (24 bytes)`. `root` is the Merkle root of the PCS version's encoding of $f$. `ood` is one out-of-domain answer, $f(z)$, where $z_j$ is the element encoded by the last 24 bytes of `keccak256("leanPCS-ood" || version || n || root || j)` (`version`, `n` and `j` are one byte each).
- **Well-formedness.** A PCS claim is well-formed if `version` is supported, `1 <= n <= MAX_PCS_VARIABLES`, and it is `90 + 24 * n` bytes long.

Each PCS version defines a verifier `pcs_verify(PCS_claim, opening_proof)`. It MUST return false if `PCS_claim` is not well-formed, MUST guarantee that every entry $f_i$ of the bound polynomial lies in $K$, and MUST check, in one opening, $f(z)$ = `ood` and $f$(`point`) = `value`. The first check is what ties a commitment to one polynomial: in the list-decoding regime, a root alone fits a list of polynomials, and the answer at $z$, a point drawn from the root, singles one out.

We start at version `1`: leanPCS, leanVM's WHIR over $E$ at rate 1/2 in the list-decoding regime, at 160 bits of security. It supports `16 <= n <= 32`; its verifier returns false for any other `n`. Its hash is `SHAKE256-320`, SHAKE256 read to 40 bytes.

- **The root.** The $2^n$ committed values form 64 lanes of $2^{n-6}$ values, value $i$ being value $i \bmod 2^{n-6}$ of lane $\lfloor i / 2^{n-6} \rfloor$, and each lane is Reed–Solomon encoded at rate 1/2. `root` is the root of the binary Merkle tree over the $2^{n-5}$ positions of the encoding: a leaf is `SHAKE256-320` of the 64 lanes' values at one position (8 bytes each, little-endian), and a node is `SHAKE256-320` of its two children.
- **The opening.** `pcs_verify` seeds its Fiat-Shamir transcript, a sponge over Keccak-f[1600], with `SHAKE256-320(PCS_claim)`, draws a challenge $\varepsilon$, and checks one WHIR opening of $f$(`point`) $+ \varepsilon f(z)$ = `value` $+ \varepsilon \cdot$ `ood`.
- **The parameters.** For each `n`, a table fixes each level's number of queries and the proof of work before each of its fold challenges; a proof of work of 17 bits precedes each level's queries. Every verifier message then has a round-by-round error of at most $2^{-160}$, counting its proof of work.

The reference verifier fixes the rest, including the encoding's domain, the transcript, the tables and the proof's bytes ([Reference Implementation](#reference-implementation)). Version `1` is not zero knowledge: an opening reveals linear functions of the committed values ([Security Considerations](#security-considerations)).

### leanPCS claims

`LEANPCS_VERIFIER` runs the **PIOP contract** named in each proof and requires it to return the proof's **statement**, the hash of the PCS claims that the openings must prove; the block proves all statements with one recursive STARK ([EIP-8288](./eip-8288.md)). What the contract computes is up to the application ([How applications use leanPCS claims](#how-applications-use-leanpcs-claims)).

```
K320(m)   = keccak256(m || 0x00) || keccak256(m || 0x01)[0:8]          # 40 bytes
statement = K320(K320(c_0) || ... || K320(c_{k-1}))                    # PCS claims c_i, 1 <= k <= MAX_PCS_CLAIMS_PER_STATEMENT
piop_id   = keccak256(piop || piop_key)                                # piop: 20-byte address, piop_key: 32 bytes
```

A statement is 40 bytes, like every digest of the PCS. The EVM's one hash, `KECCAK256`, returns 32 bytes, so `K320` reads 40 bytes from two calls, and a PIOP contract can compute a statement. A statement is **true** if every `c_i` is well-formed and holds. `piop_key` is whatever the PIOP contract interprets, for example the hash of an ML-DSA public key or a circuit's verification key.

#### The proof frame

A leanPCS claim is the claim `(LEANPCS_VERIFIER, piop_id, msg)` of an EIP-8141 proof frame whose verifier is `LEANPCS_VERIFIER` (a **leanPCS proof frame**). The frame's proof is:

```
proof = statement (40 bytes) || piop (20 bytes) || piop_key (32 bytes) || transcript
```

A transaction is invalid if a leanPCS proof frame has a proof shorter than 92 bytes. EIP-8141 signs each proof's length, so the transcript's length is fixed before the sender signs: a PIOP whose transcript length varies pads it to a fixed length and rejects non-canonical padding.

`LEANPCS_VERIFIER` is an EIP-8141 protocol verifier. As a proof frame's verifier, it receives `key || msg || proof`, with `msg` resolved as in EIP-8141, and the frame's remaining gas, and succeeds if and only if:

```python
def leanpcs_verifier(input, gas) -> bool:
    key, msg, proof = input[0:32], input[32:64], input[64:]
    statement, piop, piop_key, transcript = proof[:40], proof[40:60], proof[60:92], proof[92:]
    # No EVM needed for this check.
    if keccak256(piop + piop_key) != key:
        return False
    # Run the PIOP as EIP-8141 runs a contract verifier, and require it to return the statement.
    # COLD_ACCOUNT_ACCESS is the cold access cost EIP-8141 charges a contract verifier.
    if is_precompile(piop) or is_protocol_verifier(piop) or gas < COLD_ACCOUNT_ACCESS:
        return False
    gas -= COLD_ACCOUNT_ACCESS
    ok, output = execute_pure(piop, piop_key + msg + transcript, gas)
    return ok and output == statement
```

`execute_pure` runs `piop`'s code in EIP-8141's pure context with exactly `gas` (no call charge, no 63/64 reduction) and returns whether the call succeeded and its return data. It fails on empty or delegated code, as a contract verifier does. The PIOP returns the statement as exactly 40 bytes: return data of any other length fails the comparison. The verifier does not check that `statement` is true: the block's dependency proof does ([Proving statements](#proving-statements)), so a block with a false statement is invalid.

#### Proving statements

- **Dependency.** Each leanPCS proof frame adds the triple `(LEANSTARK_SCHEME, statement[0:32], PCS_VK_HASH)` to the list that EIP-8288's `dependencies(tx)` sorts and deduplicates. EIP-8288's `data_hash` is 32 bytes, so the triple names a statement by its first 32 bytes ([Security level](#security-level)). The zero-`data_hash` rule does not apply: `data_hash` is read as is from the first 32 bytes of the frame's proof, without running the EVM. The circuit identified by `PCS_VK_HASH`, fixed by the fork, takes PCS claims `c_0, ..., c_{k-1}` and their opening proofs, and checks `1 <= k <= MAX_PCS_CLAIMS_PER_STATEMENT`, `pcs_verify(c_i, opening_proof_i)` for every `i`, and that the statement of the ordered `c_i` starts with `data_hash`.
- **One digest encoding.** This EIP replaces EIP-8288's `get_deps_hash` for every list: `get_deps_hash(deps) = DEPS_HASH(concat(scheme || data_hash || verification_key_hash for each triple))`, with `scheme` as 31 zero bytes then the scheme byte, so lists of different schemes never share an encoding. Dependency frames naming `LEANSTARK_SCHEME` stay invalid, so statements come only from leanPCS proof frames.
- **Gas.** Each leanPCS proof frame adds `PCS_STATEMENT_GAS`, not `LEANSTARK_VERIFICATION_GAS`, to EIP-8288's `dependency_proof_gas(tx)`. No other EIP-8288 gas applies to leanPCS proof frames.
- **Mempool limits.** A wrapper's `deps` holds at most `MAX_PCS_STATEMENTS_PER_WRAPPER` statement triples and `MAX_LEANSIG_DEPS_PER_WRAPPER` other triples, duplicates included, and its proofs total at most `MAX_DEPENDENCY_PROOF_BYTES`; a node checks these before hashing `deps` or verifying any proof. A node whose active transactions do not fit one wrapper rotates fitting subsets across intervals. Statements do not count toward EIP-8288's `MAX_STARKS_PER_TX` or `MAX_LEANSTARK_DEPS_PER_WRAPPER`.

#### EIP-8141 integration

- **Block access list.** If [EIP-7928](./eip-7928.md) is active, `piop` and every precompile the PIOP calls are accessed addresses, recorded as for an EIP-8141 contract verifier. Evaluating a leanPCS proof frame does not add `LEANPCS_VERIFIER`.
- **Mempool.** For structural rule 6 and acceptance step 3, each distinct statement adds `PCS_VERIFY_GAS` to the validation prefix's `limits.execution` sum, even if the node holds its proof. After step 4 and before step 9, a node verifies the wrapper's proof of each of the transaction's dependencies for which it holds no verified proof (in mode `1`, its single proof, once), overriding EIP-8288's verification on receipt. It applies EIP-8141's mempool rules on a proof frame's verifier to `piop`. A node that rejects a transaction for a missing or invalid wrapper proof does not mark the transaction invalid, since that proof is not part of the transaction.

## Rationale

### Benchmarks

These figures are the reference implementation's ([`AGENTS.md`](./AGENTS.md), "Numbers"), on version `1` of the PCS. They were measured under an earlier design of this EIP: the PIOP runs in a frame, and its contract checks that each claim's `K320` is declared in an EIP-8288 dependency verification frame, read with `FRAMEDATALOAD`, instead of returning a statement to `LEANPCS_VERIFIER`. They have to be measured again. *PIOP* is that frame's gas, without per-transaction and per-frame overheads; each leanPCS proof frame also pays `PCS_STATEMENT_GAS`. *Prover* adds 0.1 s per claim for aggregating, client side, every PCS opening, into a common STARK.

| Application | Prover (8 cores of an AMD EPYC 9355P) | Calldata | PIOP | PCS claims |
|---|---|---|---|---|
| Zero-knowledge membership in a Keccak-256 Merkle tree of depth 32 | 1.4 s | 337 bytes | 21,661 gas | 3 |
| leanVM verification (here 128 leanXMSS signatures), i.e. any computation thanks to recursion | 3.1 s | 593 bytes | 43,809 gas | 7 |

### Why one verifier with a PIOP contract

A STARK's PCS claims are computed from its transcript, so signed data cannot hold them when the STARK signs its transaction. Something must compute them after signing: here, the PIOP contract. Making "PIOP plus PCS openings" one verifier changes no transaction format:

- **Few new concepts.** One verifier, its PIOP contract and its statement. A proof frame names a verifier and a key, as for any other verifier. Contracts test for the claim with `HASCLAIM` like any other, and other verifiers keep their rules.
- **Known before execution.** The frame's gas and proof length are signed. Mempools and builders read each statement from its proof, so they know what the block must prove before running any PIOP.
- **Fails closed.** The protocol compares the PIOP's output with `statement`. A PIOP that returns anything else fails, so a proof cannot be skipped.
- **Permissionless.** Anyone can deploy a PIOP contract, for ML-DSA, Falcon or an application, without a new fork.

Two alternatives were considered. A contract verifier could call a PCS verifier that records each claim for later: the block learns how many claims to prove only by running the verifier, and a verifier that ignores the call's result passes without a proof. A proof frame could carry an extra field naming the verifier of a derived claim: that adds a field to every proof frame and gives other verifiers' return data a meaning.

### How applications use leanPCS claims

- **A proof that signs its transaction.** An account stores its `piop_id`, and its `VERIFY` code requires `HASCLAIM(LEANPCS_VERIFIER, piop_id, TXPARAM(0x08))`. The PIOP runs against `compute_sig_hash(tx)`, and its proof frame counts toward `MAX_VERIFY_GAS`.
- **An application proof.** An application whose PIOP does not depend on `compute_sig_hash(tx)` can run the PIOP in its own frame, with state access and no validation gas limit. It uses an **echo PIOP**: a contract `ECHO_PIOP`, pinned by the application, that always returns bytes 32 to 63 of its calldata (`msg`) followed by bytes 0 to 7 (the start of `piop_key`). A statement is 40 bytes and `msg` is 32, so `msg` holds its first 32 bytes and `piop_key` its last 8: let `tail = statement[32:40] || bytes24(0)`. The transaction carries a leanPCS proof frame with `key = keccak256(ECHO_PIOP || tail)`, `msg = statement[0:32]` and proof `statement || ECHO_PIOP || tail`. The application binds its public inputs into the transcript, checks the PIOP, derives `statement` itself, and requires `HASCLAIM(LEANPCS_VERIFIER, keccak256(ECHO_PIOP || tail), statement[0:32])`. Such a claim says only that `statement` is true, never that anything is authorized.

### Why one statement, proven only in aggregate

The sender proves the openings of its transaction's statements client side, as one STARK per statement or one recursive STARK, and sends them in an EIP-8288 wrapper. The mempool and the block then aggregate at most one STARK per statement, whatever its number of PCS claims, so a fixed `PCS_STATEMENT_GAS` per leanPCS proof frame pays for this work, as EIP-8288's frame charge and `dependency_proof_gas` together do for one leanSTARK. Raw opening proofs are large, so they never reach a transaction or a block.

### How a proof signs its transaction

An account can be protected by a proof instead of a signature. Such a proof must attest to `compute_sig_hash(tx)`, like a signature. The transcript and the statement are computed from this hash, so neither can be signed. In a leanPCS proof frame with a zero `msg`, both are in the frame's proof, which `compute_sig_hash(tx)` replaces with its length.

The sender:

1. writes the transaction, with the proof frame's `limits.execution` and the proof's length;
2. computes `compute_sig_hash(tx)`;
3. builds the proof, which attests to this hash, and its statement;
4. fills in the proof;
5. proves the statement's openings and broadcasts the transaction in an EIP-8288 wrapper.

### Why a 192-bit field, with one out-of-domain answer

Contracts hard-code the field through `MULFIELD` and the claim layout. A cubic extension of $K$ matches leanVM and fits in one EVM word. It leaves room for the degree of the polynomial when targeting 160 bits for leanPCS's field checks: for example, a false identity of degree $2^{22}$ passes at a uniform point with probability at most $2^{-170}$. This is a bound on one test, not on the whole proof. Version `1` of the PCS meets this target, with 40-byte hashes for 160 bits of generic classical collision resistance; what this EIP takes from EIP-8141 and EIP-8288 does not ([Security level](#security-level)).

A root can fit a list of up to $L$ polynomials. For a fixed list of distinct polynomials, the probability that some pair agrees at one uniform point is at most $\binom{L}{2} n / 2^{192}$. Version `1`'s parameters keep the list short, $L \le 429$ for every supported `n`, and the bound below $2^{-171}$, so one answer is enough, and a second would cost 24 bytes per commitment. This bound is per root in the random oracle model; a prover can try many roots offline.

### Security level

What this EIP adds targets 160 bits. What it takes from EIP-8141 and EIP-8288 keeps their 32-byte words, which offer at most 128 bits of generic classical collision resistance.

At 160 bits:

- **Version `1` of the PCS.** Every verifier message of an opening has a round-by-round error of at most $2^{-160}$, and its Merkle trees and its seed use a 40-byte hash.
- **Statements.** A PCS claim's hash and a statement are 40 bytes of `K320`. Keccak-256 is a sponge of capacity 512 bits, like SHAKE256, so 320 bits read from two calls on distinct inputs offer 160 bits of generic classical collision resistance.
- **The echo PIOP's claim.** `msg` and `piop_key` hold the whole statement. `piop_key` reaches the claim through `key`, a 32-byte hash, but only $2^{64}$ keys name an echoed statement, and a forger needs a second preimage of one of them.

At 128 bits, because of a 32-byte word:

- **The dependency.** EIP-8288's `data_hash` names a statement by its first 32 bytes, a Keccak-256 hash. Whoever finds two lists of PCS claims whose statements share these bytes, in about $2^{128}$ hashes, can have the block prove one list where a PIOP derived the other. Every leanPCS claim relies on this link. Reaching 160 bits takes a 40-byte `data_hash`, and 160 bits in what carries the triple to the block: EIP-8288's `DEPS_HASH`, and its recursive STARK, as leanVM's aggregation proof targets 128 bits.
- **The claim's words.** EIP-8141's `key` and `msg` are 32 bytes, in proof frames and in `HASCLAIM`. Forging under a `piop_id` or a `compute_sig_hash(tx)` that someone else chose takes a second preimage, far above 160 bits. But whoever chooses a `piop_id` can look for two pairs `(piop, piop_key)` that hash to it, in about $2^{128}$ hashes, and show only one of them; the same holds for two transactions with one `compute_sig_hash(tx)`. Reaching 160 bits takes 40-byte `key` and `msg` words and a 40-byte signature hash.

`PCS_VK_HASH` is an EIP-8288 `verification_key_hash`, also 32 bytes. It names one circuit, fixed by the fork, so replacing that circuit takes a second preimage, not a collision, and 32 bytes keep this above 160 bits.

A PIOP contract's own transcript and checks are the application's, at the security level it chooses. The two applications of [Benchmarks](#benchmarks) target 128 bits there.

### Upgrades

The field cannot change, but the PCS can: a future fork can add a version $v + 1$ that brings the latest performance improvements of PCSs. A PIOP that reads its witness commitments' version from the transcript can move them to the new version without changing its `piop_id`. Commitments stored in contracts, typically circuit verification keys, can be migrated, following this idea of JD:

To migrate a stored commitment `com` (version $v$) to `com'` (version $v + 1$, same `n`), a contract derives two independent points $r^{(0)}, r^{(1)}$ from both commitments by Fiat-Shamir, takes from the prover the values $y^{(0)}, y^{(1)}$, and requires a claim (with the [echo PIOP](#how-applications-use-leanpcs-claims)) whose statement hashes the four PCS claims that `com` and `com'` both take value $y^{(k)}$ at $r^{(k)}$. Distinct polynomials pass with probability at most $(n / 2^{192})^2$ per attempt (Schwartz–Zippel). To keep migration trustless, the contract should add `com'` to its accepted commitments rather than replace `com` (see [Security Considerations](#security-considerations)).

## Backwards Compatibility

This EIP adds one protocol verifier that, unlike those EIP-8141 defines, runs a contract's code, and replaces EIP-8288's `get_deps_hash`, which changes `AGGREGATED_VK`. It changes no transaction format.

## Reference Implementation

The verifier of version `1`, `pcs_verify`, is `lean_pcs_verifier::verify` in [leanVM](https://github.com/leanEthereum/leanVM/tree/7ded2a60ff82a7104b8faec8a744e67fe781aa04/crates/lean_pcs/verifier), at commit `7ded2a60`. In this repository, [`crates/pcs_claim`](./crates/pcs_claim) covers PCS claims: their encoding, a prover whose commitments and openings that verifier accepts, and `K320`.

**TODO:** implement proof frames, `LEANPCS_VERIFIER` and a PIOP contract that returns its statement before submission. Until then, the two applications of [Benchmarks](#benchmarks) follow an earlier design: their contracts check that each claim's `K320` is declared in an EIP-8288 dependency verification frame, which they read with `FRAMEDATALOAD`. With that frame, and that design's PCS gas of 5,000 per transaction and 1,000 per claim, they take 337 bytes of calldata and 37,312 gas, and 593 bytes and 67,936 gas ([`AGENTS.md`](./AGENTS.md), "Numbers").

## Security Considerations

**Name `LEANPCS_VERIFIER` in `HASCLAIM`, never the PIOP contract.** The claim of a proof frame whose verifier is the PIOP contract holds whenever the call succeeds, with no PCS claim proven. An echo PIOP that can return a statement other than the one its `msg` and `piop_key` hold lets a forger pass another true statement under the application's claim.

**An explicit message is not tied to its transaction.** A proof frame with an explicit `msg` only says that the PIOP contract accepts `msg` under `piop_key` and that the statement holds. Anyone who sees a pending transaction can copy the frame into another transaction. What the proof authorizes (a payment, a call) has to be part of `msg`, with a domain, the action and a nonce the application consumes. A transcript binds it only for an application that checks that transcript itself, as with the echo PIOP: other code cannot read a proof frame's data. A proof frame with a zero `msg` is bound to its transaction through `compute_sig_hash(tx)`, like a signature.

**The PIOP contract must bind its inputs.** The protocol checks what the PIOP returns, not how it computed it. A PIOP must check the proof against `piop_key` and `msg`, absorb both into its transcript before drawing any challenge, derive every PCS claim itself, and return `statement` only once the PIOP checks pass. Its result must not depend on its gas, which the transaction chooses. A PIOP that skips any of this accepts proofs it should reject, and every contract trusting its `piop_id` inherits the flaw. With the echo PIOP, these duties fall on the application, with its public inputs in place of `piop_key` and `msg`. When [EIP-8298](./eip-8298.md) is active, trusting a `piop_id`, including the echo PIOP's, also means trusting every code its PIOP can adopt: trust only a PIOP whose code contains no `SETCODEFROM` instruction, as EIP-8141's Verifier Trust says of contract verifiers.

**Absorb the whole commitment.** A root alone can match several polynomials, and `ood` picks out one of them. When a commitment comes from the proof rather than from the contract, the application must hash both `root` and `ood` into its transcript before it draws any challenge that depends on the commitment, and use that `ood` in every claim on that commitment. If it hashes only the root, the prover chooses `ood` after seeing the challenges, and the application's soundness error is multiplied by up to the number of polynomials the root matches.

**Out-of-domain answers are public, and openings hide nothing.** `ood` and every claim's `value` are evaluations of $f$ itself, which no opening hides, at public points. An observer can compute them for each candidate witness, for example each leaf of a public Merkle tree, and compare. Entries lie in $K$ and values in $E$, so each revealed value gives three $K$-linear combinations of the entries. An opening proof of version `1` reveals more of them, such as the encoding of $f$ at the queried positions, and the STARKs that aggregate it are not assumed to hide it: count every opening proof as revealed. A zero-knowledge PIOP MUST mask every committed $f$ holding witness data with fresh uniform entries of $K$ such that, over all proofs that open $f$, every $K$-linear combination of the revealed coordinates that cancels the fresh entries depends on the witness only through the public inputs, except with negligible probability over the points. If the rest of the transcript reveals nothing about the fresh entries, full row rank on them suffices, and takes at least three of them per revealed value of $E$. The PIOP MUST NOT reopen $f$ if a new value would break this. A claim at a Boolean point reveals one entry, whatever the masking. leanVM's reference implementation has one such masking, for a single opening of a commitment: $2^{n-2}$ values in a commitment to $2^n$ values, the others uniform.

**Migration can lock a contract to the migrator.** The migration check in [Upgrades](#upgrades) proves that `com'` binds the same polynomial as `com`, so nobody can cheat on the polynomial. It does not prove that anyone else can open `com'`. Opening requires the exact data behind `com'`, and many commitments bind the same polynomial: a migrator can commit with secret blinding (as in ZK-WHIR), or in a code-based PCS like WHIR change one leaf of the encoding to a secret value that opening queries miss. Nobody else knows that secret, so nobody else can produce openings for `com'`. If a contract overwrites `com` with `com'`, only the migrator can open it from then on. Even if the contract keeps `com`, keeping only a single `com'` causes the same lock once the old version is dropped. Migration stays trustless if the contract stores a set of accepted commitments instead of a single one, so anyone can add a commitment they can open before the old version is dropped. Alternatively, a contract can restrict migration to a trusted account.

**Challenge soundness.** A false polynomial identity of total degree $d$ fixed before a uniform challenge over $E$ holds with probability at most $d / 2^{192}$ per attempt. Check for exceptional challenges too: a uniform element of $E$ lies in $K$ with probability $2^{-128}$ and in the largest proper subfield, $\mathrm{GF}(2^{96})$, with probability $2^{-96}$. If a prover can pass whenever the challenge falls in one of these subfields, that event alone bounds the check's security. An application can repeat the check at independent challenges drawn together, once the transcript fixes everything the check tests, which multiplies the error probabilities, or add proof of work. Repetitions separated by a prover message can be ground one at a time, which adds the attacker's work instead of multiplying it.

**Unpaid mempool work.** Nodes may verify wrapper proofs before any payer approves, as EIP-8141 simulates validation prefixes, so anyone can make them verify a copied or invalid statement proof in a transaction that never pays. Each such attempt stays within `MAX_VERIFY_GAS`, as for any non-approving prefix, if `PCS_VERIFY_GAS`, priced like EIP-8141's protocol verifiers, covers natively verifying one proof of `MAX_DEPENDENCY_PROOF_BYTES`, including `get_deps_hash` over a full wrapper's `deps`; repeated attempts, and proofs of other dependencies, are not bounded.

## Copyright

Copyright and related rights waived via [CC0](../LICENSE.md).
