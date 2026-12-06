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

This EIP lets [EIP-8141](./eip-8141.md) transactions use STARKs (post-quantum, hash-based SNARKs) cheaply, including STARKs that sign their transaction. A STARK check splits into a cheap part (the PIOP), run by a **PIOP contract** in the EVM, and a heavy part (PCS openings, "PCS" for "Polynomial Commitment Scheme"), which every block aggregates into one STARK with [EIP-8288](./eip-8288.md). One new verifier, `LEANPCS_VERIFIER`, ties the two together: a proof frame that names it proves a whole STARK, and contracts test for its claim with `HASCLAIM`, like a signature's. The companion [`MULFIELD`](./eip-draft-mulfield.md) instruction makes the PIOP's $\mathrm{GF}(2^{128})$ arithmetic cheap.

## Motivation

Today, verifying a pre-quantum SNARK onchain costs about 200,000 gas thanks to the elliptic-curve precompiles. Post-quantum STARKs are much larger, and much more expensive to verify. Recursive aggregation amortizes this cost: a single STARK per block proves all the others. [EIP-8288](./eip-8288.md) was initially designed to aggregate whole STARKs, which would require enshrining a STARK-friendly ISA such as RISC-V.

Most of a STARK verification, in proof size and in verification time, is simply PCS openings. With this EIP, Ethereum aggregates this heavy part, and smart contracts run the cheap remaining part of the STARK verification in the EVM. This rest is called the "polynomial interactive oracle proof" (PIOP). The PIOP mostly computes a few hashes (for Fiat-Shamir) and does arithmetic in some finite field. We pick binary fields for their simplicity and their state of the art performance. The EVM can already add field elements with `XOR` (`0x18`). For efficient field multiplication, contracts use the companion [`MULFIELD`](./eip-draft-mulfield.md) instruction.

The goal of this EIP is to get most of the benefits (cheap onchain STARK verification) from [EIP-8288](./eip-8288.md) without the complexity of enshrining a new ISA.


## WARNING (TODO delete this)

- I am not a frame expert
- Gas pricing is not finalized

## Specification

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in [RFC 2119](https://www.rfc-editor.org/rfc/rfc2119) and [RFC 8174](https://www.rfc-editor.org/rfc/rfc8174).

| Constant                       | Value             |
|--------------------------------|-------------------|
| `LEANPCS_VERIFIER`             | TBD               |
| `MAX_PCS_VARIABLES`            | `32`              |
| `MAX_PCS_CLAIMS_PER_STATEMENT` | `256`             |
| `MAX_PCS_STATEMENTS_PER_TX`    | `4` (provisional; `2` while `MAX_VERIFY_GAS` is `100_000`) |
| `MAX_PCS_STATEMENTS_PER_WRAPPER` | `1024` (provisional) |
| `MAX_PCS_WRAPPERS_PER_INTERVAL` | `4` (provisional) |
| `MAX_PCS_PROOF_BYTES`          | `393216` (384 KiB, provisional) |
| `PCS_STATEMENT_GAS`            | `60000` (provisional) |
| `PCS_VERIFY_GAS`               | `30000` (provisional, mempool only; benchmark TBD) |
| `PCS_VK_HASH`                  | TBD               |

Proof frames, protocol verifiers, the pure context, the canonical signature hash and `HASCLAIM` come from EIP-8141. Nothing here depends on whether a proof travels inside the transaction or beside it. Validators always need a leanPCS proof, to run its PIOP. The recursive STARK, its mempool wrappers and the block's dependency proof come from EIP-8288, which this EIP requires to be active. EIP-8288 predates proof frames; this EIP assumes it is rebased on them.

### Fields

Let $K = \mathrm{GF}(2)[Y] / (Y^{64} + Y^4 + Y^3 + Y + 1)$ and $E = K[X] / (X^2 + YX + 1)$, a field of $2^{128}$ elements ($X^2 + YX + 1$ is irreducible over $K$). This is leanVM's field; leanVM writes $x$ for $Y$ and $y$ for $X$. An element of $K$ is encoded as a 64-bit integer whose bit $j$ is the coefficient of $Y^j$. An element $a + bX$ of $E$, with $a, b \in K$, is encoded as the word `a | (b << 64)`, and in bytes as that word's low 16 bytes, big-endian.

### PCS claims

A PCS claim states that the multilinear polynomial $f$ over $K$ in `n` variables committed to as `commitment` takes the value `value` (in $E$) at `point` (in $E^n$), under PCS version `version`:

```
PCS_claim = version (1 byte) || n (1 byte) || commitment (64 bytes) || point_0 || ... || point_{n-1} (16 bytes each) || value (16 bytes)
```

- **The polynomial.** $f(x) = \sum_i f_i \prod_j \ell_j(i, x)$, where $f_i \in K$ is the $i$-th of the $2^n$ committed values, and $\ell_j(i, x)$ is $x_j$ if bit $j$ of $i$ is 1 and $1 - x_j$ otherwise (bit 0 is the least significant).
- **The commitment.** `commitment = root (32 bytes) || ood (32 bytes)`. `root` is the Merkle root of the PCS version's encoding of $f$. `ood = ood_0 || ood_1` holds two out-of-domain answers, $f(z^{(0)})$ and $f(z^{(1)})$, 16 bytes each, where $z^{(k)}_j$ is the element encoded by the last 16 bytes of `keccak256("leanPCS-ood" || version || n || root || k || j)` (`version`, `n`, `k` and `j` are one byte each).
- **Well-formedness.** A PCS claim is well-formed if `version` is supported, `1 <= n <= MAX_PCS_VARIABLES`, and it is `82 + 16 * n` bytes long.

Each PCS version defines a verifier `pcs_verify(PCS_claim, opening_proof)`. It MUST return false if `PCS_claim` is not well-formed, MUST guarantee that every entry $f_i$ of the bound polynomial lies in $K$, and MUST check, in one opening, $f(z^{(0)})$ = `ood_0`, $f(z^{(1)})$ = `ood_1` and $f$(`point`) = `value`. The first two checks are what tie a commitment to one polynomial: in the list-decoding regime, a root alone fits a list of polynomials, and the answers at $z^{(0)}$ and $z^{(1)}$, two points drawn from the root, single one out.

We start at version `1`: the zero-knowledge variant (ZK-WHIR) of leanVM's WHIR over $E$, at rate 1/2 in the list-decoding regime. Version `1` is not specified here yet, including which `n` it supports; its verifier returns false for any `n` it does not support. The prototype in this repository (`crates/pcs_claim`, at commit `bb2da7f0`) has not moved to $E$ yet: it works over $\mathrm{GF}(2^{192})$ with one out-of-domain answer, supports `15 <= n <= 28`, and is not zero knowledge yet.

### leanPCS claims

A **PIOP contract** runs the PIOP in the EVM and outputs a **statement**, the hash of the PCS claims that the openings must prove; the block proves all statements with one recursive STARK ([EIP-8288](./eip-8288.md)).

```
statement = keccak256(keccak256(c_0) || ... || keccak256(c_{k-1}))   # PCS claims c_i, 1 <= k <= MAX_PCS_CLAIMS_PER_STATEMENT
piop_id   = keccak256(piop || piop_key)                                # piop: 20-byte address, piop_key: 32 bytes
```

A statement is **true** if every `c_i` is well-formed and holds. `piop_key` is whatever the PIOP contract interprets, for example the hash of an ML-DSA public key or a circuit's verification key.

#### The proof frame

A leanPCS claim is the claim `(LEANPCS_VERIFIER, piop_id, msg)` of an EIP-8141 proof frame whose verifier is `LEANPCS_VERIFIER` (a **leanPCS proof frame**). `msg` is EIP-8141's resolved message: `compute_sig_hash(tx)` when the frame's `msg` is zero, otherwise the frame's `msg`. The frame's proof is:

```
proof = statement (32 bytes) || piop (20 bytes) || piop_key (32 bytes) || transcript
```

A transaction is invalid if a leanPCS proof frame has a proof shorter than 84 bytes. EIP-8141 signs each proof's length, so the transcript's length is fixed before the sender signs: a PIOP whose transcript length varies pads it to a fixed length and rejects non-canonical padding.

`LEANPCS_VERIFIER` is an EIP-8141 protocol verifier. As a proof frame's verifier, it receives `key || msg || proof`, with `msg` resolved as in EIP-8141, and the frame's remaining gas, and succeeds if and only if:

```python
def leanpcs_verifier(input, gas) -> bool:
    key, msg, proof = input[0:32], input[32:64], input[64:]
    statement, piop, piop_key, transcript = proof[:32], proof[32:52], proof[52:84], proof[84:]
    # No EVM needed for this check.
    if keccak256(piop + piop_key) != key:
        return False
    # Run the PIOP as EIP-8141 runs a contract verifier, and require it to return the statement.
    # COLD_ACCOUNT_ACCESS is the cold access cost EIP-8141 charges a contract verifier.
    if is_precompile(piop) or gas < COLD_ACCOUNT_ACCESS:
        return False
    gas -= COLD_ACCOUNT_ACCESS
    ok, output = execute_pure(piop, piop_key + msg + transcript, gas)
    return ok and output == statement
```

`execute_pure` runs `piop`'s code in EIP-8141's pure context with exactly `gas` (no call charge, no 63/64 reduction) and returns whether the call succeeded and its return data. It fails on empty or delegated code, as a contract verifier does. The verifier does not check that `statement` is true: the block's dependency proof does ([Proving statements](#proving-statements)), so a block with a false statement is invalid.

#### Proving statements

- **Dependency.** Each leanPCS proof frame adds the triple `(LEANSTARK_SCHEME, statement, PCS_VK_HASH)` to the list that EIP-8288's `dependencies(tx)` sorts and deduplicates. The zero-`data_hash` rule does not apply: `statement` is read as is from the first 32 bytes of the frame's proof, without running the EVM. The circuit identified by `PCS_VK_HASH`, fixed by the fork, takes PCS claims `c_0, ..., c_{k-1}` and their opening proofs, and checks `1 <= k <= MAX_PCS_CLAIMS_PER_STATEMENT`, `pcs_verify(c_i, opening_proof_i)` for every `i`, and that the ordered `c_i` hash to `statement`. EIP-8288's recursive STARK proves these dependencies from this circuit, or from inner recursive STARKs, under `AGGREGATED_VK`.
- **Transport.** A block is valid only if its dependency proof covers `dependencies(block)`. A transaction travels in EIP-8288 mempool wrappers whose proof covers its statements: one STARK per statement (mode `0`) or one recursive STARK (mode `1`). Opening proofs never enter the transaction or the block.
- **One digest encoding.** This EIP replaces EIP-8288's `get_deps_hash` for every list, in headers, wrappers, recursion and discards: `get_deps_hash(deps) = DEPS_HASH(concat(scheme || data_hash || verification_key_hash for each triple))`, with `scheme` as 31 zero bytes then the scheme byte, so lists of different schemes never share an encoding. Dependency frames naming `LEANSTARK_SCHEME` stay invalid, so statements come only from leanPCS proof frames.
- **Gas.** Each leanPCS proof frame adds `PCS_STATEMENT_GAS`, not `LEANSTARK_VERIFICATION_GAS`, to EIP-8288's `dependency_proof_gas(tx)`, which is charged in intrinsic gas and in the calldata floor. It pays for verifying and aggregating one statement, as EIP-8288's frame charge and `dependency_proof_gas` together pay for one leanSTARK. No other EIP-8288 gas applies to leanPCS proof frames.
- **Mempool limits.** A transaction has at most `MAX_PCS_STATEMENTS_PER_TX` distinct statements. A mode `0` wrapper covers at most `MAX_PCS_STATEMENTS_PER_TX` distinct statements, each with a proof of at most `MAX_PCS_PROOF_BYTES`; a mode `1` wrapper covers at most `MAX_PCS_STATEMENTS_PER_WRAPPER`, with a proof of at most `MAX_DEPENDENCY_PROOF_BYTES`. A node checks these limits before reading any state. Overriding EIP-8288's one wrapper per `AGGREGATION_INTERVAL`, a node whose active transactions cover more than `MAX_PCS_STATEMENTS_PER_WRAPPER` statements broadcasts at most `MAX_PCS_WRAPPERS_PER_INTERVAL` mode `1` wrappers per interval, each holding all statements of its transactions and no transaction in two; a node ignores, unverified, any mode `1` wrapper beyond `MAX_PCS_WRAPPERS_PER_INTERVAL` from one peer in an interval. Statements do not count toward EIP-8288's `MAX_STARKS_PER_TX` or `MAX_LEANSTARK_DEPS_PER_WRAPPER`.

#### EIP-8141 integration

- **Block access list.** If EIP-7928 is active, `piop` and every precompile the PIOP calls are accessed addresses, recorded as for an EIP-8141 contract verifier. Evaluating a leanPCS proof frame does not add `LEANPCS_VERIFIER`; other accesses to it follow EIP-7928.
- **Mempool.** At acceptance step 3, and for structural rule 6, a node rejects a transaction if the sum of `limits.execution` across its validation prefix plus `PCS_VERIFY_GAS` per distinct statement exceeds `MAX_VERIFY_GAS`, whether or not it holds proofs of these statements. At acceptance step 5, before reading any state, it checks each of the transaction's `piop_id`s, then verifies the wrapper's proof of each of that transaction's statements for which it holds no verified proof: in mode `0`, that statement's proof; in mode `1`, the wrapper's proof, once, against its `get_deps_hash(deps)`. It MAY defer this verification to any later step before step 9. It verifies wrapper proofs at no other time, overriding EIP-8288's verification on receipt, whose other wrapper checks still apply, and relays only proofs it has verified or produced. `PCS_VERIFY_GAS` is never charged; it MUST be at least the gas, on the scale of EIP-8141's protocol verifiers, of natively verifying one statement proof of `MAX_PCS_PROOF_BYTES` or one mode `1` proof of `MAX_DEPENDENCY_PROOF_BYTES`, including `get_deps_hash` over `MAX_PCS_STATEMENTS_PER_WRAPPER` triples. A node disconnects a peer that relays a wrapper whose proof does not verify against the wrapper's `deps`; a wrapper naming a transaction the node lacks is not a failed proof. A node applies EIP-8141's mempool rules on a proof frame's verifier to `piop`: its code is an allowed dependency, and the node rejects the transaction if `piop` is not an existing contract, uses an EIP-7702 delegation, or, when EIP-8298 is active, has code containing a `SETCODEFROM` instruction (excluding `PUSH` data and other immediates). A node that rejects a transaction for a missing or invalid wrapper proof does not mark the transaction invalid, since that proof is not part of the transaction.

### Using leanPCS claims

- **A proof that signs its transaction.** An account stores its `piop_id`, and its `VERIFY` code requires `HASCLAIM(LEANPCS_VERIFIER, piop_id, TXPARAM(0x08))`. The PIOP runs against `compute_sig_hash(tx)`, and its proof frame counts toward `MAX_VERIFY_GAS`.
- **An application proof.** An application whose PIOP does not depend on `compute_sig_hash(tx)` can run the PIOP in its own frame, with state access and no validation gas limit, though the transaction's leanPCS proof frame and `PCS_VERIFY_GAS` still count toward `MAX_VERIFY_GAS`. It uses an **echo PIOP**: a contract `ECHO_PIOP`, pinned by the application, that always returns bytes 32 to 63 of its calldata (`msg`). The transaction carries a leanPCS proof frame with `key = keccak256(ECHO_PIOP || bytes32(0))`, `msg = statement` and proof `statement || ECHO_PIOP || bytes32(0)`. The application binds its public inputs into the transcript, checks the PIOP, derives `statement` itself, and requires `HASCLAIM(LEANPCS_VERIFIER, keccak256(ECHO_PIOP || bytes32(0)), statement)`. Such a claim says only that `statement` is true, never that anything is authorized.

A contract MUST name `LEANPCS_VERIFIER`, never the PIOP contract: a proof frame targeting the PIOP directly holds whenever the call succeeds, with no PCS claim proven. An echo that can return anything other than `msg` lets a forger pass another true statement under the application's `msg`.

## Rationale

### Benchmarks

These figures were measured under an earlier design of this EIP, with the PIOP in a frame, over the prototype's $\mathrm{GF}(2^{192})$. Under this EIP, the PIOP runs in the PIOP contract, its gas comes from the proof frame's `limits.execution`, its transcript is in the frame's proof, and each leanPCS proof frame adds `PCS_STATEMENT_GAS`; the figures have to be measured again. *PIOP* is the PIOP's frame, *Total* adds the frame of PCS claims and that design's per-claim gas. *Prover* adds 0.1 s per claim for aggregating, client side, every PCS opening, into a common STARK.

| Application | Prover (Apple M4 Max) | Calldata | PIOP | PCS claims | Total |
|---|---|---|---|---|---|
| Zero-knowledge membership in a Keccak-256 Merkle tree of depth 32 | 1.7 s | 273 bytes | 20,085 gas | 3 | 31,680 gas |
| leanVM verification (here 128 leanXMSS signatures), i.e. any computation thanks to recursion | 3.6 s | 577 bytes | 40,396 gas | 7 | 63,328 gas |

### Why one verifier with a PIOP contract

A STARK's PCS claims are computed from its transcript, so a transaction cannot list them before it is built, and its signed data cannot hold them when the STARK signs the transaction. Something must compute them after signing: here, the PIOP contract. Making "PIOP plus PCS openings" one verifier changes no transaction format:

- **Few new concepts.** One verifier, its PIOP contract and its statement. A proof frame names a verifier, and its key names a program and a public key, as for any other verifier. Contracts test for the claim with `HASCLAIM` like any other, and other verifiers keep their rules.
- **Known before execution.** The frame's gas and proof length are signed. Mempools and builders read each statement from its proof, so they know what the block must prove before running any PIOP.
- **Fails closed.** The protocol compares the PIOP's output with `statement`. A PIOP that returns anything else fails, so a proof cannot be skipped.
- **Permissionless.** Anyone can deploy a PIOP contract, for ML-DSA, Falcon or an application, without a new fork.

Two alternatives were considered. A contract verifier could call a PCS verifier that records each claim for later: the block learns how many claims to prove only by running the verifier, and a verifier that ignores the call's result passes without a proof. A proof frame could carry an extra field naming the verifier of a derived claim: that adds a field to every proof frame and gives other verifiers' return data a meaning.

### Why one statement, proven only in aggregate

The sender proves the openings of its transaction's statements client side, as one STARK per statement or one recursive STARK, and sends them in an EIP-8288 wrapper. The mempool and the block then aggregate one STARK per statement, whatever its number of PCS claims, so a fixed `PCS_STATEMENT_GAS` per leanPCS proof frame pays for this work: verifying and aggregating one more STARK, and one dependency of the block. Raw opening proofs are large, so they never reach a transaction or a block.

### How a proof signs its transaction

An account can be protected by a proof instead of a signature. Such a proof must attest to `compute_sig_hash(tx)`, like a signature. The transcript and the statement are computed from this hash, so neither can be signed. In a leanPCS proof frame with a zero `msg`, both are in the frame's proof, which `compute_sig_hash(tx)` replaces with its length.

The sender:

1. writes the transaction, with the proof frame's `limits.execution` and the proof's length;
2. computes `compute_sig_hash(tx)`;
3. builds the proof, which attests to this hash, and its statement;
4. fills the proof frame;
5. proves the statement's openings and broadcasts the transaction in an EIP-8288 wrapper.

The PIOP receives `compute_sig_hash(tx)` as `msg` and absorbs it into its transcript. Anyone can change the proof bytes, but the claim then holds only with another valid proof of the same length for the same key and transaction.

### Why a 128-bit field, with two out-of-domain answers

Contracts hard-code the field through `MULFIELD` and the claim layout, so this choice is final. $E$ is the field leanVM uses: compared with $\mathrm{GF}(2^{192})$, a multiplication takes about half the work and a field element takes 16 bytes of calldata instead of 24. Version `1` builds on leanVM's WHIR, which targets 125 bits of security over $E$. A field of this size is enough because it folds with a random polynomial of degree one instead of a single random field element (Chiesa, Weissenberg, Yogev and Zheng, ePrint 2026/2863), and adds proof of work before its challenges.

A commitment carries two out-of-domain answers because one is not enough in a field of this size. A root alone fits a list of up to $L$ polynomials. With one answer, some two of them give the same answer with probability at most $\binom{L}{2} n / 2^{128}$ per root, about $2^{-111}$ for $n = 32$ and $L = 100$, and a prover can try many roots offline. leanVM adds proof of work before it draws its out-of-domain point. Here the points are hashed from the root with no proof of work, and a second answer at an independent point lowers the bound instead: $\binom{L}{2} (n / 2^{128})^2$ per root, below $2^{-200}$ for any $L$ up to a million, for 16 more bytes per commitment. The migration check in [Upgrades](#upgrades) uses two points for the same reason: with one, a wrong `com'` passes with probability up to $n / 2^{128}$ per attempt, and attempts can be made offline.

### Upgrades

The field cannot change, but the PCS can: a future fork can add a version $v + 1$ that brings the latest performance improvements of PCSs. PCS openings used to commit to witnesses can be adapted without redeploying legacy smart contracts relying on leanPCS. Commitments stored in contracts, typically circuit verification keys, can be migrated, following this idea of JD:

To migrate a stored commitment `com` (version $v$) to `com'` (version $v + 1$, same `n`), a contract derives two independent points $r^{(0)}, r^{(1)}$ from both commitments by Fiat-Shamir, takes from the prover the values $y^{(0)}, y^{(1)}$, and requires a claim (with the echo PIOP of [Using leanPCS claims](#using-leanpcs-claims)) whose statement hashes the four PCS claims that `com` and `com'` both take value $y^{(k)}$ at $r^{(k)}$. Distinct polynomials pass with probability at most $(n / 2^{128})^2$ per attempt (Schwartz–Zippel). To keep migration trustless, the contract should add `com'` to its accepted commitments rather than replace `com` (see [Security Considerations](#security-considerations)).

## Backwards Compatibility

This EIP adds one protocol verifier that, unlike those EIP-8141 defines, reads and runs a contract's code, adding that contract to the EIP-7928 block access list. It adds one validity rule (a leanPCS proof is at least 84 bytes), adds `PCS_VERIFY_GAS` to EIP-8141's acceptance step 3 budget, adds checks at step 5 and moves EIP-8288's wrapper verification there, applies its proof-frame verifier rules to the PIOP, adds statements to EIP-8288's dependencies, gas and mempool limits, and replaces EIP-8288's `get_deps_hash`, which changes `AGGREGATED_VK`. It changes no transaction format and no existing verifier.

## Reference Implementation

### PCS claims

TODO

## Security Considerations

**An explicit message is not tied to its transaction.** A proof frame with an explicit `msg` only says that the PIOP contract accepts `msg` under `piop_key` and that the statement holds. Anyone who sees a pending transaction can copy the frame into another transaction. What the proof authorizes (a payment, a call) has to be part of `msg`, with a domain, the action and a nonce the application consumes. A transcript binds it only for an application that checks that transcript itself, as with the echo PIOP: other code cannot read a proof frame's data. A proof frame with a zero `msg` is bound to its transaction through `compute_sig_hash(tx)`, like a signature.

**The PIOP contract must bind its inputs.** The protocol checks what the PIOP returns, not how it computed it. A PIOP must absorb `piop_key` and `msg` into its transcript before drawing any challenge, derive every PCS claim itself, and return `statement` only once the PIOP checks pass. Its result must not depend on its gas, which the transaction chooses. A PIOP that skips any of this accepts proofs it should reject, and every contract trusting its `piop_id` inherits the flaw. With the echo PIOP, these duties fall on the application. When EIP-8298 is active, a `piop_id`, including the echo PIOP's, also trusts every code its PIOP can adopt: trust only a PIOP whose code contains no `SETCODEFROM` instruction, as EIP-8141's Verifier Trust requires of contract verifiers.

**Absorb the whole commitment.** A root alone can match several polynomials, and `ood` picks out one of them. When a commitment comes from the proof rather than from the contract, the application must hash both `root` and `ood` into its transcript before it draws any challenge that depends on the commitment, and use that `ood` in every claim on that commitment. If it hashes only the root, the prover chooses `ood` after seeing the challenges, and the application's soundness error is multiplied by up to the number of polynomials the root matches.

**Out-of-domain answers are public.** `ood_0`, `ood_1` and every claim's `value` are evaluations of $f$ itself, which no opening hides, at points anyone can compute from `root`. An observer can compute them for each candidate witness, for example each leaf of a public Merkle tree, and compare. Entries lie in $K$ and values in $E$, so each revealed value is two $K$-linear combinations of the entries. A zero-knowledge PIOP MUST mask every committed $f$ holding witness data with fresh uniform entries of $K$, counted over every proof that opens it, so that every $K$-linear combination of the revealed coordinates, across all these proofs, in which the fresh entries cancel depends on the witness only through the public inputs, except with negligible probability over the points; full rank on the fresh entries, which takes at least two per value of $E$ revealed, suffices. It MUST NOT reopen a commitment to witness data if a new value would break this. A claim at a Boolean point reveals one entry, whatever the padding.

**Migration can lock a contract to the migrator.** The migration check in [Upgrades](#upgrades) proves that `com'` binds the same polynomial as `com`, so nobody can cheat on the polynomial. It does not prove that anyone else can open `com'`. Opening requires the exact data behind `com'`, and many commitments bind the same polynomial: a migrator can commit with secret blinding (as in ZK-WHIR), or in a code-based PCS like WHIR change one leaf of the encoding to a secret value that opening queries miss. Nobody else knows that secret, so nobody else can produce openings for `com'`. If a contract overwrites `com` with `com'`, only the migrator can open it from then on. Even if the contract keeps `com`, keeping only a single `com'` causes the same lock once the old version is dropped. Migration stays trustless if the contract stores a set of accepted commitments instead of a single one, so anyone can add a commitment they can open before the old version is dropped. Alternatively, a contract can restrict migration to a trusted account.

**Challenges in $E$ give at most 128 bits.** An application draws its challenges from $E$, so a false polynomial identity of degree $d$ still holds at a random challenge with probability up to $d / 2^{128}$ per attempt, which is $2^{-106}$ for $d = 2^{22}$. A random element of $E$ also lies in the subfield $K$ with probability $2^{-64}$, so a check that a prover can pass whenever the challenge lies in $K$ gives at most 64 bits of security. An application that needs more can repeat the check at independent challenges drawn together, once the transcript fixes everything the check tests, which multiplies the error probabilities, or add proof of work. Repetitions separated by a prover message can be ground one at a time, which adds the attacker's work instead of multiplying it.

TODO 

**Unpaid mempool work.** Nodes verify wrapper proofs before any payer approves, as EIP-8141 simulates validation prefixes. Anyone can copy a public statement and its proof into a transaction that never pays, without proving and without being disconnected. A `PCS_VERIFY_GAS` calibrated as the Mempool bullet requires keeps each such admission attempt within `MAX_VERIFY_GAS`, as for any non-approving prefix; it does not bound repeated attempts.

## Copyright

Copyright and related rights waived via [CC0](../LICENSE.md).
