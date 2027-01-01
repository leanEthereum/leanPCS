---
title: MULFIELD instruction for GF(2^192) multiplication
description: Add a MULFIELD (0x1f) EVM instruction that multiplies two elements of the binary field GF(2^192)
author: Greg Hirsch
discussions-to: https://ethereum-magicians.org/t/TBD
status: Draft
type: Standards Track
category: Core
created: 2026-11-22
---

## Abstract

This EIP introduces a new EVM instruction, `MULFIELD` (`0x1f`), that multiplies two elements of the finite field $\mathrm{GF}(2^{192}) = K[X] / (X^3 + X + 1)$ over $K = \mathrm{GF}(2)[Y] / (Y^{64} + Y^4 + Y^3 + Y + 1)$. Together with `XOR` (`0x18`) for field addition, `MULFIELD` enables cheap binary-field arithmetic in the EVM, particularly for onchain verification of STARK polynomial interactive oracle proofs (PIOPs) such as those used with leanPCS.

## Motivation

Post-quantum, hash-based STARK verifiers perform two main kinds of work: hashing (for Fiat–Shamir and Merkle proofs) and finite-field arithmetic. When PCS openings are aggregated out of the EVM (as in leanPCS), the remaining onchain verifier—the PIOP—is mostly hashes and field multiplications.

Binary extension fields are simple to specify, map naturally onto bit-level operations, and achieve state-of-the-art proving and verification performance. The EVM already supports binary-field addition via `XOR` (`0x18`), but emulating $\mathrm{GF}(2^{128})$ multiplication in plain EVM bytecode is expensive in both gas and code size: the best implementation found costs `997` gas per multiplication and about 900 bytes of helper code, compared to `10` gas and 1 byte for `MULFIELD` (see Rationale). Adding a dedicated `MULFIELD` instruction makes binary-field PIOP verifiers compact and cheap to execute without enshrining a full zkVM ISA.

Beyond leanPCS, `MULFIELD` is useful for standalone binary-field STARK/WHIR/Binius verifiers and binary-field Reed–Solomon coding in smart contracts.

## Specification

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in [RFC 2119](https://www.rfc-editor.org/rfc/rfc2119) and [RFC 8174](https://www.rfc-editor.org/rfc/rfc8174).

### Fields

Let:

- $K = \mathrm{GF}(2)[Y] / (Y^{64} + Y^4 + Y^3 + Y + 1)$
- $E = K[X] / (X^3 + X + 1)$, a field of $2^{192}$ elements (leanVM writes $x$ for $Y$ and $y$ for $X$)

An element of $K$ is encoded as a 64-bit unsigned integer whose bit $j$ ($0 \le j \le 63$) is the coefficient of $Y^j$ (bit 0 is the constant term and bit 63 is the coefficient of $Y^{63}$).

An element $a + bX + cX^2 \in E$ (with $a, b, c \in K$) is encoded as the 256-bit EVM word:

```
a | (b << 64) | (c << 128)
```

whose top 64 bits (bits 192 through 255) are zero. In byte encodings, it is represented as that word's low 24 bytes, big-endian (`c || b || a`, each 8 bytes big-endian).

### `MULFIELD`

| Opcode | Mnemonic | Stack inputs | Stack outputs | Gas cost |
|---|---|---|---|---|
| `0x1f` | `MULFIELD` | `a`, `b` (`a` on top) | `product` | `10` |

Execution semantics:

1. Charge `10` gas. If remaining gas is insufficient, halt exceptionally (out of gas).
2. Pop `a` (top of stack), then pop `b`. If the stack has fewer than 2 items, halt exceptionally (stack underflow).
3. Ignore the top 64 bits of `a` and `b` (interpret `a & (2**192 - 1)` and `b & (2**192 - 1)` as elements of $E$).
4. Compute `product = a * b` in $E$ (multiplication is commutative, so operand order does not affect the result).
5. Push `product` onto the stack, zero-extended to 256 bits (bits 192 through 255 MUST be `0`).

If EIP-8141 is active, `MULFIELD` is permitted in its pure context.

## Rationale

### Why binary fields and this tower

Addition in characteristic 2 is bitwise `XOR`, which the EVM already provides in 3 gas (`0x18`) with no carry propagation. The cubic $X^3 + X + 1$ has no root in $\mathrm{GF}(2)$, so it is irreducible there, and remains irreducible over $K$ since $\gcd(3, 64) = 1$. The sparse moduli make reduction cheap: $X^3 = X + 1$ and $X^4 = X^2 + X$. This matches the field used by leanVM and leanPCS.

### Cost without `MULFIELD`

To quantify the savings over plain EVM bytecode, the table below compares `MULFIELD` against two Yul implementations of the exact same specification (ignoring the top 128 bits of both inputs and zeroing them in the output), measured as one internal function call (`solc 0.8.31`, optimizer enabled at 200 runs, Osaka EVM rules) on the test cases below, structured operands, and random pairs (including pairs with nonzero top 128 bits on one or both operands):

| Implementation | Gas per multiplication | Code size |
|---|---|---|
| `MULFIELD` (`0x1f`) | `10` (constant) | 1 byte per use |
| Optimized plain EVM: carry-less products via integer `MUL` on bit classes (bit index mod 4), two 128-bit lanes per word, branchless reduction | `997` (constant across all inputs) | about 900 bytes (shared helper) |
| Naive plain EVM: bit-by-bit carry-less products and reduction | `49,323` to `58,353` (input-dependent) | about 250 bytes (shared helper) |

The plain-EVM code size is paid once per contract by a shared helper (plus a few bytes of call overhead at each call site), whereas `MULFIELD` costs 1 byte at each use. The optimized routine uses stack operations only (no memory or storage access) and came out of an optimization search that plateaued around 1,000 gas (not a proven lower bound), leaving `MULFIELD` about 100 times cheaper per multiplication. For a verifier executing 1,000 field multiplications, multiplication alone drops from about 1,000,000 gas to `10,000` gas, and `MULFIELD` needs no helper bytecode or internal call.

### Why `MULFIELD` instead of a generic `CLMUL`

A generic carry-less multiplication opcode (`CLMUL`) would support multiple binary fields, but multiplying two elements of $E$ from `CLMUL` requires several multiplications, shifts, masks, and `XOR`s for Karatsuba/schoolbook composition and modular reduction. In straight-line PIOP verifiers (which execute hundreds to thousands of field multiplications and must fit under EIP-170's 24 KB contract size limit), folding multiplication and reduction into a single 1-byte instruction saves both execution gas and bytecode size.

### Ignoring the top 64 bits on input and zeroing them on output

For a packed 24-byte element starting at byte offset `i >= 8`, a contract can load a word at `i - 8` with `CALLDATALOAD` or `MLOAD` and pass it straight into `MULFIELD`. The instruction ignores the eight preceding bytes and returns a canonical word for `EQ`, `XOR`, and memory packing.

### Opcode assignment

Opcode `0x1f` is unassigned and sits at the end of the `0x10`–`0x1f` comparison and bitwise block, alongside `XOR` (`0x18`) and `CLZ` (`0x1e`, EIP-7939).

### Gas cost

The `10` gas price is provisional. Final pricing should account for the cost of the cubic extension on CPUs with native carry-less multiplication (`PCLMULQDQ` / `PMULL`), software fallbacks on hosts without it and proving cost in L1 zkEVMs.

## Backwards Compatibility

`MULFIELD` uses opcode `0x1f`, which was previously undefined and caused an exceptional halt consuming all available gas. Existing contracts that execute `0x1f` as an invalid opcode will observe different behavior; no standard compiler emits `0x1f`.

## Test Cases

All values are 256-bit unsigned integers in big-endian hexadecimal.

| Case | `a` | `b` | `MULFIELD(a, b)` |
|---|---|---|---|
| Zero | `0x0000000000000000000000000000000000000000000000000000000000000000` | `0x00000000000000000000000000000000ffffffffffffffffffffffffffffffff` | `0x0000000000000000000000000000000000000000000000000000000000000000` |
| Identity | `0x0000000000000000000000000000000000000000000000000000000000000001` | `0x000000000000000089abcdef012345670123456789abcdef1122334455667788` | `0x000000000000000089abcdef012345670123456789abcdef1122334455667788` |
| $Y^{63} \cdot Y = Y^4 + Y^3 + Y + 1$ | `0x0000000000000000000000000000000000000000000000008000000000000000` | `0x0000000000000000000000000000000000000000000000000000000000000002` | `0x000000000000000000000000000000000000000000000000000000000000001b` |
| $X \cdot X = X^2$ | `0x0000000000000000000000000000000000000000000000010000000000000000` | `0x0000000000000000000000000000000000000000000000010000000000000000` | `0x0000000000000000000000000000000100000000000000000000000000000000` |
| $X^2 \cdot X = X + 1$ | `0x0000000000000000000000000000000100000000000000000000000000000000` | `0x0000000000000000000000000000000000000000000000010000000000000000` | `0x0000000000000000000000000000000000000000000000010000000000000001` |
| $X^2 \cdot X^2 = X^2 + X$ | `0x0000000000000000000000000000000100000000000000000000000000000000` | `0x0000000000000000000000000000000100000000000000000000000000000000` | `0x0000000000000000000000000000000100000000000000010000000000000000` |
| Top 64 bits ignored | `0xdeadbeefcafebabe000000000000000000000000000000000000000000000003` | `0xffffffffffffffff000000000000000000000000000000000000000000000005` | `0x000000000000000000000000000000000000000000000000000000000000000f` |
| General product | `0x000000000000000089abcdef012345670123456789abcdef1122334455667788` | `0x000000000000000076543210fedcba98fedcba98765432108877665544332211` | `0x00000000000000009b5b56e683333f9a34fe0837b98372ec0582f07534f387ac` |
| Multiplicative inverse | `0x000000000000000089abcdef012345670123456789abcdef1122334455667788` | `0x000000000000000077a03c15498943f1e174884492d38e2a9140e3533b154f69` | `0x0000000000000000000000000000000000000000000000000000000000000001` |

## Reference Implementation

```python
def mul_k(a, b):  # multiplication in K (a, b in [0, 2**64 - 1])
    r = 0
    for i in range(64):
        if (b >> i) & 1:
            r ^= a << i
    for i in range(126, 63, -1):  # reduce by Y^64 + Y^4 + Y^3 + Y + 1
        if (r >> i) & 1:
            r ^= ((1 << 64) | 0b11011) << (i - 64)
    return r

def mulfield(a, b):  # multiplication in E
    m = 2**64 - 1
    a0, a1, a2 = a & m, (a >> 64) & m, (a >> 128) & m
    b0, b1, b2 = b & m, (b >> 64) & m, (b >> 128) & m
    p0 = mul_k(a0, b0)
    p1 = mul_k(a0, b1) ^ mul_k(a1, b0)
    p2 = mul_k(a0, b2) ^ mul_k(a1, b1) ^ mul_k(a2, b0)
    p3 = mul_k(a1, b2) ^ mul_k(a2, b1)
    p4 = mul_k(a2, b2)
    # X^3 = X + 1 and X^4 = X^2 + X
    return (p0 ^ p3) | ((p1 ^ p3 ^ p4) << 64) | ((p2 ^ p4) << 128)
```

## Security Considerations

- **Ignored top 64 bits and malleability.** Because `MULFIELD` ignores bits 192–255 of its operands, contracts that read field elements encoded as 32-byte words (for example from calldata) MUST reject nonzero top 64 bits when canonical encoding is required; masking suffices before `EQ` comparisons.
- **Denial-of-service / gas pricing.** `MULFIELD` is a pure, fixed-width arithmetic instruction with no memory or state side effects. Its gas cost must be set high enough to prevent worst-case execution or L1 zkEVM proving DoS across client architectures, including hosts without hardware carry-less multiplication instructions.

## Copyright

Copyright and related rights waived via [CC0](../LICENSE.md).
