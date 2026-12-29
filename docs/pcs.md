<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The PCS claim and leanPCS

What `crates/pcs_claim` implements: the EIP draft's PCS claim, its commitment and its opening, for **leanPCS**,
leanVM's 160-bit plain PCS (leanVM `10a632c8`, vendored in `crates/upstream`). Every commitment of both lines is a
PCS claim's commitment, made by `lean_pcs_prover` and checked by `lean_pcs_verifier` (the reference). The statement
of a list of claims and the proof frame: [`frame.md`](frame.md).

## 1. The claim

```
PCS_claim  = 0x01 || n (1 byte) || commitment (64 bytes) || point (24 * n bytes) || value (24 bytes)   # 90 + 24 n
commitment = root (40 bytes) || ood (24 bytes)
```

- **Elements.** `c0 + c1 X + c2 X²` of `E = GF(2^192) = K[X]/(X³ + X + 1)` (`c_k ∈ K = GF(2^64)`, bit `j` of the
  integer the coefficient of `Y^j`) is the 192-bit integer `c0 | c1 << 64 | c2 << 128`, big-endian, 24 bytes: the low
  24 bytes of the EVM word `MULFIELD` takes (`pcs_claim::element_bytes`, `lean_pcs_verifier::element_bytes`).
  `point` is its `n` coordinates in order.
- **Variables.** `f(x) = Σ_i f_i Π_j (x_j if bit j of i, else 1 − x_j)` over the `2^n` committed words `f_i ∈ K`,
  bit 0 the least significant. In WHIR's terms the words are 64 lanes of `2^(n−6)` words, word `i` being word
  `i mod 2^(n−6)` of lane `i >> (n−6)`: `x_0 … x_{n−7}` in-lane, `x_{n−6} … x_{n−1}` the lane
  (`lean_pcs::tests::the_variable_order_is_bit_j_for_x_j`).
- **Well-formed**: version 1, `1 ≤ n ≤ 32`, exactly `90 + 24 n` bytes (the draft's; `wire::well_formed`); version 1
  verifies `16 ≤ n ≤ 32`, leanPCS's tables (`PcsClaim::decode`). leanVM's claim bytes are the draft's: no conversion.
- **The commitment.** `root`: the SHAKE256-320 Merkle root of WHIR's commitment (the 64 lanes Reed–Solomon encoded at
  rate `1/2`; a leaf the 64 words of a codeword position, little-endian; a node the hash of its two 40-byte children).
  `ood = f(z)`, `z_j` the low 24 bytes of `keccak256("leanPCS-ood" ‖ 0x01 ‖ n ‖ root ‖ j)`
  (`lean_pcs_verifier::ood_point`). A stack's leading lanes may be committed alone: the commitment is the whole
  stack's (`pcs_claim::lean_pcs::commit_words`), its zero tail included.

## 2. The opening

leanPCS's transcript seeded by `SHAKE256-320(PCS_claim)` (`lean_pcs_verifier::claim_seed`: **the claim alone**, so
no Fiat–Shamir state needs to travel with it); its first challenge `ε`; one WHIR opening of
`Σ_x (eq(point, x) + ε eq(z, x)) f(x) = value + ε ood`. Every verifier message is at `2^-160`, a ground message after
its grind. Rate `1/2`, a 17-bit grind before every level's queries, a grind before each fold challenge; after level 0
the domain shrinks by 4 bits, later levels fold 5 variables (leanPCS's own shape, `crates/upstream/README.md`). The
tables at the sizes the membership proof opens (`lean_pcs_verifier::config`):

| `n` | queries a level | fold grind a level (bits) |
|---|---|---|
| 24 | 287, 96, 41, 26 | 16, 7, 8, 3 |
| 26 | 288, 96, 41, 26 | 15, 9, 10, 11 |
| 28 | 289, 96, 41, 27, 19 | 15, 11, 13, 4, 8 |

They are leanPCS's plain search (`crates/upstream/lean_pcs/verifier/tests/whir_table/search.rs`): a fold round's error
`(2L + exc)/|E|` ([Jo26]) and the sharp Johnson list `jl`. The proof is bytes: scalars from the front, Merkle openings
from the back. `pcs_claim::lean_pcs::open` (and `open_parts`, `open_owned`) makes one opening a claim; its
`Options` choose the lanes' shapes (zero, dense, runs of rows), whether the codeword is kept, and a commitment in
parts; every option gives `lean_pcs_prover`'s dense bytes (`src/lean_pcs/tests.rs`, `tests/lean_pcs_reference.rs`,
`tests/review_deployed_layouts.rs`).

## 3. Why one out-of-domain answer binds

WHIR takes no out-of-domain sample at its first commitment, so in the list-decoding regime a root binds a list of at
most `L` codewords, and two openings of one root, made separately, could be of two members. The answer at `z` singles
one out: `z` is a random-oracle output of the root, drawn after the list is fixed, and two distinct multilinear
polynomials in `n` variables agree at a uniform point of `E^n` with probability `≤ n/2^192` (Schwartz–Zippel). So an
adversary trying `Q` roots finds a list with two members sharing their answer with probability
`≤ Q · C(L, 2) · n / 2^192`, plus the hash's collisions. With leanPCS's sharp Johnson lists at level 0
(`L = 171 / 86 / 58` at `n = 24 / 26 / 28`; `params/leanvm_univariate_params.py`, `JL`) it is `2^-173.6`,
`2^-175.5`, `2^-176.5` a root; with leanerVM's coarser `listHi` (825 / 414 / 277, `LIST_HI`) `≤ 2^-169.0`.

Hence every claim opened against `(root, ood)` is of the one list member with that answer: **claims on one commitment
may be opened and proven separately, one opening a claim**, and the forward-compatibility upgrade by one
Schwartz–Zippel point gets a commitment that binds one table. (Soundness only: a masked commitment of the membership
proof must still be opened once, [`membership.md`](membership.md) §6.)

## 4. What is used of leanPCS, and what is not

- Used: `lean_pcs_prover` (commitments and openings, through `pcs_claim::lean_pcs`), `lean_pcs_verifier` (the
  reference verifier, `claim_seed`, `ood_point`, `PcsClaim`, the tables).
- Not used: leanPCS's own zero-knowledge layout (`lean_pcs_verifier::zk`: data in the even lanes' top halves, the
  rest uniform). The membership proof hides its witness by its own masked layouts
  ([`membership.md`](membership.md) §6); the recursion needs no zero knowledge.
- `n ≥ 16`: the membership index needs `2^14` rows at least; the recursion's stacks are `2^23` words at least.
- leanPCS's tables rest on [Jo26] and the sharp Johnson list. leanPCS's own theorems (extraction, completeness,
  zero knowledge of its layout) are proved in `formal/Proofs/leanpcs` (`LeanPcs.theorems_hold`; the construction:
  [`leanpcs/zk_for_free.tex`](leanpcs/zk_for_free.tex)); `formal/` proves this repository's protocols on them
  ([`formal/README.md`](../formal/README.md)).

## 5. Security split

Bits are the worst case over every adversary and every number of calls `T`, as `−log₂ sup min(1, ε)/T`. What Ethereum
enshrines is at about 160 bits: leanPCS (every verifier message `≤ 2^-160`, SHAKE256-320 trees `N²/2^320`; the Lean's
extraction bound `(Q + 2^15)/2^160 + (Q + 2^15)²/2^319`: 159.0 bits), the statement (`h40`, SHAKE256-320, collisions
about `T²/2^320`: 160.0 bits); the EIP draft's 32-byte dependency digest and leanVM's aggregation are at 128 bits (the
draft's "Why 40-byte hashes and a direct key"). The PIOPs above leanPCS are at about 155 to 157 bits (membership 157.3,
π1-rec4 155.98, π2 157.11, the recursion about 155.4): their openings' extraction the limit; every transcript is one
chain with a 40-byte state (`evm_link::chain`: SHAKE256's sponge with the domain byte `0x02`, [`frame.md`](frame.md)
§4), whose collisions cost about one bit ([`formal/README.md`](../formal/README.md));
the membership statement's Merkle tree is SHAKE256-320's (`h40`), collisions about `T²/2^320`.
