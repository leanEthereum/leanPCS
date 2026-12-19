# The PCS claim: leanPCS

What `crates/pcs_claim` implements: the EIP draft's PCS claim (`eip-draft_leanPCS.md`, "PCS claims"), its commitment
and its opening, for **leanPCS** (`pcs_claim::lean_pcs`), leanVM's 160-bit plain PCS (leanVM, branch
`lean-pcs-zk-for-free`, commit `7ded2a60`, `crates/lean_pcs`): the PCS of both lines since 2026-12-18, the membership
proof ([`membership/V5Z160.md`](membership/V5Z160.md)) and the recursion ([`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md)).
Both contracts check their claims declared in the transaction's frame of PCS claims (`evm_link::Item::DeclaredLeanClaim`).

**Version 1** (leanVM `c445e3d5`'s WHIR at 128 bits, Keccak-256 trees, 32-byte roots, `82 + 24 n`-byte claims,
`keccak256(claim)` payloads, the IV `keccak256(claim)` with the root re-sent as the proof's first two scalars, `λ`
combining `ood + λ value`) was the previous PCS; its Rust is removed (2026-12-18, [`HISTORY.md`](HISTORY.md)).
`formal/WhirBridge` states and proves it (`WhirBridge.Pcs.pcs_sound`, `ood_binding_rom`); the Lean vectors its tests
wrote (`formal/WhirBridge/Test/CheckPcs.lean`'s inputs) have no generator left.

## leanPCS

```
PCS_claim  = 0x01 || n (1 byte) || commitment (64 bytes) || point (24 * n bytes) || value (24 bytes)   # 90 + 24 n
commitment = root (40 bytes) || ood (24 bytes)
```

- `root`: the SHAKE256-320 Merkle root of WHIR's commitment to the `2^n` words (`16 <= n <= 32`): the `64` lanes
  Reed–Solomon encoded at rate `1/2`, a leaf the 64 words of a codeword position (their bytes, little-endian), a node
  the hash of its two 40-byte children.
- `ood = f(z)`, `z_j` the low 24 bytes of `keccak256("leanPCS-ood" || 0x01 || n || root || j)` (`ood_point`).
- **The opening**: leanVM `7ded2a60`'s transcript seeded by `SHAKE256-320(PCS_claim)` (five words, three zero words);
  its first challenge `ε`; one WHIR opening of `Σ_x (eq(point, x) + ε eq(z, x)) f(x) = value + ε ood` with leanPCS's
  query counts and fold grinds (`lean_pcs_verifier::config`: `287 / 288 / 289` first-level queries at `n = 24 / 26 / 28`,
  a grind before each fold challenge, 17 bits before each level's queries), every verifier message at `2^-160`. The
  proof is bytes: its scalars read from the front, its Merkle openings from the back.
- **The reference verifier** is `lean_pcs_verifier::verify` (a git dependency); this crate's prover emits the bytes
  leanPCS's own prover makes (`pcs_claim/src/lean_pcs/tests.rs`).
- **The frame's payload** is `K320(PCS_claim) = keccak256(PCS_claim || 0x00) || keccak256(PCS_claim || 0x01)[0..8]`,
  40 bytes: 320 bits from the EVM's one hash, collisions at `2^160`. `Item::DeclaredLeanClaim` packs the claim (a root
  as two words: its first 32 bytes, and a word whose top 8 bytes are its last 8), writes the suffix byte, hashes
  twice and compares with `FRAMEDATALOAD(1 + 40 j)` and the top 8 bytes of `FRAMEDATALOAD(33 + 40 j)`: 752 / 800 /
  836 gas a claim at `n = 24 / 26 / 28` (`tests/evm_lean_packing.rs`, `lean_gas_per_claim`).
- **One answer binds**: with leanPCS's table the level-0 lists are 171 / 86 / 58 (sharp Johnson; `listHi` 825 / 414 /
  277) at `n = 24 / 26 / 28`, so two members agree at `z` with probability `≤ 2^-173.6` a root tried at `n = 24`
  (`2^-175.5`, `2^-176.5` at 26, 28; with `listHi`, `≤ 2^-169.0`) (`V5Z160.md` §2; the argument below).
  `formal/` does not yet model leanPCS.

## Elements and variables

- An element `c0 + c1 X + c2 X^2` of `E = GF(2^192) = K[X]/(X^3 + X + 1)` (`c_k ∈ K = GF(2^64)`, each a 64-bit integer
  whose bit `j` is the coefficient of `Y^j`) is the 192-bit integer `c0 | c1 << 64 | c2 << 128`, big-endian, 24 bytes:
  the low 24 bytes of the EVM word `MULFIELD` takes (`pcs_claim::element_bytes`). `point` is its `n` coordinates in
  order, `point_0` first.
- **Well-formed**: `version = 1`, `n` in leanPCS's tables, exactly `90 + 24 n` bytes (`lean_pcs_verifier::PcsClaim::decode`).
- `f(x) = Σ_i f_i · Π_j (x_j if bit j of i is 1, else 1 − x_j)`, `f_i ∈ K` the `i`-th of the `2^n` committed words,
  bit 0 the least significant. In WHIR's terms the words are a stack of `64` lanes of `2^(n−6)` words, word `i` being
  word `i mod 2^(n−6)` of lane `i >> (n−6)`: `x_0 .. x_{n−7}` are the coordinates inside a lane and `x_{n−6} .. x_{n−1}`
  the lane's index, the order in which WHIR's prover reads a weight's lane tensors (`low[y] · scales[l]`) and its
  verifier evaluates a point of the stack. Tested against the formula written out
  (`lean_pcs::tests::the_variable_order_is_bit_j_for_x_j`).

## Why the out-of-domain answer binds

In the list-decoding regime a root does not bind one polynomial: the committed words are within the decoding radius
of a list of at most `L` codewords, so two openings of one root, made separately, could be of two polynomials of the
list. The answer at `z` singles one out. `z` is a random-oracle output of the root, so it is drawn after the list is
fixed; two distinct multilinear polynomials in `n` variables agree at a uniform point of `E^n` with probability at most
`n / 2^192` (Schwartz–Zippel), so the probability that two members of a root's list share an answer at `z` is at most
`C(L, 2) · n / 2^192`. An adversary trying `Q` roots succeeds with probability at most `Q · C(L, 2) · n / 2^192` (plus
the hash's collisions). `formal/WhirBridge` proves it for version 1 (`WhirBridge.Pcs.ood_binding_rom`: leanerVM's
certified lists, `L` from 87,315 at `n = 15` down to 3,564 at `n = 28`, at least 156 bits as `Q/ε`); with leanPCS's
sharp Johnson lists (171 / 86 / 58 at `n = 24 / 26 / 28`; `listHi` 825 / 414 / 277) it is `≤ 2^-173.6` a root tried
(`≤ 2^-169.0` with `listHi`), the worst at `n = 24`. Every claim opened against
`(root, ood)` is therefore of the one list member with that answer, and claims on one commitment may be opened,
aggregated and proven separately.
