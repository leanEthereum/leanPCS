# The PCS claim: leanPCS

What `crates/pcs_claim` implements: the EIP draft's PCS claim (`eip-draft_leanPCS.md`, "PCS claims"), its commitment,
its opening and the statement of a list of claims, for **leanPCS** (`pcs_claim::lean_pcs`), leanVM's 160-bit plain PCS
(leanVM `10a632c8`, branch `lean-pcs-zk-for-free`, vendored in `crates/upstream`): the PCS of both lines since
2026-12-18, the membership proof ([`membership/V5Z160.md`](membership/V5Z160.md)) and the recursion
([`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md)). Each line's contract is the PIOP of a leanPCS proof frame and
returns `pcs_statement` of its claims ([`night/eipfaithful.md`](night/eipfaithful.md)).

The previous PCS, **version 1** (leanVM `c445e3d5`'s WHIR at 128 bits, 32-byte roots), is history
([`HISTORY.md`](HISTORY.md), "Removed lines"); `formal/WhirBridge` states and proves it.

## leanPCS

```
PCS_claim  = 0x01 || n (1 byte) || commitment (64 bytes) || point (24 * n bytes) || value (24 bytes)   # 90 + 24 n
commitment = root (40 bytes) || ood (24 bytes)
```

- `root`: the SHAKE256-320 Merkle root of WHIR's commitment to the `2^n` words (`16 <= n <= 32`): the `64` lanes
  Reed–Solomon encoded at rate `1/2`, a leaf the 64 words of a codeword position (their bytes, little-endian), a node
  the hash of its two 40-byte children.
- `ood = f(z)`, `z_j` the low 24 bytes of `keccak256("leanPCS-ood" || 0x01 || n || root || j)` (`ood_point`).
- **The opening**: leanPCS's transcript seeded by `SHAKE256-320(PCS_claim)` (`lean_pcs_verifier::claim_seed`);
  its first challenge `ε`; one WHIR opening of `Σ_x (eq(point, x) + ε eq(z, x)) f(x) = value + ε ood` with leanPCS's
  query counts and fold grinds (`lean_pcs_verifier::config`: `287 / 288 / 289` first-level queries at `n = 24 / 26 / 28`,
  a grind before each fold challenge, 17 bits before each level's queries; after level 0 leanPCS's own ladder, the
  domain shrinking by 4 bits then folds of 5, `crates/upstream/README.md`), every verifier message at `2^-160`. The
  proof is bytes: its scalars read from the front, its Merkle openings from the back.
- **The reference verifier** is `lean_pcs_verifier::verify`; every opening is `lean_pcs_prover`'s
  (`pcs_claim/src/lean_pcs/tests.rs`, `tests/lean_pcs_reference.rs`).
- **The statement** of `1 ≤ k ≤ MAX_PCS_CLAIMS_PER_STATEMENT = 16` claims (`evm_link::wire`; 16 provisional) is
  `pcs_statement(claims) = h40("leanPCS-statement", h40("leanPCS-claim", c_1) ‖ … ‖ h40("leanPCS-claim", c_k))`,
  `h40(tag, x) = keccak256(tag32 ‖ x ‖ 0x00) ‖ keccak256(tag32 ‖ x ‖ 0x01)[:8]`, `tag32` the tag then zeros to 32 bytes: 320 bits from the EVM's one hash,
  collisions at `2^160`. A contract packs each claim from its output words (a root as two words: its first 32 bytes,
  and a word whose top 8 bytes are its last 8), hashes it with its tag, then hashes the list
  (`evm_link::Item::Statement`; `tests/evm_statement.rs`, every vector of the draft in `tests/eip_vectors.rs`).
- **One answer binds** the root to one table (below). leanPCS's own theorems (extraction, completeness, zero
  knowledge of its zero-knowledge layout) are in `formal/LeanPcs`, vendored from leanVM.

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
the hash's collisions). With leanPCS's sharp Johnson lists at level 0 (171 / 86 / 58 at `n = 24 / 26 / 28`; `listHi`
825 / 414 / 277) it is `≤ 2^-173.6` a root tried at `n = 24` (`2^-175.5`, `2^-176.5` at 26, 28; `≤ 2^-169.0` with
`listHi`; [`membership/V5Z160.md`](membership/V5Z160.md) §2). `formal/WhirBridge` proves it for version 1
(`WhirBridge.Pcs.ood_binding_rom`, at least 156 bits as `Q/ε`). Every claim opened against
`(root, ood)` is therefore of the one list member with that answer, and claims on one commitment may be opened,
aggregated and proven separately.
