<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Membership: a zero-knowledge SHAKE256-320 Merkle membership proof (v5g)

A prover knows a leaf `x` and a depth-32 SHAKE256-320 Merkle path to a public `root`, and proves it in zero knowledge.
The proof is a leanPCS proof frame ([`frame.md`](frame.md)) whose PIOP contract runs the protocol below (deployed as
v5g: transcript `membership-v5g` on the PIOPs' one chain, `evm_link::chain`) and returns `pcs_statement` of three PCS
claims. The openings are leanPCS's plain WHIR as is; zero knowledge comes from what is committed (masked layouts) and
from random padding rows. Figures: `AGENTS.md`, "Numbers" (314 B, 25,567 gas). Code: `crates/membership/quotient`
(module `v5z`, the domain `half`, the circuit `circuit`), `crates/membership/evm` (the contract, `src/v5z.rs`).

Notation: `K = GF(2^64)`, `E = K[Y]/(Y³ + Y + 1)`, `Y³ = Y + 1 ∉ K`, `|E| = 2^192`. `n = 2^24` cells, `n' = n/2`.

## 1. Statement and circuit

- **Statement** (`quotient::statement`): `x`'s hash `xh = SHAKE256(tag32("membership-x") ‖ x)`, its first 80 bytes (one
  Keccak-f): the leaf its first 40 bytes, which are `h40("membership-x", x)`, and the tag `y` its last 40 (bytes `40 ..
  80` of the same call, not an `h40`: no tool may publish the 80 bytes as the leaf); a 32-step path from the leaf to
  `root`, each node `h40("membership-node", left ‖ right)`; and the frame's message `msg = h40("membership-msg", y ‖
  root)`, the one public value; `h40(tag, m)` the frame's SHAKE256-320 of `tag32 ‖ m` ([`frame.md`](frame.md)), `x` 32
  bytes, `y`, the siblings, `root` and `msg` 40: 34 hashes, one Keccak-f each (64- and 112-byte inputs), which a
  contract computes with EIP-8563's `KECCAKF1600`. Over `π` the Lean proves, each within about `T²/2^320` (160.0 bits;
  `Membership.Tree`, outside `EipFormal.theorems_hold`): the message binds `(y, root)`, the leaf binds `x` (a
  SHAKE256-320 collision), `y` binds `x` (a collision on bytes 40 to 79 of the permutation's output, `yCollision_le`),
  the tree binds the leaf at a given position, and composed, a witness's message equal to a consumer's, whose root is
  the tree's along the witness's directions from a 40-byte leaf `L`, has the consumer's `y` and root and the leaf `L`
  (`consumer_binds`); at the fixed Keccak-f[1600] this is SHAKE256's collision resistance, which no theorem bounds
  (Keccak-256's `2^128` let an attacker who inserts leaves forge a path). `L` must be a real leaf: an empty slot's
  filler must not be the leaf of a known `x`, and a path to a filler is a preimage of it, `2^320`. The tags cost nothing
  (constants in the circuit, one block still) and keep the three uses apart. Every other SHAKE256-320 call differs in
  length or tag: leanPCS's parents 80 (a node's `left ‖ right` untagged), its leaves 512 (level 0's 64 words) or `24 ·
  2^f`, `f ≤ 5`, and its claim seeds `66 + 24n`; the frame's statement has its own tag and an odd length; the
  transcripts' chains (membership's, π1's, π2's) are another sponge, their domain byte `0x02` ([`frame.md`](frame.md)
  §4), whatever their lengths. `msg` is 40 bytes, within EIP-8141's `32 ≤ m ≤ 64`; a consumer holds `root` and `y` and
  recomputes it ([`frame.md`](frame.md) §5).
- **What stays below 160 bits.** The statement's hashes are at 160 (`y` too: two `x` with one tag are a collision on 320
  bits of one permutation's output, and hitting one of `N` given tags a guess of `x`, `2^256/N`); the PIOP is at 157.3
  bits and its zero knowledge at 156.2 (§4, §6.7); the EIP draft's 32-byte dependency digest and leanVM aggregation's
  128-bit target are below them (the draft's Security Considerations). **A consumer must store and compare the 40-byte
  root whole**: keying known roots by `keccak256(root)` or truncating the root to `bytes32` brings the tree back to
  `2^128`.
- **Rows** (`circuit::membership`): four cells `X, Y, C, V` and one gate **`V = Y + C + X·C`**; on bits
  `Y ⊕ (C ∧ ¬X)`: Keccak's χ with `(X, Y, C) = (a[x+1], a[x], a[x+2])`, an XOR with `(0, a, b)`, a NOT with
  `(0, 1, a)`. A free input bit is a row whose three inputs are wired to its own output (`v = v + v + v²`, so
  `v² = v`); every other row reads constants or earlier rows, so every cell is a bit. 3,899,810 rows of `2^22`.
- **Public values**: `msg` as five pinned `K`-words (`Statement::words`), each packed from its 64 bits by 63 Horner
  rows `(X, Y, C) = (3, b, acc)`, `V = b + 2·acc`.
- **Anchors**: the first 8 rows, `(0, 0, c)` for the five words and the constants `0, 1, 3`; the pin fixes the
  anchor's `V` cell (`pinned_cell(k) = 4k + 3`) and its gate gives `C_k = V_k`, `C_k` on the value's cycle.
- **Padding rows**: the 294,494 rows past the circuit (at the end of the rows' set) are random: `X, C, Y` uniform in
  `K`, `V = Y + C + X C`, every cell a fixed point of the wiring (`half::padded_sigma`). They make the revealed
  values uniform (§6.6).

## 2. The half domain

`S(x) = x² + x` maps the cells' subspace `span(β_0 … β_23)` (Cantor basis, `β_0 = 1`) two to one onto
`T' = span(β_0 … β_22)` (`n'` points); the rows are `R' = span(β_1 … β_22)`, `γ = β_23`. The witness is two columns
over `T'` of degree `< n'`, placed so the copy slot holds the gate's two factors (`half::cell_at`, `half::column`):

  `X = ũ(y)`, `Y = ṽ(y)`, `C = ṽ(y + 1)`, `V = ũ(y + 1)`,  `y = point(2r) ∈ R'`.

A `ũ`-position is labelled `y`, a `ṽ`-position `y + γ`; `σ_u(y)`, `σ_v(y)` are the labels of the successors on the
wiring's cycles of the cell at `y` and of the `ṽ`-cell at `y + 1` (the index). `S_u = y + σ_u`,
`S_v = y + 1 + γ + σ_v`, `D_u = (α + y)(α + σ_u)`, `D_v = (α + y + 1 + γ)(α + σ_v)`. `Z'`, `Z_{R'}` vanish on `T'`,
`R'`; `Z_{R'+1}(y) = Z_{R'}(y + 1)` (zero on `R' + 1`, the nonzero constant `Z_{R'}(1)` on `R'`); `Z_{P'}` vanishes on
the pins' points (`ũ`-positions on `R' + 1`), `v` the public values' interpolant there.

## 3. Commitments, identity, claims

**Tables** (each a PCS claim's commitment, [`pcs.md`](pcs.md)):

- `W` (`2^26` words): `(ũ, ṽ)`'s coefficients (`2^24`) in the masked layout (§6.2), data at `h = 1, a = 0`.
- the index (`2^24`): `(σ_u, σ_v)`'s coefficients, public; its root is a constant of the contract's code (one
  contract a circuit). `Index::new` asserts the pole condition (§5) and that the `b` correction's
  denominator is a nonzero quadratic in `α` (completeness).
- `T` (`2^28`): `q = A_0 + ζ A_1` and `P = y h = B_0 + ζ B_1`, `ζ = Z' y`, in the kernel layout with partner lanes
  (§6.3). Bits 0–19 the coefficient's 0–19, 20 limb bit 0 (weight `Y²`), 21 limb bit 1 (weight `Y`), 22 `a` (lane
  bit 0, folded first), 23–25 the coefficient's 20–22, 26 the digit, 27 the kind; data at `a = 0` in the limb slots
  `(0,0), (1,0), (0,1)` (`c_0, c_2, c_1` of `c_0 + c_1 Y + c_2 Y²`).

**The identity** (gate and pins merged by the fixed `Y³`):

  `Z' q = h D_u D_v + ũ S_u D_v + ṽ⁺ S_v D_u + Y³ [ (Z'/Z_{P'}) (ũ + v) D_v + Z_{R'+1} G ]`,  `Σ_{T'} h = 0`,

`ṽ⁺(y) = ṽ(y + 1)`, `G(y) = ṽ(y) + ũ(y + 1) + ṽ(y + 1) + ũ(y) ṽ(y + 1)` (the gate error). Degrees: right side
`< 3n'`, `q < 2n'` (two digits), `h ≤ n' − 2`. The honest `q`'s coefficient `n'` is cancelled by the `b` correction:
`b D_u D_v` added to `q`'s values, `b ∈ E` solving `b((D_u D_v)_{n'} + c_u c_v) = q_{n'} + q_{2n'}`, `B_1 = b`
(the index keeps the denominator's three scalars; completeness error `≤ 2/|E|`).

**Transcript** (`quotient::transcript`): the PIOPs' one chain (`evm_link::chain`, [`frame.md`](frame.md) §4: SHAKE256's
sponge with the domain byte `0x02`, so no chain input is a SHAKE256 input), its state 40 bytes. The seed is the chain's
state of the label `"membership-v5g" ‖ IV ‖ resolved claim (74)` (128 bytes), the IV the chain's state of
`"membership-iv-v5g" ‖ index root (40)`, a constant of the contract. A step hashes the state and the
stream's bytes sent since the last challenge, as the frame's transcript holds them (a root's 40 bytes, a scalar's 24);
its challenge is the new state's last 24 bytes, a second one the rate's bytes `40 .. 64`. Order: `W`'s root → `α` →
`T`'s root → `s` → `X, C, S, next_u, next_v` → `t, r` (one step): messages of 128, 80, 80 and 160 bytes, 5
permutations. The contract computes it with EIP-8563's `KECCAKF1600` (§7). A 40-byte root rides the verifier's scalars
as two (its first 16 bytes as a 128-bit number, then 24). Revealed at `s`: `X = ũ(s)`, `C = ṽ(s + 1)`,
`S = ũ(s + 1) + ṽ(s)` (the gate reads `Y`, `V` only through `S`), `next_u = σ_u(s)`, `next_v = σ_v(s)`.

**Claims** (one PCS claim each, one opening each):

- **witness**, on `W` at the conic point `(c_0, p_1 … p_22, c_23)` (`p` the coordinates of `s`, embedded at
  `h = 1, a = 0`), `c_23 = t`, `c_0 = (t + s)/(1 + t + s)`: it reads
  `N' [(1 + t²) X + t² C + (t + t²) S] / (1 + t + s)`. The claim is a function of `X, C, S` alone iff
  `c_23 = s + c_0/(1 + c_0)`; on that conic, with `t` drawn after the revealed values, the coefficients
  `(1,0,1), (0,0,1), (0,1,1)` in the basis `(1, t, t²)` are independent, so a wrong triple makes a nonzero quadratic
  in `t`: binding error `≤ 2/|E|`.
- **wiring**, on the index at `s` with coordinate 23 `= r`: `(1 + r) next_u + r next_v`.
- **copy**, on `T` at `s`'s coefficient coordinates, the limbs' fixed coordinates, `a = 0`, digit coordinate
  `ζ(s)/(1 + ζ(s))`, kind coordinate `k_s` with `k_s/(1 + k_s) = (D_u D_v)(s)/(s Z'(s))`: it reads
  `Z'(s) q(s) + ((D_u D_v)(s)/s) P(s)` up to a public scale, and the verifier sets its value to
  `rest(s) = X S_u D_v + C S_v D_u + Y³[(Z'/Z_{P'})(X + v) D_v + Z_{R'}(s + 1) G(s)]`, `G(s) = S + C + X C`.

The verifier (`v5z::verifier::reduce`, generic in its scalar: the same code records the contract) makes one batched
inversion and rejects degenerate coins: `s = 0`, `Z'(s) = 0`, `1 + ζ(s) = 0`, a kind ratio of 1, the witness and
wiring claims' denominators `1 + Ŵ_k(s)`, the pins' `s + p_k`, `1 + t + s = 0`. It does not reject `s ∈ K`
(soundness does not need it; zero knowledge counts it).

## 4. Soundness

Fix `W`, `α`, `T`; extract (one table a commitment, by unique decoding at level 0, [`pcs.md`](pcs.md) §3) `ũ*, ṽ*`
(`W`'s data positions), `q*`, `P*` (`T`'s limb slots at `a = 0` read through the claim's fixed limb weights, limb
`(1,1)` included; `a = 1` is never read), and the index.

1. **The witness claim** binds `X, C, S` to `ũ*, ṽ*` (`2/|E|`); the wiring claim binds `next_u, next_v` (`1/|E|`).
2. **The copy claim**: with `I = y Z' q* + (D_u D_v) P* + y · rest` (characteristic 2) the claim holds iff
   `I(s) = 0`; `deg I ≤ 4n'`: `≤ 4n'/|E| ≈ 2^-167`.
3. **The sum, by the layout**: `I ≡ 0` at `y = 0` gives `(D_u D_v)(0) B_0*(0) = 0`, so `B_0*(0) = 0` unless `α` is a
   label of `0` (`4/|E|`); `h* := P*/y` has `Σ_{T'} h* = 0`, and the identity holds as polynomials.
4. **The copy round.** On `T'` the identity fixes `h*`, and `Σ_{T'} h* = A(α) + Y³ B(α)`,
   `A = Σ_c (w(c) + w(σ⁻¹c))/(α + ℓ(c))` (the copies; residues in `K`),
   `B = Σ_r ε_r / (D(X_r) D(C_r)) + Σ_k π_k / D(V_k)` (the gate errors `ε_r = Z_{R'}(1) G(y_r)` on all rows, the pin
   errors `π_k`; `D(c) = (α + ℓ(c))(α + ℓ(σc))`). `1, Y³` are `K(α)`-independent, so `A + Y³ B ≡ 0` iff `A ≡ 0`
   (every copy) and `B ≡ 0`; otherwise it vanishes for fewer than `n + d` values of `α` (`d` double-pole labels),
   `≤ (2n + d)/|E| ≈ 2^-167` with `α` a label. `B ≡ 0` forces every gate and pin under the pole condition (§5).

The masks do not enter soundness: the claims read data positions only. The openings are at `2^-160` a verifier message.
**The PIOP's rounds**, as the Lean charges them (each challenge a fresh chain answer, `2^128` digests a value of `E`;
`t` and `r` the last step's rate answer's bytes `16 .. 40` and `40 .. 64`, `2^896` rate blocks a value; a round's bad
set times the words the commitments absorbed before it can be read as: two a commitment, the sole candidate of the word
under its root (unique decoding at leanPCS's level 0) in each of the word's two readings,
[`formal/README.md`](../formal/README.md)): `α` at most `3 · 2^24 + 4` values (step 4) with `W`'s words, `s` at most
`2^25` (step 2) with `W`'s and `T`'s, `t` two (the conic) and `r` one with both: `2^-164.19` a call, `s` the dominant
round. The conic is not the limit (`2/|E|` a try): a second conic check would buy nothing. A state of the transcript
reused costs a 320-bit collision (`2^-319` a pair). Bits here are the worst case over every adversary and every number
of calls `T`, as `−log₂ sup min(1, ε)/T` (`T` the game's calls: `Q + 2^30.25`, the index's honest opening included): the
Lean proves `ksBound` at **157.3 bits**, the four extractions' `4 · 2^-160` a call (three openings and the index) the
limit; the frame's `h40` collision (one SHAKE256-320 call, `T²/2^320`) is charged there too
([`formal/README.md`](../formal/README.md)). The statement's `h40` at 160.0 bits ([`frame.md`](frame.md) §4).

## 5. The pole condition (P5z)

**Owned edges** (`half::owner`, `half::edges`): the edge of a cell `c` is `c → σc`; row `r`'s term owns the edges of
its `X` and `C` cells (the slot's two factors); pin `k`'s term owns its `V` cell's edge; no other edge is owned. A term
has a pole at `ℓ(x)` of multiplicity `μ_t(x) = [t owns in(x)] + [t owns out(x)] ∈ {0, 1, 2}`; partial fractions in
`K(α)` are unique, so `B ≡ 0` iff at every cell `x`, with `s`, `t` the owners of `in(x)`, `out(x)`:
(R1) `ε_s ρ_{s,x} + ε_t ρ_{t,x} = 0` if both are owned by different terms; (R1′) `ε_t ρ_{t,x} = 0` if only one is
owned; (R2) `ε_t ρ_{t,x} = 0` at order 2 if `s = t` (a double pole); `ρ_{t,x} ≠ 0` the reduced denominator at
`ℓ(x)`.

**Peeling**: start with `Z = ∅`; while at some cell exactly one term outside `Z` owns `in(x)` or `out(x)`, add it.
**(P5z)**: the peeling ends with every term in `Z`. **Theorem**: under (P5z), `B ≡ 0` forces every `ε_r` and `π_k` to
zero (by induction along the peeling, each added term's equation reduces to `ε_t ρ_{t,x} = 0`). Equivalently (by
cycles, `half::seeded`): every component of the graph of cycles and terms that holds a term has a cycle with an
unowned edge or a cell whose two edges have one owner. The smallest failure: two rows with `X_r ↔ X_s`, `C_r ↔ C_s`
have one denominator and `ε_r = ε_s` cancels for every `α` (`Index::new` refuses it).

**On the membership circuit** it holds by structure (a row's output cycle holds its unowned `V` cell; the zero, one
and three cycles and the anchors' chains seed the constants; padding rows are fixed points, double poles): `half::peel`
resolves all 4,194,312 terms (rows and pins), `d = 588,996`, `half::seeded` agrees, and `Index::new` asserts it
(`v5z::circuit::pole_condition_holds`).

## 6. Zero knowledge over plain WHIR

### 6.1 What a plain opening reveals

A table `f ∈ K^{2^n}` (`d = n − 6` in-lane bits; lane `s` the polynomial `L_s` in the NTT's novel basis) opened at a
claim point `P` (weight `eq(P, ·)`): (V1) the value `f(P)`; (V2) level 0's six round polynomials on the lane bits, each
a sum of `eq(c^lane, ·) φ_c` with `φ_c(u) = f(c^in, u)`; (V3) level 0's rows at the query positions `Q` (`|Q| = 345`),
row `π` = `(L_s(y_π))_s`; (V4) everything else, a function of `f_1 = Σ_s eq(α, s) L_s` (the lanes folded) and the coins;
(V5) level 0's Merkle data. (V1)–(V3) and `f_1` are `K`-linear in `f` for fixed coins; unmasked each leaks.

**Lemma 2 (coupling).** If for every data difference `δ` with `δ(P) = 0` there is a mask difference `ρ` with
`V(embed(δ) + ρ) = 0`, then `R ↦ R + ρ` (a bijection of uniform masks) makes the views of two data with the same
claim value identical. So each theorem below is a construction of `ρ`, outside a set `Bad` of coins.

### 6.2 `W`: the masked layout (Theorem 1)

Two more variables: `h` (the top in-lane bit; data at `h = 1`, the half `h = 0` random) and `a` (lane bit 0, **the
first variable WHIR folds**; data at `a = 0`, lanes `a = 1` random). A claim `D(p) = v` becomes `f(P) = v` at
`P = (p_{<d−1}, 1, 0, p_{≥d−1})`.

**Theorem 1** (one opening a commitment, the claim point and data fixed independently of the mask): except for coins
in `Bad`, the views for `D, D'` with `D(p) = D'(p)` are identical; with (V5) in the random-permutation model the
openings are within `ε_Bad + ε_ROM`.

**Lemma 3** (the construction), in two stages. With `c_u = eq(α, u)`:
- **Stage 1** (`f_1`'s data half and (P), the claim's round polynomials): `Σ_u c_u B_u = 0` is solved coefficientwise
  in three `a = 1` lanes whose weights are a `K`-basis of `E` (N1); the free moves `ν ⊗ H` (`ν` in the 29-dimensional
  `K`-relations of `eq(α_B, ·)`, `H(P^{x'})` onto `E`: N2) span the annihilator of `{eq(φ^t(α_B), ·)}_{t<3}` (Lemma
  4c), which sets the five values (P) asks when `eq(R'_0 … R'_4, ·)` are independent modulo those (N3). `a` folded
  first is what makes (P)'s last line end at `α_B`, where stage 1 already holds.
- **Stage 2** (the rows and `f_1`'s random half): each lane's `h = 0` half interpolates the rows' prescribed values at
  the `|Q|` points (degree `< |Q|`), three basis lanes solve `Σ c_u A_u = 0`.

**Lemma 4** (tools): (a) a `K`-linear map `x ↦ (Σ x_n e_k(n))_k` is onto `E^m` if the `3m` Frobenius conjugates
`φ^t(e_k)` are `E`-independent; (b) **separation**: `eq(p_1, ·) … eq(p_M, ·)` are independent if each `p_i` has a
multilinear product of factors `(t_b − κ_b)` nonzero at `p_i` and zero at the others; (c) the `K`-relations `N` of a
spanning family `w` have `N ⊗ E` = the annihilator of `φ^t(w)`, `t < 3`.

**The bad set**: every condition is "a coordinate of `α` not in `K`" (`2^-128` each) or "`x ≠ φ^t(y)`" (`3 · 2^-192`):
`ε_Bad` below about `2^-125`, given (N2) at the claim point (true for the membership points unless a rational function
of `s`, `t` lands in `K`). **What does not work**: `a` folded last (rounds 1–5 reveal five partial evaluations of the
data); the limb kernel instead of `a` (one `E`-value leaks); no `h` (rows show data lanes); no `a` (`f_1`'s data half
has no free part).

### 6.3 `T`: the kernel layout with partner lanes (Theorem 5)

A table whose claims read some bits with **fixed weights** has free room: `T`'s two limb bits (read with `Y²`, `Y`)
and `a`. Per lane group `g` and in-lane position the eight slots `(f, a)` get a mask in
`N = {k : Σ w(f, a) k(f, a) = 0}` (dimension 5: a multiple `μ κ` of the one `K`-relation `κ` of the limb weights on
the `a = 0` slots, the four `a = 1` slots free). Every claim with these constants reads the data alone. Constants'
conditions: (C1) the limb weights span `E` (one relation `κ`); (C2) `⟨X(y), κ⟩ ≠ 0` at every value of the limb
polynomials on the encoding domain (the order `(Y², Y)` meets it, `(Y, Y²)` fails: `mask::tests::limb_basis_search`,
`the_layout_constants_meet_k3a`).

**Theorem 5**: as Theorem 1 for this layout. **Lemma 6**: stage 1 solves `f_1` modulo `E κ` and (P) with `N'`-masks in
three groups (a `3 × 3` determinant over `E` nonzero, `≤ 3/|E|`); `N_κ` is invisible to the claim's whole sumcheck (it
reads `⟨e_P, κ⟩ = 0`) and plays `h`'s role; stage 2 interpolates every row by `N_κ` masks (degree `< 2^r`) and fixes
`f_1`'s `κ`-part. `T` at `2^27` is not possible by masks: the data's density is at most `3/8` (the claim reads one
`E`-value of `2^F` slots of `F` fixed bits, and a Boolean partner bit halves it again).

### 6.4 The pruned masks (Theorems 1′, 5′)

The deployed prover draws its masks from a smaller space `M'` (`quotient::v5z::layout`, `pcs_claim::mask`): only the
lanes the constructions use carry masks. Lane `a + 2g`; partner groups `G = D ∪ S`, `D = {0, 1, 2, 3}` dense,
`S = {4, 8, 16, 17, 18, 19}` in short runs of `R = 2^{r+3} = 4096` positions (`r = 9`: `2^r > |Q| = 345`, room to
interpolate the opened rows and one unopened row's, §6.5; the constructions use `2^r` positions of the run, the
rest a margin).

- `W` (`layout::masked_witness`): data lanes' `h = 0` halves uniform at `x < R`; partner lanes of `D` uniform (`h = 0`
  at `x < R`); of `S`, `h = 0` at `x < R` and `h = 1` at `x < 64`; the 22 other partner lanes zero: 42 of 64 lanes
  nonzero.
- `T` (`layout::kernel_masks`): dense in the groups `D`; at `x'' < R` at `a = 0` of the groups `4 ..= 24` (the data's
  and `B_1`'s) and at `a = 1` of `S`; nothing at `a = 0` of the groups `25 .. 31` (no data; masked if
  `layout::MASK_EMPTY_GROUPS`, off as deployed) nor at `a = 1` of the 22 groups outside `G`: 35 lanes nonzero.

**Lemmas 3′, 6′** are Lemmas 3 and 6's stages on these lanes: (N1′) `{c'_g}_{g ∈ D}` spans `E` (the 2-cube on lane bits
1, 2: fails only if `α_1` or `α_2 ∈ K`); stage 2 uses each nonzero lane's own short run; zero lanes have zero rows in
both worlds. **(N3′) by triangular separation** (Lemma 4b on a subset): in the order `φ(α_B), φ²(α_B), α_B, R'_4, …,
R'_0`, the products `(t_5 − P_5)(t_1 − α_1)(t_2 − φ²α_2)`, `(t_5 − P_5)(t_1 − α_1)`, `(t_5 − P_5)`, `(t_4 − P_4)`, `(t_3
− P_3)`, `(t_2 − P_2)`, `(t_1 − P_1)`, `1` are supported in the groups `{0,1,2,3,16,17,18,19}`, `{0,1,16,17}`, `{0,16}`,
`{0,8}`, `{0,4}`, `{0,2}`, `{0,1}`, `{0}`, each nonzero at its point and zero at the later ones: their union is exactly
`G` (which is how `S` was chosen). The conditions are a subset of the full layouts' (`α_0, α_1, α_2 ∉ K`, (N2)) plus a
few dozen distinctness conditions (`2^-190`-type): the same `ε_Bad`. Five partner groups, or the 3-cube of eight, fail
(`five_partner_groups_are_too_few`, `a_three_cube_of_partner_groups_does_not_separate`).

### 6.5 The Merkle hybrid (V5)

Keccak-f[1600] is a random permutation. Replace every unopened leaf's sponge chain by uniform strings and program the
opened ones; the real and hybrid openings differ only if the distinguisher queries the permutation on an unopened
row's absorbed block, so that block must be uniform given the view. A leaf lists its row from lane 0
(`SHAKE256-320(L_0(y) ‖ … ‖ L_63(y))`), so its first block (17 words, SHAKE256's rate) is lanes 0..16. It holds the
same 14 masked lanes in `W` and in `T`: `a = 0` of the groups 0..8 and the partner lanes of the groups 0..4 (the
block's three other lanes are zero).

**The unopened row.** The view puts one relation on the row at an unopened position `π`: the row folds to `f_1`,
`Σ_s c_s L_s(y_π) = f_1(y_π)` (`c_s = eq(α, s)`: three `K`-equations). Given the view the row is uniform on the
relation's solutions in the masked lanes (42 words less 3 in `W`, 35 less 3 in `T`): Lemma 3′ or 6′ with `δ = 0` and
one more query `π` prescribes a shift `τ` of the row on every masked lane but stage 2's three basis lanes, whose words
the relation gives. At `δ = 0` stage 1 is empty and stage 2 writes short runs alone (`2^r > |Q| + 1`), so the basis
lanes are any three masked lanes whose weights span `E`. The words of a set of lanes are then uniform given the view
when three masked lanes outside it span.

**The first block.** `a = 0` of the groups 20..23 (lanes 40, 42, 44, 46, in the leaf's third block) span `E`: their
weights are `(1 + α_0) α_3 (1 + α_4) α_5` times the 2-cube on lane bits 1, 2, as (N1′)'s (it fails only if `α_1` or
`α_2 ∈ K`, or the factor is zero). So the first block's 14 masked words are uniform given the view, in `W` and in `T`:
`2^-896` a call and a leaf (the first two blocks' 24 masked words are uniform too). Given the row's other words as
well, the relation is on the block, 11 words free: `2^192 · 2^-896`.

**The Lean** proves another form of the hybrid ([`formal/README.md`](../formal/README.md), "The Merkle hybrid"): after
SHAKE256-320's transfer to a random oracle a leaf's digest is the oracle at its whole row, and 17 words of an unopened
row are uniform given the view wherever they are in the leaf (`W`'s data lanes 30, 32, …, 62, `T`'s lanes 0, 2, …, 32).
The form above, from the first sponge block, is argued here and tested (`pcs_claim::mask`), not proved.

### 6.6 The revealed values

`(X, C, S)` is uniform on `E³` given the statement, by the padding rows, in one stage. A padding row `r` holds
`ũ[2r] = X_r`, `ṽ[2r] = Y_r`, `ṽ[2r+1] = C_r`, `ũ[2r+1] = V_r = Y_r + C_r(1 + X_r)`; with `a, b = L_{2r}(s),
L_{2r+1}(s)` (`L_j(s + 1) = L_{j⊕1}(s)`), a `C` word moves `(X, C, S)` by `((1 + X_r) b, a, (1 + X_r) a + b)`, affine
given the `X` and `Y` words. Over the 294,494 rows' `C` words the map is onto `E³` (rank 9 over `K`) for `s ∉ K`, but
for `X` words in a set of probability about `|K|^{9 − rows}`: by the two lemmas of the hiding argument (Lemma A: a
`K`-linear map `e ↦ Σ e_i g(i)/(σ + τ_i)` is onto iff the third divided differences of `τ^k g` span; Lemma B: that
fails iff a nonzero quadratic relation `Σ ℓ_j(τ_i) g_j(i) = r(τ_i)` holds at every row, which fixes the `X` words).
`ε_rev ≤ 2^-128` (`s ∈ K`) plus that term. `next_u, next_v` are public functions of `s`; the claims' values are
functions of the revealed values and the coins. Checked at full size (`tests/v5z_hiding.rs`: rank 9 and the closed
forms against the prover; `v5z::tests::revealed_values_are_uniform_by_the_padding_rows`).

### 6.7 The proof's zero knowledge

The simulator, in transcript order: `W`'s root (uniform, by the hybrid); `α`; `T`'s root likewise; `s`; the revealed
values (uniform); `t, r`; the claims; then each opening run honestly on a table with that value. The witness
claim's point lies on the conic; Theorem 1's bad coins are genericity conditions it meets as an independent point
does (only (N2), on in-lane coordinates, concerns the point). The bound: per proof, the honest prover's own challenges
in a degenerate set (a level-0 fold coordinate in `K`, `α` a label, `s` near `sNear`, `t = 1`):
about `2^-123.2`; per call `2^-166`, mostly `α ∈ alphaBad` and `t = 1`, which the first step charges on every call by a
union (`2^-168` a call), and an input of the prover guessed ahead of it. The Lean proves zero knowledge in the
random-permutation model, for uniform coins, given `wiringCheck`, at `28/2^128 + (Q + 2^35)/2^166 + (Q + 2^90)²/2^397`,
**156.2 bits** over the game's calls (`T = Q + 2^33`), `2^-123.2` a proof: every other degenerate challenge of the
honest proof charged once, at its own draw (one proof, a proof after calls; [`formal/README.md`](../formal/README.md)).

- **Each masked commitment is opened exactly once.** A second opening of `W` or `T`, or a batching of its claim with
  another, shows `2|Q|` rows and two folds: outside Theorems 1 and 5, and may leak the witness. The API enforces it:
  `Tables` is opaque and not `Clone`, `verifier::open` takes it by value and opens `W` and `T` once each,
  `quotient::opening::open_once` is crate-private, the deterministic `prove_with_seed_insecure` is for tests and
  benchmarks only (a chosen or repeated seed breaks zero knowledge).
- **Randomness**: masks and padding words come from ChaCha12 keyed by a Keccak-256 KDF of an OS seed, the label and
  the cells' digest (`prover::Randomness::derive`): deployed zero knowledge is computational; the statistical
  statement needs true randomness.

## 7. The contract

`crates/membership/evm`: the recorder runs `v5z::verifier::reduce` on a symbolic scalar and `evm_link` compiles the
graph to straight-line code (6,121 B). The transcript's chain runs on EIP-8563's `KECCAKF1600` (`evm_link::sponge` with
the chain's domain byte: the name and the IV constants of the code, the stream absorbed from calldata, the first block
copied into a 200-byte state, later blocks XORed in, the padding a constant; the chain's state, the first 40 bytes,
stays there from one step to the next; `r` read from the last step's rate, which no later hash overwrites: 5
permutations a proof; the statement's `h40`s another 19). **Input** (274 B, no selector): the resolved claim (`32, 40`,
`piop ‖ bytes(12)`, `msg`; 74 B), then the stream as sent: `W`'s root (74..114), `T`'s (114..154),
`X, C, S, next_u, next_v` (154..274). It reverts on another length, on value, on lengths other than `32, 40`, on a
nonempty `piop_key`, on a degenerate proof; it returns `pcs_statement` of `W`'s, the index's and `T`'s claims.

## 8. Tests

- `quotient` (`cargo test --release -p quotient`): `statement_known_answer` (the statement's bytes, from Python's
  `hashlib`), `circuit::tests::h40_matches` (the circuit's `h40` at every tag), `claims_hold_for_a_witness` (true
  claims, verified openings, swapped openings and each changed revealed value fail),
  `absorbed_errors_fail_the_copy_claim` (cheating provers absorbing gate, pin, copy or padding errors into `h` or `P`;
  the negative control refused by `Index::new`), `the_tables_are_laid_out` (masks where §6.4 puts them, zero lanes
  zero), `the_openings_rows_carry_the_masks`, `a_degenerate_copy_denominator_is_rejected`, `proofs_are_pinned`; `half`'s
  pole tests (the closed pair cancels, `membership()` peels); `tests/v5z_hiding.rs`; ignored at full size:
  `completeness_on_membership`.
- `pcs_claim::mask`: Lemmas 3, 6, 3′, 6′ on real leanPCS encodings (the view cancelled: `f_1`, every opened row, the
  round polynomials and the claim zero; `ρ ∈ M'`), at `2^18`–`2^22` and, ignored, at `2^26` and `2^28`;
  the whole opening's inventory equal at the same coins but for level 0's siblings; an unopened row's first block
  (and first two) moved by any `τ`, its one relation; Lemmas 3′, 6′ at the coins of real proofs.
- `evm` (`v5z_tests.rs`, `adversarial.rs`): the contract = the Rust verifier on every input byte flipped (bits 0 and
  7), the honest frame accepted with exactly its `limits.execution` and its statement proven by the three real
  openings (`lean_pcs_verifier`); every statement, `msg`, key and transcript byte, the lengths, degenerate proofs
  rejected; random inputs; the gas walk; bytecode pins; a consumer (`a_consumer_recomputes_the_message`: the root
  from storage, `y` from calldata, `msg` by `KECCAKF1600`, the real frame's claim rebuilt); `gas_report` (ignored).
