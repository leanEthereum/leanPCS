# Membership v5z: the half domain, zero knowledge over plain WHIR

The membership proof of [`V5.md`](V5.md) (half domain, linear copy argument) made **statistically zero knowledge
with plain WHIR openings**: the openings are leanVM's WHIR as is, and no wrapper or client-side proof is zero
knowledge. Zero knowledge comes from what is committed (masked layouts, [`../ZK_PLAIN_WHIR.md`](../ZK_PLAIN_WHIR.md))
and from random padding rows. Same statement and circuit as [`PROTOCOL.md`](PROTOCOL.md).

Status: design and proofs on paper; the layouts' constructions are checked in code at full size
(`pcs_claim::mask`); the prover is prototyped (`examples/v5_timing.rs`, `MASK=m4`/`m5`). The companion notes:
[`V5Z_POLES.md`](V5Z_POLES.md) (the pole condition), [`V5Z_HIDING.md`](V5Z_HIDING.md) (the revealed values'
uniformity), [`../LEAN_V5Z_PLAN.md`](../LEAN_V5Z_PLAN.md) (the Lean port).

| | today | v5z |
|---|---|---|
| prover, 4 threads (h3) | 1.83 s | 1.85–2.0 s (prototype `MASK=m2`; the optimized `m5` being measured) |
| tables | `W` `2^24`, `T` `2^28` | `W` `2^26` (masked), `T` `2^28` (kernel layout with partner lanes) |
| claims | 3 | 3 |
| revealed elements | 6 | 8 (**+3,072 gas** at 64 a byte) |
| zero knowledge | over a zero-knowledge PCS (ZK-WHIR) | over plain WHIR |

**Why `T` is `2^28` and not `2^27`.** Masking a table needs, besides masks inside every lane (for the opened rows),
randomness the claim does not read, in lanes the first fold mixes (for `f_1` and the claim's round polynomials): a
lane coordinate the claim fixes. `T`'s claim reads its kind and digit bits with weights that depend on `s`, so the
only fixed bits are the limbs' (in-lane), and a lane bit `a` must be added. A third fixed bit from the digit (`T` at
`2^27`) would need `q_1(s)` separately, which one claim does not bind (a revealed `q̃_1` absorbs any error); a
one-digit quotient would need the identity's degree below `2n'`, which the gate's product `ũ(y) ũ(y+1)` times the row
selector (`2.5 n'`) prevents. The padding rows' randomness alone (`T` at `2^27`, 1.13–1.25 s measured) would need a
rank theorem and an analysis of WHIR's later levels that are not available.

## 1. Notation

`K = GF(2^64)`, `E = K[Y]/(Y^3 + Y + 1)`, `Y^3 = Y + 1 ∉ K`. `n = 2^24` cells, `n' = n/2`. The domain of
[`V5.md`](V5.md) §1: `T' = span(β_0, ..., β_22)` (`n'` points, `β_0 = 1`), `R' = span(β_1, ..., β_22)` (the rows),
`γ = β_23`; `Z'`, `Z_{R'}` vanish on `T'`, `R'`; `X_j` the novel basis (`X_{n'} = Ŵ_23` up to a scale, `Z'` its
multiple). A row `r` (point `y = point(2r) ∈ R'`) has cells `X, Y, C, V` = `ũ(y), ṽ(y), ũ(y + 1), ṽ(y + 1)`; the gate
`V = Y + C + X C`. Labels: `y` for a `ũ`-position, `y + γ` for a `ṽ`-position; `σ_u(y)`, `σ_v(y)` the labels of the
successors on the wiring's cycles (the index, public). `S_u = y + σ_u`, `S_v = y + γ + σ_v`, `D_u = (α + y)(α + σ_u)`,
`D_v = (α + y + γ)(α + σ_v)`. Pins: the eleven anchors' `C` cells (`ũ`-positions), `Z_{P'}` vanishing on their points,
`v` the public values' interpolant on them.

**Padding rows.** The 315,689 rows past the circuit's 3,878,615 (at the end of `R'`) are random rows: `X, C, Y`
uniform in `K`, `V = Y + C + X C`, every cell a fixed point of `σ`. They make the revealed values uniform
([`V5Z_HIDING.md`](V5Z_HIDING.md)); the masked layouts do not need them.

## 2. The protocol

**Tables.**

- `W`: `(ũ, ṽ)`'s coefficients (`2^24` words, `ũ` at slot bit 23 = 0) in the **masked layout** of
  [`ZK_PLAIN_WHIR.md`](../ZK_PLAIN_WHIR.md) §2: `2^26` words, the data at `h = 1, a = 0`, every other word uniform.
- `T`: [`V5.md`](V5.md)'s `T` (`q = A_0 + ζ A_1`, `P = B_0 + ζ B_1`, `ζ = Z' y`, the `b` correction) in the
  **kernel layout with partner lanes** ([`ZK_PLAIN_WHIR.md`](../ZK_PLAIN_WHIR.md) §9): `2^28` words. Bits 0–19 the
  coefficient's bits 0–19, bit 20 limb bit 0, bit 21 limb bit 1, bit 22 `a` (lane bit 0, folded first), bits 23–25
  the coefficient's bits 20–22, bit 26 the digit, bit 27 the kind. Data at `a = 0` only. Limb bit 0 is read with
  weight `Y^2`, limb bit 1 with `Y`: the slots `(0,0), (1,0), (0,1)` hold `c_0, c_2, c_1` of `c_0 + c_1 Y + c_2 Y^2`,
  and `(1,1)` (weight `Y^3`) no data (the order `(Y, Y^2)` fails (K3a), `mask::tests::limb_basis_search`). In every
  lane group and in-lane position the eight slots (limbs, `a`) get a mask `k ∈ N`, the `K`-kernel of the claim's fixed
  weights on them (dimension 5: a multiple of `κ` on the `a = 0` slots, the `a = 1` slots free): dense in groups 0–3,
  at in-lane positions `< 2^{r+5}` (`2^13` at `|Q| ≤ 254`) elsewhere ([`ZK_PLAIN_WHIR.md`](../ZK_PLAIN_WHIR.md) §9.4).
  **`W` and `T` are opened exactly once each** (the theorems cover one opening per commitment): a claim on either is
  never batched with another nor proven twice.
- The index: `(σ_u, σ_v)`'s coefficients (`2^24`), public, its commitment in the contract's storage.

**The identity** (gate and pins merged with the fixed `Y^3`, as in [`V3.md`](V3.md) §2):

  `Z' q = h D_u D_v + ũ S_u D_v + ṽ S_v D_u + Y^3 · [ (Z'/Z_{P'}) (ũ + v) D_v + Z_{R'+1} G ]`, `Σ_{T'} h = 0`,

`G(y) = ṽ(y) + ṽ(y + 1) + ũ(y + 1) + ũ(y) ũ(y + 1)`, `Z_{R'+1}(y) = Z_{R'}(y + 1)` (zero on `R' + 1`, the constant
`Z_{R'}(1)` on `R'`). Degrees: the right side `< 3n'`, so `deg q < 2n'`; `h ≤ n' − 2`, `P ≤ n' − 1`. The honest prover
computes `h` on `T'` (one inverse of `D_u D_v` a point), `P = y h`, `q` on the coset `β_23 + T'`'s two halves.

**Transcript** (Keccak-256 chain as today, label `membership-v5z`):

  `W` (root, answer) → `α` → `T` (root, answer) → `s` → `X, C, Y, V, next_u, next_v` → `c_0, c_23, r`.

**Claims** (each one PCS claim, one opening):

- **witness**, on `W` at `embed_point(p)`: `p` has coordinate 0 `= c_0`, coordinates `1..22` those of `s` in the
  novel basis, coordinate 23 `= c_23`. It reads `(1 + c_23)[(1 + c_0) u_0 + c_0 u_1] + c_23[(1 + c_0) v_0 + c_0 v_1]`
  (times public scales), `u_0, u_1` (`v_0, v_1`) `ũ`'s (`ṽ`'s) partial evaluations with bit 0 fixed, which `X, C`
  (`Y, V`) determine through `X = (1 + s) u_0 + s u_1`, `C = s u_0 + (1 + s) u_1`.
- **wiring**, on the index at `s` with coordinate 23 `= r`: `(1 + r) next_u + r next_v`.
- **copy**, on `T` at `embed`-style point: `s`'s coefficient coordinates, the limbs' fixed coordinates (weights `Y^2`,
  `Y`), `a = 0`, digit coordinate `ζ(s)/(1 + ζ(s))`, kind coordinate `k_s` with `k_s/(1 + k_s) = (D_u D_v)(s) / (s Z'(s))`
  (as [`V5.md`](V5.md) §3). It reads `Z'(s) q(s) + ((D_u D_v)(s)/s) P(s)` up to a public scale, and the verifier sets
  its value to `rest(s) = X S_u D_v + Y S_v D_u + Y^3[(Z'/Z_{P'})(X + v) D_v + Z_{R'}(s+1) G(s)]` at `s`,
  `G(s) = Y + V + C + X C`.

The verifier: one batched inversion, the three claims' points and values; it rejects degenerate coins: `s ∈ K`
(which also keeps every `Ŵ_b(s) ∉ K`), `Z'(s) = 0`, `1 + ζ(s) = 0`, `s Z'(s) = (D_u D_v)(s)` (a kind ratio `1`), and the
witness and wiring claims' own denominators.

## 3. Soundness

Fix `W`, `α`, `T`; extract (one table a commitment, by the out-of-domain answers) `ũ*, ṽ*` (the data positions of
`W`), `q* = A_0* + ζ A_1*` and `P* = B_0* + ζ B_1*` (the claim's fixed limb weights applied to `T`'s four limb slots
at `a = 0`: `K`-limbs read as `E`-coefficients, limb `(1,1)` included; `a = 1` is never read), the index's
`σ_u, σ_v`.

1. **The witness claim** binds `(u_0, u_1, v_0, v_1)` (rank-one points `(1 + c_23, c_23) ⊗ (1 + c_0, c_0)` span `E^4`):
   a wrong revealed vector passes with probability `≤ 2/|E|`; so `X, C, Y, V = ũ*(s), ũ*(s+1), ṽ*(s), ṽ*(s+1)`.
   **The wiring claim** likewise binds `next_u, next_v` (`1/|E|`).
2. **The copy claim**: with `I := y Z' q* + (D_u D_v) P* + y·rest` (characteristic 2), the claim holds iff
   `I(s) = 0`; `deg I ≤ 4n'`, so `I ≢ 0` passes with probability `≤ 4n'/|E| ≈ 2^-167`.
3. **The sum, by the layout** (as [`PROTOCOL.md`](PROTOCOL.md) "Soundness"): `I ≡ 0` at `y = 0` gives
   `(D_u D_v)(0) B_0*(0) = 0`, so `B_0*(0) = 0` unless `α` is a label of the point 0 (`4/|E|`); `h* := P*/y =
   B_0*/y + Z' B_1*` with `B_0*/y` of degree `≤ n' − 2`, so `Σ_{T'} h* = 0`, and
   `Z' q* = h* D_u D_v + ũ* S_u D_v + ṽ* S_v D_u + Y^3[...]` as polynomials.
4. **The copy round.** On `T'` the identity fixes `h*(y)`, so `Σ_{T'} h* = A(α) + Y^3 B(α)` with `A` the copy part
   (residues `w(ℓ) + w(pred ℓ) ∈ K` at each label) and `B` the errors' part (gate errors on `R'`, pin errors, residues
   in `K`). As `Y^3 ∉ K`, `A + Y^3 B ≡ 0` iff `A ≡ 0` and `B ≡ 0`; otherwise it vanishes at the random `α` with
   probability `≤ 4n'/|E|` (plus `α` a label). `A ≡ 0` gives the copies ([`V3.md`](V3.md) §2); `B ≡ 0` gives every
   gate and pin under the **pole condition on v5's wiring** ([`V5Z_POLES.md`](V5Z_POLES.md), an evaluated check as
   `Circuit::errors_have_their_own_poles` today).

The openings: three plain WHIR openings at `2^26`, `2^28`, `2^24` (WhirBridge's `269 · 2^-137` a query each, and the
out-of-domain binding), within leanVM's certified stacks (`2^15 .. 2^28`). The reduction's terms are `≲ 2^-160`.
The masks do not enter soundness: the claims read `W`'s and `T`'s data positions only (`h = 1, a = 0` in `W`;
`a = 0` in `T`, whose four limb slots are read through fixed weights, so a prover's limb-`(1,1)` words are part of the
extracted polynomials).

## 4. Zero knowledge

**Theorem (v5z).** Against honest-verifier distinguishers in the random-permutation model, the proof is
statistically zero knowledge, within `ε_W + ε_T + ε_rev + ε_ROM` (each `≲ 2^-120`), the masks and the padding rows
true randomness.

- **Revealed values** ([`V5Z_HIDING.md`](V5Z_HIDING.md)): `(X, C, Y, V)` is uniform on `E^4` given the statement,
  by the padding rows: given their `X` words, `(X, C, Y + V)` is affine in their `C` words and onto `E^3`, and `Y` in
  their `Y` words (which move `Y` and `V` alike), except for `s ∈ K` or `X` words in a set of probability
  `|K|^{11 − 315,689}`: `ε_rev ≤ 2^-128`, whatever `α`. `next_u, next_v` are public functions of `s`;
  the three claims' values are functions of the revealed values and the coins.
- **`W`'s opening**: Theorem 1 of [`ZK_PLAIN_WHIR.md`](../ZK_PLAIN_WHIR.md), **conditioned on `W`'s out-of-domain
  answers** (§4 there: the claim point depends on them through the transcript; the coupling keeps them, and they are
  uniform over the mask): given the answers and the claim's value it reveals nothing more (`ε_W`).
- **`T`'s opening**: Theorem 5 (the kernel layout with partner lanes, §9 there), the same way (`ε_T`).
- **The index**: public.
- **The simulator**, in transcript order: `W`'s root (uniform, the hybrid of (V5)) and answers (uniform); `α`; `T`'s
  root and answers likewise; `s`; the revealed values (uniform); `c_0, c_23, r`; the claims' points and values; then
  each opening run honestly on a table with that claim value and those answers, its mask uniform given the answers
  (§4 there).
- **Not yet computed**: the bad sets' exact bounds (`ε_W`, `ε_T` are estimated as Theorem 1's `2^-122`; the Lean
  package WP-E computes them, for `m ≤ 2` and v5z's points).

## 5. Costs

The prover (`examples/v5_timing.rs`, 4 threads, h3, codewords kept), `MASK=m2` (the same table shapes, dense masks,
a scatter pass): 2.02 s; `W`'s layout, commitment and opening 0.03 + 0.18 + 0.12 s, `h` and `q` 0.16 s, `T`'s layout
0.13 s, commitment 0.78 s and opening 0.51 s. With `T` laid out in place and sparse masks (`MASK=m5`, being measured)
about 1.85 s, against 1.83 s today (whose openings are not zero knowledge).

Gas: two more elements than today (`Y` and `V` apart, two wiring values): **+3,072** at the floor's 64 gas a byte. The contract also computes `Z_{R'}(s + 1)`, the fixed coordinates' claim weights and the larger
inversion (to measure).

## 6. To do

- The pole condition on v5's wiring (check and proof); the revealed values' uniformity is proved and tested
  ([`V5Z_HIDING.md`](V5Z_HIDING.md)).
- The protocol in Rust (`crates/membership`: prover, `reduce`, transcript, openings), the contract and its gas.
- The Lean port ([`../LEAN_V5Z_PLAN.md`](../LEAN_V5Z_PLAN.md)): soundness, and zero knowledge with a model of plain
  WHIR's view in place of the `PcsZeroKnowledge` hypothesis.
- An adversarial review before anything reaches `main`.
