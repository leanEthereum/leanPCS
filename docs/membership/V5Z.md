# Membership v5c and v5z: the half domain, zero knowledge over plain WHIR

**Status (2026-12-21).** Deployed: **v5d**, the protocol **v5c** (§0; design note [`../night/mgas.md`](../night/mgas.md))
as the PIOP contract of a leanPCS proof frame (transcript `membership-v5d`, its label the frame's resolved claim;
[`V5Z160.md`](V5Z160.md), [`../night/eipfaithful.md`](../night/eipfaithful.md)). v5c is v5z with one row value fewer
revealed; **§1–§8 describe v5z** (2026-12-17 to 2026-12-19), which v5c keeps but where §0 says otherwise. v5z
replaced [`PROTOCOL.md`](PROTOCOL.md) (superseded; [`../HISTORY.md`](../HISTORY.md)). The PCS's figures in §1–§8 (WHIR
at 128 bits, 32-byte roots, calldata 321 B, the timings and gas of §5, §7, §8) are the previous PCS's (PCS claim
version 1, its Rust removed); leanPCS, since 2026-12-18: [`V5Z160.md`](V5Z160.md). `formal/` states v5z on the
previous PCS, not v5c nor leanPCS ([`V5Z160.md`](V5Z160.md) §9). The current figures:
[`../../AGENTS.md`](../../AGENTS.md), "Numbers".

## 0. v5c (2026-12-19; deployed as v5d)

**The observation** ([`../night/mgas.md`](../night/mgas.md) §2). The gate `V = Y + C + X C` reads `Y` and `V` only
through `S = V + Y`; v5z's copy argument pairs `ũ(y)` with `ṽ(y)` (`X` with `Y`), so it needs `Y` apart from `V`:
four revealed values. v5c pairs **`ũ(y)` with `ṽ(y + 1)`** (still a bijection of the cells onto the copy sum's terms:
`y ↦ y + 1` permutes `T'`) and places a row's cells so that this slot holds the gate's two factors:

  `X = ũ(y)`, `Y = ṽ(y)`, `C = ṽ(y + 1)`, `V = ũ(y + 1)`  (`y = point(2r)`; `half::cell_at`, `half::column`).

The copy argument reads `X = ũ(s)` and `C = ṽ(s + 1)`, the gate also `S = ũ(s + 1) + ṽ(s)`: **three revealed row
values** `X, C, S` instead of `X, C, Y, V`.

**The witness claim on a conic.** The claim reads `W` at `(c_0, p_1 .. p_{22}, c_23)`; it is a function of `X, C, S`
alone iff `c_23 = τ = s + c_0/(1 + c_0)`. On that curve, with `t` drawn after the revealed values, `c_23 = t`, `c_0 =
(t + s)/(1 + t + s)`, it reads `N' [(1 + t²) X + t² C + (t + t²) S] / (1 + t + s)`; the coefficients `(1,0,1),
(0,0,1), (0,1,1)` in the basis `(1, t, t²)` are independent, so a wrong triple makes a nonzero quadratic in `t`:
**binding error `≤ 2/|E|`** (`1 + t + s = 0` rejected as degenerate). The superseded full-domain protocol
(`PROTOCOL.md`) used the same kind of conic; v5z had lost it on the half domain.

**What follows.**

- The identity: `Z' q = h D_u D_v + ũ S_u D_v + ṽ⁺ S_v D_u + Y³ [(Z'/Z_{P'})(ũ + v) D_v + Z_{R'+1} G]`, `ṽ⁺(y) =
  ṽ(y + 1)`, `S_v = y + 1 + γ + σ_v`, `D_v = (α + y + 1 + γ)(α + σ_v)`, `σ_v(y)` the successor's label of the
  `ṽ`-cell at `y + 1`; `G(y) = ṽ(y) + ũ(y + 1) + ṽ(y + 1) + ũ(y) ṽ(y + 1)`. At `s`: `rest = X S_u D_v + C S_v D_u +
  Y³ [...]`, `G(s) = S + C + X C`.
- The index commits `σ_u` and the shifted `σ_v` (the same size). The pins sit on `V` cells (`ũ`-positions on `R' + 1`,
  where `Z_{R'+1}` kills the gate term); the anchors are `(0, 0, c)` rows, whose gate gives `C_k = V_k`
  (`pinned_cell(k) = 4k + 3`, the pins' points unchanged).
- **Transcript** `membership-v5c` (v5d: `membership-v5d`, its label the resolved claim): `W` (root, answer) → `α` →
  `T` (root, answer) → `s` → `X, C, S, next_u, next_v` → `t, r` (11 scalars). The claims: **witness** on `W` at the conic point; **wiring** on the index, `(1 + r) next_u + r
  next_v`; **copy** on `T`, value `rest(s)`, as in §2.
- The prover: `ṽ(y + 1)` on the coset is lane `l ^ 1`; no extra work.
- **Soundness** (`mgas.md` §2.1): §3 with the witness claim's `2/|E|`; the copy round's `B = Σ_r ε_r / (D(X_r) D(C_r))
  + Σ_k π_k / D(V_k)` (a row's term owns its `X` and `C` cells' edges, a pin its `V` cell's); the pole condition (P5z)
  with these owners holds on the membership circuit (`half::peel` resolves all 4,194,315 terms; `Index::new` asserts
  it). The terms are v5z's at the same sizes: **about 126 bits as `Q/ε`**, the PIOP the limit.
- **Zero knowledge** (`mgas.md` §2.2): the revealed `(X, C, S)` are uniform on `E³` by the padding rows' `C` words in
  **one stage** (rank 9 over `K` for `s ∉ K`, checked at full size: [`V5Z_HIDING.md`](V5Z_HIDING.md) §0); `W`'s opening
  is Theorem 1 at the conic point (its bad coins conditions of genericity the conic meets as an independent point
  does); `T`'s opening unchanged; each masked commitment opened once. v5z's bound: about `2^-86.6 + Q · 2^-119` on
  leanPCS (extrapolated, [`V5Z160.md`](V5Z160.md) §5).
- **Pruned masks** ([`../night/mmask.md`](../night/mmask.md)): only the lanes the zero-knowledge constructions use
  carry masks: `W` 42 nonzero lanes of 64, `T` 35 (ten partner groups `D ∪ S`, `D = {0..3}` dense, `S = {4, 8, 16, 17,
  18, 19}` short runs of `2^{r+3} = 4096` positions; `W`'s `h = 0` halves short; `T`'s data-free `a = 0` lanes zero).
  The proof format, verifier and contract are unchanged (the masks are the prover's choice); the argument is
  Lemmas 3' and 6' by triangular separation ([`../ZK_PLAIN_WHIR.md`](../ZK_PLAIN_WHIR.md) §9.4); `T`'s Merkle hybrid
  starts at a leaf's second sponge block (or `layout::MASK_EMPTY_GROUPS`, which masks `T`'s empty groups too). Where
  §2, §4 and §7 say every word of `W` but its data is uniform, or that opened rows are nonzero in all 64 lanes, they
  describe v5z's full layouts; the tests now check rows nonzero exactly in the masked lanes.
- **The index** keeps no `E_0 .. E_2`: the prover adds `b D_u D_v` on `q`'s values
  ([`../night/mtsplit.md`](../night/mtsplit.md) §4).
- **Figures**: as v5d, one proof frame of **386 B** (claim 98, statement 40, transcript 248: the roots 80, the
  scalars `X, C, S, next_u, next_v` and two out-of-domain answers 168), **29,704 gas** (the floor, `64 · 386 + 5,000`);
  5,082 B of code ([`V5Z160.md`](V5Z160.md)). In the earlier frame-of-claims model: v5c 313 B and 35,776 gas (27,656
  with the list hash), v5z 337 B and 37,312 ([`../HISTORY.md`](../HISTORY.md)).
- **The Lean of v5c** (to do; `mgas.md` §5): `Statement5`'s placement and identity, the conic claim, (P5z) with the
  new owners, the anchors, `N2Claims` at the conic point, the one-stage `ε_rev`; the pruned masks' Theorems 1 and 5
  (`MaskBad`, `MaskKer` for their support).

## v5z (2026-12-17 to 2026-12-19; §1–§8)

The membership proof of [`V5.md`](V5.md) (half domain, linear copy argument) made **statistically zero knowledge
with plain WHIR openings**: the openings are leanVM's WHIR as is, and no wrapper or client-side proof is zero
knowledge. Zero knowledge comes from what is committed (masked layouts, [`../ZK_PLAIN_WHIR.md`](../ZK_PLAIN_WHIR.md))
and from random padding rows. Same statement and circuit as the superseded [`PROTOCOL.md`](PROTOCOL.md); "today" below is that protocol.

Status: built (`crates/membership/quotient/src/v5z`, its contract `crates/membership/evm/src/v5z.rs`; §7, §8), the
layouts' constructions checked in code at full size (`pcs_claim::mask`). Proved in Lean, of v5z on the previous PCS (`formal/V5z`, `V5z.End.*`;
[`../../formal/README.md`](../../formal/README.md), "Membership (v5z)"): knowledge soundness with no hypothesis
(126 bits as `Q/ε`), the contract = the verifier, (P5z) and the row count from the circuit's structure; completeness
(`≤ 2^-166`) and zero knowledge over plain WHIR with no zero-knowledge-PCS hypothesis
(`V5z.End.zeroKnowledge_plainWhir`: about `2^-89 + Q · 2^-119`, 119 bits as `Q/ε`), both under one hypothesis, the
evaluated `WiringCheck5` (`lake exe membership-v5z-wiring-check`: it holds). Not yet reviewed adversarially as a
whole (its Lean end theorems were). The companion notes:
[`V5Z_POLES.md`](V5Z_POLES.md) (the pole condition), [`V5Z_HIDING.md`](V5Z_HIDING.md) (the revealed values'
uniformity).

| | superseded (`PROTOCOL.md`) | v5z |
|---|---|---|
| prover, 4 threads (EPYC 9355P, previous PCS) | 1.83 s | 1.82 s (`examples/v5z_bench.rs`, 2026-12-17) |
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
  at in-lane positions `< 2^{r+3}` (`2^r ≥ |Q| + 2`; `2^12` at leanPCS's `|Q| = 289`, `2^11` at `|Q| ≤ 254`) elsewhere, for the one out-of-domain
  answer a commitment carries, as deployed (`layout::mask_run`); two answers (an earlier EIP draft's) would need `2^{r+5}`
  ([`ZK_PLAIN_WHIR.md`](../ZK_PLAIN_WHIR.md) §9.4).
  **`W` and `T` are opened exactly once each** (the theorems cover one opening per commitment): a claim on either is
  never batched with another nor proven twice; `verifier::open` takes the prover's tables by value, so the API opens
  each once.
- The index: `(σ_u, σ_v)`'s coefficients (`2^24`), public, its commitment in the contract's storage.

**The identity** (gate and pins merged with the fixed `Y^3`, as in [`V3.md`](V3.md) §2):

  `Z' q = h D_u D_v + ũ S_u D_v + ṽ S_v D_u + Y^3 · [ (Z'/Z_{P'}) (ũ + v) D_v + Z_{R'+1} G ]`, `Σ_{T'} h = 0`,

`G(y) = ṽ(y) + ṽ(y + 1) + ũ(y + 1) + ũ(y) ũ(y + 1)`, `Z_{R'+1}(y) = Z_{R'}(y + 1)` (zero on `R' + 1`, the constant
`Z_{R'}(1)` on `R'`). Degrees: the right side `< 3n'`, so `deg q < 2n'`; `h ≤ n' − 2`, `P ≤ n' − 1`. The honest prover
computes `h` on `T'` (one inverse of `D_u D_v` a point), `P = y h`, `q` on the coset `β_23 + T'`'s two halves.

**Transcript** (Keccak-256 chain, as the superseded protocol's; label `membership-v5z`):

  `W` (root, answer) → `α` → `T` (root, answer) → `s` → `X, C, Y, V, next_u, next_v` → `c_0, c_23, r`.

**Claims** (each one PCS claim, one opening):

- **witness**, on `W` at `embed_point(p)`: `p` has coordinate 0 `= c_0`, coordinates `1..22` those of `s` in the
  novel basis, coordinate 23 `= c_23`. It reads `(1 + c_23)[(1 + c_0) u_0 + c_0 u_1] + c_23[(1 + c_0) v_0 + c_0 v_1]`
  (times public scales), `u_0, u_1` (`v_0, v_1`) `ũ`'s (`ṽ`'s) partial evaluations with bit 0 fixed, which `X, C`
  (`Y, V`) determine: `u_1 ∝ X + C`, `u_0 ∝ (1 + s) X + s C` (up to the public scales of bit 0's normalisation).
- **wiring**, on the index at `s` with coordinate 23 `= r`: `(1 + r) next_u + r next_v`.
- **copy**, on `T` at `embed`-style point: `s`'s coefficient coordinates, the limbs' fixed coordinates (weights `Y^2`,
  `Y`), `a = 0`, digit coordinate `ζ(s)/(1 + ζ(s))`, kind coordinate `k_s` with `k_s/(1 + k_s) = (D_u D_v)(s) / (s Z'(s))`
  (as [`V5.md`](V5.md) §3). It reads `Z'(s) q(s) + ((D_u D_v)(s)/s) P(s)` up to a public scale, and the verifier sets
  its value to `rest(s) = X S_u D_v + Y S_v D_u + Y^3[(Z'/Z_{P'})(X + v) D_v + Z_{R'}(s+1) G(s)]` at `s`,
  `G(s) = Y + V + C + X C`.

The verifier: one batched inversion, the three claims' points and values; it rejects degenerate coins (one nonzero
product): `s = 0`, `Z'(s) = 0`, `1 + ζ(s) = 0`, `s Z'(s) = (D_u D_v)(s)` (a kind ratio `1`), the witness and wiring
claims' own denominators `1 + Ŵ_k(s)`, and the pins' `s + p_k`. It does **not** reject `s ∈ K`: soundness does not
need it, and zero knowledge counts `Pr[s ∈ K] = 2^{-128}` in `ε_rev` ([`V5Z_HIDING.md`](V5Z_HIDING.md)).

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
   gate and pin under the **pole condition on v5's wiring** ([`V5Z_POLES.md`](V5Z_POLES.md); evaluated by
   `v5z::circuit::pole_condition_holds`, which `Index::new` asserts, and proved in Lean, `Kc5Deployed.p5z_deployed`).

The openings: three plain WHIR openings at `2^26`, `2^28`, `2^24` (on the previous PCS, WhirBridge's `269 · 2^-137` a
query each, and the out-of-domain binding, within leanVM's certified stacks `2^15 .. 2^28`; on leanPCS, `2^-160` a
verifier message, [`V5Z160.md`](V5Z160.md) §5). The reduction's terms are `≲ 2^-160`.
The masks do not enter soundness: the claims read `W`'s and `T`'s data positions only (`h = 1, a = 0` in `W`;
`a = 0` in `T`, whose four limb slots are read through fixed weights, so a prover's limb-`(1,1)` words are part of the
extracted polynomials).

## 4. Zero knowledge

**Theorem (v5z).** Against honest-verifier distinguishers in the random-permutation model (one proof, the
distinguisher's queries after it), the proof is statistically zero knowledge, the masks and the padding rows true
randomness, within `(Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123` for `Q ≤ 2^64` permutation calls (about
`2^-89 + Q · 2^-119`, 119 bits as `Q/ε`; `V5z.End.zeroKnowledge_plainWhir`, `zkBound_le'`), given the evaluated
`WiringCheck5`. The
floor is the grinding of `λ`, `2^-124` a call, charged on the reductions' own calls after the tested table's
commitment (other openings, mostly proofs of work); the revealed values, the openings' bad coins and the Merkle
hybrid cost far less (below).
With a pre-proof phase (`V5z.End.zeroKnowledge_plainWhir_pre`): the distinguisher first makes `Qpre` calls of `π`,
`π⁻¹`, then chooses the statement and witness from their answers (a pair outside the relation gives `false` in both
worlds), receives the proof and makes `Q` more calls; within the same bound at `N = Q + Qpre` in place of `Q`, the
constant `2^-109` (`V5z.Assemble.ζPre_expr_le`, `N ≤ 2^64`): the pre-proof calls count like the post-proof ones. **For several proofs under one `π`** (`V5z.End.zeroKnowledge_plainWhir_multi`, `ZeroKnowledgeMulti5`, `formal/ZK5End/ZK5End/MultiDefs.lean`, the same one hypothesis): the distinguisher interleaves its calls of `π`, `π⁻¹` with up to `k` requests for proofs of statements and witnesses of its choice (a pair outside the relation answered `none` in both worlds), each answered by the deployed prover with fresh coins, or in the ideal world by `simulator5`, all simulations sharing one `progOracle` state; within `k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)`, `N = 2 Q + k · 2^32 ≤ 2^64` (`V5z.Multi.ζMulti`; a hybrid over the proofs, each step the pre-proof theorem, the later simulated proofs' programming kept privately in its post-proof phase). Read plainly, that is about `k² · 2^-87 + k · Q · 2^-118`: about `2^-38` at
`k = 2^20`, `Q = 2^60`, and vacuous past `k = 2^32`; the 119 bits as `Q/ε` are for one proof only.
Simulation-extractability, with the challenge proof verified without the simulator's programmed edges: §4.1.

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
- **The bounds, proved in Lean** (`V5z.End.zeroKnowledge_plainWhir`): `ε_rev = |K|^11/|K|^315,689` (`valuesClose_closed`, the
  row count proved in the kernel) plus `2^-128` (`s ∈ K`) and the simulator's Fiat–Shamir phase `εfsSim ≤ 2^-160`
  (`phaseGood5`); one opening's bad coins `9/2^128 ≈ 2^-124.8` for each of `W`'s and `T`'s layouts (`MaskBad`'s
  deployed `BadBound`, given (N2) at the claim point, which `N2Claims` proves for `s ∉ K`); the Merkle hybrid
  `2^-1040 + (Q + Q_p) 2^-1062` an opening (`V5zCore.PlainZkTable.two_merkleTerm_le`); the masks' uniformity at the good
  out-of-domain points (a uniform point bad with probability `3 · 2^-128` each), so the revealed scalars' step costs
  `εReveal ≤ 2^-124`. `ε_W`, `ε_T` are the steps `StepW`, `StepT` (Theorems 1 and 5 with the point after the
  commitment, lifted to v5z), proved (`V5z.StepWT.GlueW.stepW_tight`, `V5z.StepWT.stepT_tight`); with `εReveal` they
  sum to the bound above. In deployment the masks and padding rows come from ChaCha12 keyed by a Keccak-256 KDF, so
  zero knowledge there is computational.

### 4.1 Simulation-extractability (the challenge proof verified without programmed edges)

**Theorem (v5z; `V5z.End.simulationExtractable`, `simulationExtractable_exists`, `formal/SE5`; no hypothesis).** An
adversary given the index commitment interleaves, adaptively, at most `Q` calls of `π`, `π⁻¹` with at most `k`
requests for simulated proofs of statements of its choice (true or false, no witness), each answered by `simulator5`;
every call, the adversary's, the simulations' and the verifier's, is answered by `progOracle` from one state
(`V5z.SE.seExperiment5`; read without its record it is this natural experiment, `seExperiment5_view`). It outputs a
statement and a proof. It wins (`BreaksSE5`) if

- the verifier accepts them,
- **none of the verifier's calls of `π` is answered by a programmed edge**, and
- the straight-line extractor `extractor5` (knowledge soundness's) finds no witness. It reads the setup's Keccak-256
  evaluations and the record of the experiment's calls of `π`, `π⁻¹`: the adversary's, the simulator's own and the
  verifier's, the first of each per direction, without the calls a programmed edge answered. It reads no programmed
  edge, no coin of the simulator, no fake table; it does read the simulator's own calls (its fake trees' inner nodes,
  its WHIR prover's commitments), which the reduction below needs.

No freshness is asked: a simulated proof's `W` and `T` openings verify through their opened leaves, which are
programmed, so returning it, or reusing those openings, does not win (but for a programmed input called before its
programming, the coupling's flag). The error is
`(Q + k · 2^31 + 2^23) · 2^-126 + 2^-234` for `Q + k · 2^32 ≤ 2^63` (`seErr_le`).

**Proof.** The simulator's programming is emulated privately (`V5z.Multi.layerF`: the programmed edges kept in a
private table, every other call passed to `π`), which turns the adversary, its simulations and the verifier into a
computation of the unprogrammed model; the coupling of `ZK5End` (`close_core`, the flag of one simulated proof
`flag_call_le`) puts it within `Qπ · k · Pmax · 2^-1599 + (Q + (Csim + Pmax) k) · 2^-300` of the experiment. That
computation is a knowledge-soundness adversary of `Q + k · Csim + QV` calls (`advKS`). Where the challenge proof's
verification calls no programmed edge, every answer it reads is the real permutation's, so knowledge soundness's
verifier, run again on the real permutation, replays the verdict (`rerun`); and the record is exactly that
adversary's transcript (`support_C2`), so the two extractors read the same. Knowledge soundness
(`V5z.knowledgeSoundness`) bounds the rest: `ksBound5 (Q + k · Csim + QV)`.

**What is not covered.** The fully programmable notion, where the challenge proof is verified with the programmed
edges (the usual one in the programmable random-oracle model):

- **Strong simulation-extractability fails there.** A simulated proof's index opening is a WHIR proof of a public
  claim; anyone can make another valid one (the next nonce of its proof of work, then the rest of the honest prover).
  With the simulated proof's reduction and its `W` and `T` openings, which verify through their programmed leaves,
  that is a new accepting proof of the requested statement, which may be false, so no extractor returns a witness.
  The theorem above excludes it: the reused openings verify only through programmed edges.
- **Weak simulation-extractability (a statement never requested) is not proved.** A challenge proof may place an
  opened leaf of a simulated proof (its data, and its digest, a programmed answer) in a tree of its own; when the
  verifier opens that position, the proof verifies through a programmed edge. That is not a rare event (the adversary
  places the leaf and can grind the query positions), and such a proof may be honest and extractable, so it cannot
  be counted as a bad event. Bounding the probability that it verifies while extraction fails needs WHIR's knowledge
  soundness in a model whose programmed edges have outputs fixed before their inputs, which knowledge soundness (a
  theorem of the unprogrammed model, through mumbai's two-oracle model) does not give.

## 5. Costs

On the previous PCS (current figures: [`../../AGENTS.md`](../../AGENTS.md), "Numbers"). A first prototype (dense
masks, a scatter pass; since removed) took 2.02 s on 4 threads of an AMD EPYC 9355P. The prover (`v5z::prover`,
`examples/v5z_bench.rs`), `T` written in
place in fresh memory (`A_0`, `A_1`, `B_0` into their runs as they are made, then the masks alone, the rest of the
partner lanes never written) and the PCS skipping zero runs: **1.82 s** (reduction 1.19 s, openings 0.63 s), against
1.83 s for the superseded protocol on the same host (whose openings are not zero knowledge); medians of three interleaved runs, idle EPYC,
2026-12-17. Its stages: randomness 0.01 s; `W` 0.24 s (layout 0.04, commitment 0.18); `h` 0.04 s; `q` 0.15 s; the
`b` correction with `T`'s data 0.04 s; `T`'s masks 0.02 s and commitment 0.69 s; openings `T` 0.48, `W` 0.13, index
0.04 s. `T`'s commitment is mostly its codeword's Keccak leaves (`2^29` words), which no layout changes.

Gas: two more elements than the superseded protocol (`Y` and `V` apart, two wiring values): **+3,072** at the floor's 64 gas a byte. The contract also computes `Z_{R'}(s + 1)`, the fixed coordinates' claim weights and the larger
inversion (to measure).

## 6. To do

Built: the protocol in Rust, its contract and gas (§7, §8, on leanPCS [`V5Z160.md`](V5Z160.md)); its Lean port on
the previous PCS (soundness, the contract, (P5z), completeness and zero knowledge under the evaluated `WiringCheck5`,
simulation-extractability with the challenge proof verified without programmed edges, §4.1). Left: the Lean's
adaptation to leanPCS ([`V5Z160.md`](V5Z160.md) §9), `WiringCheck5` by a kernel proof, zero knowledge's floor
`2^-89`, simulation-extractability in the fully programmable notion (§4.1), an adversarial review of v5z
([`../../AGENTS.md`](../../AGENTS.md), "Remaining").

## 7. Implementation

`crates/membership/quotient/src/v5z/` (the superseded protocol's `protocol.rs` was kept beside it while v5z was built,
then removed):

| module | what |
|---|---|
| `circuit.rs` | `HalfCircuit` (today's circuit, every row from `used_rows` on a padding row: `half::padded_sigma`), `pole_condition_holds` (`half::peel(σ).complete()`, [`V5Z_POLES.md`](V5Z_POLES.md)), the pins at `point(2k + 1)`, `Z_{R'}`'s linearized coefficients `τ` (`Z_{R'+1}(y) = Z_{R'}(y) + τ_0`) |
| `index.rs` | `Index::new` (asserts the pole condition and that the `b` correction's denominator `(D_u D_v)_{n'} + c_u c_v` is a nonzero quadratic in `α`): `σ_u, σ_v`'s coefficients (the committed `2^m` words, no codeword kept), their values on the coset's halves (on `T'` the prover reads the circuit's labels), the correction's denominator's three scalars (`D_u D_v = Σ α^k E_k`'s coefficient `n'`, `E_0`'s top `c_u c_v`) and the weights that read a coefficient `n'` off the coset's values (night `mtsplit`: the prover adds `b D_u D_v` to `q`'s values, `E_0 .. E_2`'s coefficients no longer kept; [`../night/mtsplit.md`](../night/mtsplit.md) §4) |
| `layout.rs` | `masked_witness` (`W`, [`../ZK_PLAIN_WHIR.md`](../ZK_PLAIN_WHIR.md) §2), `T`'s kernel layout (§9; `data_columns` the prover writes `A_0`, `A_1`, `B_0` through, `put_b1`, `kernel_masks`: slots `(f_0, f_1) = (0,0), (1,0), (0,1)` hold limbs `0, 2, 1`, the mask `μ κ = μ (1, 0, 1, 1)` on the `a = 0` slots and four words on the `a = 1` slots, dense in groups `0 .. 4`, at positions `< mask_run(m)` elsewhere: `2^{r+3}` for one out-of-domain answer, `2^r ≥ |Q| + 2` from the PCS's first-level queries on `T`, `2^12` on leanPCS (`2^11` on the previous PCS); `2^{r+5}` would be needed for two) |
| `prover.rs` | `Randomness` (the padding rows' cells and the masks' key, derived from an OS seed, the label and the cells' digest), `prove` (`prove_with_seed`, deterministic, for tests and vectors only): the columns, `W`, `h` on `T'`, `q` on the coset's halves (gate and pins with `Y^3`), the `b` correction, `A_1 = Q_h / y`, `P = y h + ζ b`, `T`, the revealed values |
| `verifier.rs` | `reduce` (generic in its scalar, for the contract), `verify`, the claims, `open` (one opening a claim, at the caller's claims; it takes the prover's opaque `Tables` by value, and nothing else in the API opens `W` or `T` (`quotient::opening::open` is crate-private), so each is opened once), `verify_openings`; transcript label `membership-v5d` (v5z's: `membership-v5z`, 12 scalars), stream of 11 scalars |
| `tests.rs` | below |

**Tests** (`cargo test --release -p quotient --lib v5z`; the real circuit with `-- --ignored`):
`claims_hold_for_a_witness` (the toy circuit, `2^17` rows: three true claims, the openings verify, swapped openings
fail, each revealed value changed fails the witness or wiring claim, another statement fails);
`the_tables_are_laid_out` (`W`'s data at `data_index` is the padded columns, the padding rows' gates hold; `T`'s masks
lie where §9.4 puts them, `T` unmasked takes the copy claim's value, the masks alone read zero at the claim's point
and not at a random one, `B_0(0) = 0`, `B_1 = b`); `the_openings_rows_carry_the_masks` (every opened row of `W` and
`T` is nonzero in all 64 lanes; unmasked, 39 of `T`'s lanes are zero); `the_index_holds_d_u_d_v` (`Σ α^k E_k` is
`D_u D_v` at a random point); `absorbed_errors_fail_the_copy_claim` (a cheating prover absorbing a gate's, a pin's,
a copy's, a lone copy's or two padding rows' equal gate errors into `h`, dropping `y h`'s coefficient `n'`, spilling
it into `P`'s digit 1 or balancing the sum at one point: witness and wiring claims hold, the copy claim fails; the
negative control, two padding rows' `X` and `Y` cells made two 2-cycles, is refused by `Index::new`, and there the
two errors cancel and every claim holds); `revealed_values_are_uniform_by_the_padding_rows` (below);
`a_degenerate_copy_denominator_is_rejected` (`next_u` set, from two choices of it, so that `ζ + D_u D_v(s) = 0`:
`Degenerate`; the contract reverts on it, `evm`'s `a_degenerate_proof_reverts`); `the_sparse_mask_run_is_derived`
(`T`'s sparse run `2^{r+3}` at every supported size); `layout`'s
`data_columns_are_written_through_their_pointer_alone` (the prover's writes into `T`'s columns, small enough for Miri);
`completeness_on_membership` (`2^22` rows, ignored by default, 2.4 s on 16 threads).

**Timings on the previous PCS** (`cargo bench -p quotient --bench membership`, one cold proof a run, AMD EPYC
9355P, 2026-12-18, medians of five interleaved with the 2026-12-17 prover's; codewords not kept,
`V5Z_KEEP_CODEWORDS=1` keeps them; on leanPCS: [`V5Z160.md`](V5Z160.md) §6):

| | v5z | v5z on 2026-12-17 (codewords kept) | the superseded prover (2026-12-17) |
|---|---|---|---|
| 4 threads (`taskset -c 0-3`) | **1.86 s** (reduction 1.05 s, openings 0.79 s) | 1.92 s | 1.96 s |
| 8 threads (`taskset -c 0-7`) | **0.99 s** (reduction 0.56 s, openings 0.42 s) | 1.06 s | 1.09 s |
| peak memory | **4.0 GiB** | 11.0 GiB | 5.9 GiB |
| verifier | reduction 0.04 ms, openings 6.1 ms | | |

On AVX2 (Intel Core Ultra 7 265, its P-cores), the same way: 2.43 s on 8 threads (2.46 s on 2026-12-17), 4.30 s
on 4 (4.21 s), 4.0 GiB (11.0 GiB).

Stages on 4 threads (cores 4–7; `examples/v5z_memory.rs`, which also gives each stage's resident set and live heap):
the randomness 0.01 s; `W`'s layout 0.04 s and commitment 0.16 s; `h` 0.04 s; `q` 0.15 s; the `b` correction and
`A_1` 0.05 s; `T`'s layout 0.02 s and commitment 0.53 s (the encoding of 64 lanes of `2^22`, the 36 partner lanes
compact between its sweeps); the openings: `T` 0.55 s, the index 0.05 s, `W` 0.16 s (its words made again 0.04 s).
`T`'s encoding dominates. The peak (about 3.9 GiB, at `T`'s commitment): the circuit and the index 1.2 GiB, the
cells 0.13 GiB, `T`'s words 0.74 GiB resident (of 2 GiB mapped), the working allocation (`T`'s encoding buffer)
0.94 GiB, `T`'s tree 0.5 GiB, `W`'s tree and data 0.25 GiB.

**Points the implementation settles or corrects**:

- **The witness claim's partial evaluations** (§2): with `u_b` the multilinear's partial sums at bit 0 `= b`,
  `ũ(s) = (u_0 + s u_1)/N'` and `ũ(s + 1) = (u_0 + (s + 1) u_1)/N'`, so `u_1 = N'(X + C)` and `u_0 = N'((1 + s) X +
  s C)` (`N' = Π_{1 ≤ k < m−1} 1/(1 + w_k(s))`); §2's `X = (1 + s) u_0 + s u_1, C = s u_0 + (1 + s) u_1` is not this
  relation. The binding argument (the rank-one points span `E^4`) is unchanged.
- **The revealed values' uniformity** (§1, §4): a padding row's `Y` word enters `ṽ` at `y` and `y + 1` alike
  (`L_j(s + 1) = L_{j ⊕ 1}(s)`, `L_j(s) = Z'(s)/(s + point(j))`), so the `Y` words move `Y` and `V` by the same amount:
  they make `Y` uniform (rank 3) and leave `Y + V` fixed. `Y + V` is reached through the gate's product: given the
  padding rows' `X` words, their `C` words move `(X, C, Y + V)` by `(L_{2r+1}, L_{2r}, (1 + X_r)(L_{2r} + L_{2r+1}))`,
  rank 9 over `K` at random `s` (`revealed_values_are_uniform_by_the_padding_rows`, which also checks these formulas
  against the prover). So "`Y, V` affine in the padding rows' `Y` words" (§4) must read: `(X, C, Y + V)` uniform by the
  `C` words given the `X` words (a bad set that includes `X` words with too few distinct values of `1 + X_r`), then `Y`
  by the `Y` words. `V5Z_HIDING.md` should argue it in this order.
- **`T`'s sparse masks** run `2^{r+3}` positions (`2^11` at `|Q| ≤ 254`), enough for the **one** out-of-domain answer
  a commitment carries; two answers (an earlier EIP draft's) would need `2^{r+5}` (`2^13`). `layout::mask_run`
  derives it from WHIR's first-round queries on `T` and `layout::OOD_ANSWERS`;
  `mask::tests::check_kernel_cancellation_at` asserts the construction stays inside it at one answer (`2^20`, `2^22`,
  `2^28`) and at two.
- **Randomness**: the masks and the padding rows come from ChaCha12 (a CSPRNG) keyed by a Keccak-256 KDF of an OS seed
  (`layout::random_fill`, `prover::Randomness::derive`): zero knowledge is then computational; the theorem's
  statistical form needs them truly random.
- **`q`'s degree `2n'`** after the correction (coefficient `2n'` = `b c_u c_v`) is held as `Q_h = Q_h' + q_{2n'}(Z' +
  1)`, `A_1 = (Q_h' + q_{2n'})/y + q_{2n'} Σ_{j<n'} X_j`, as today's `b_2`.

**Remaining**: §6. A sparse-mask-aware encoding of `T` would not help much (a lane's encoding costs about the same with its
nonzero coefficients in four runs of `2^11`).

## 8. Contract and gas

v5z's, on the previous PCS, in the frame-of-claims model (history). The deployed contract (v5d: a proof frame's
PIOP, its input the resolved claim and the transcript, the circuit's commitment in its code, `pcs_statement`
returned): [`V5Z160.md`](V5Z160.md) §3. `crates/membership/evm/src/v5z.rs`, made as the superseded protocol's contract: the recorder runs
`v5z::verifier::reduce` and the graph is compiled. ABI: no selector, 321 bytes: `y`, `root`, the roots of `W` and `T`, then eight scalars of 24 bytes in
the stream's order (`W`'s and `T`'s answers, `X, C, Y, V, next_u, next_v`), then the frame's index. The circuit's
commitment (the wiring table's root and answer) in storage slots 0 and 1, deployment and `setIndexCommitment` as
today's; it fails closed as today's (calldata of another length, value, a zero product, a frame not of PCS claims,
claims `0 .. 2` not the witness, wiring and copy claims in order).

**Tests** (`cargo test --release -p evm v5z`, a real `2^22`-row v5z proof whose three openings verify, 2.5 s on 16
threads): the claims contract returns exactly the Rust verifier's commitments and claims, on the honest proof and on
every calldata byte but the frame's index flipped at bit 0 and at bit 7 (640 calldatas); the contract accepts the
honest proof with its frame, rejects each of those calldatas against the honest frame and accepts each exactly when
the Rust verifier does against its own claims; the frame's attacks (claims missing, swapped, on another commitment,
with another value, answer or point; another frame named; another mode or scheme; the claims in a later frame) are
rejected; the entry (length, value, `setIndexCommitment`'s calldata) and the index commitment from storage, changed by
the owner only; the code fits EIP-170; both bytecodes pinned.

**Gas** (`cargo test --release -p evm -- --ignored --nocapture gas_report`, beside the superseded protocol's on the same build; the
conventions of `AGENTS.md`'s "Numbers": transaction gas without the 21,000, EIP-7976's floor of 64 a byte, the EIP
draft's PCS gas 5,000 + 1,000 a claim):

| | superseded | v5z |
|---|---|---|
| Calldata | 273 B | 321 B (4 zero) |
| Execution | 15,753 | **15,580** (334 `FIELD_MUL`, 6 transcript hashes) |
| The PIOP's frame alone (standard; floor) | 20,085 (17,472) | 20,668 (20,544) |
| With the frame (97 B) and the PCS gas (8,000): standard | 29,625 | 30,220 |
| floor, which binds | **31,680** | **34,752** (64 · (321 + 97) + 8,000) |
| Code; deployment | 4,866 B; 1,149,640 | 4,832 B; 1,142,221 |

The difference is **+3,072** at the floor, the two more revealed elements (48 bytes); execution is 173 less (334
`FIELD_MUL` against 343).
