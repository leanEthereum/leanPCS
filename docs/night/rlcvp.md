<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Night run `rlcvp`: π2 on the linear copy argument with virtual pushes (π2v7)

Goal (`docs/night/fable-ideas.md` §1, "LC-VP"): move π2's push value from the copy argument's denominator to its
numerator, so that `P`, `q_P`, `s`, `β` and the second claim on `Q` disappear, and gas, prover time and memory improve
together (π2v6, on branch `night-pi2v6`, bought −5.1K gas with +20% prover time). π1 is fixed (its PIOP, format,
commitments and three claims); only π2's PIOP, prover and contract change. The circuit (`crate::circuit`, D16v) is
untouched: the interface `pi2::circuit::Circuit` is the same, so `rd8t`'s rows of 8 plug in unchanged.

Measured figures are from this branch's tests (timings on an AMD EPYC 9355P and an Intel Core Ultra 7 265,
interleaved with the base `night-opt` `6fbd6a5a`); "estimate" marks the rest.

**Status (2026-12-21).** LC-VP is current: π2v8 (`rgas2.md`) is π2v7 with a constant-free circuit and a setup
committing `σ` alone (so §6's `κ` was removed after all), and π2v10 (`eipfaithful.md` §7) keeps it. The gas figures
here are of the frame-of-claims model, history; §8's frame scan was reverted (`fscan.md`).

## 0. Result

| 128 signatures | π2v5 (`night-opt`) | **π2v7** |
|---|---:|---:|
| calldata | 593 B | **593 B** (`σ(t)`, `κ(t)` instead of `ξ`, `s`) |
| claims (π1's 3 + π2's) | 7 | **6** |
| frame | 281 B | **241 B** |
| execution | 34,345 | **32,747** |
| standard / floor (with the frame and the PCS gas) | 60,293 / 67,936 | 57,067 / 64,376 |
| **total** | 67,936 | **64,376 (−3,560, −5.2%)** |
| at 400 signatures | 68,481 (standard) | **65,278** (standard; floor 64,376) |
| contract code | 15,539 B | 14,945 B (18,725 B at 400) |
| π2's soundness (leanPCS lists `listHi`, `Q/ε` at `Q = 2^64`) | 147.88 bits | **148.20 bits** |
| the recursion | 139.61 (π1-rec4) | 139.61 (π1-rec4, unchanged) |

Prover time and memory: §5.

## 1. The protocol (π2v7)

Notation as `PI2.md`: `N = 2^m` positions on the Cantor subspace `V = V_m`, position `i` at `ω_i`, rows of `2^r`; `Z =
Z_V = w_m` (monic, linear coefficient 1); `E = GF(2^192) ⊃ K = GF(2^64)`.

**Pulls and pushes.** Every position `x ∈ V` pulls its own value `w(x)` at its own tag `x`, and pushes `P_v(x) + κ(x)`
to the tag `σ(x)`: `P_v = w + Σ_p I_p (E_p + w)` over **every** pair `p` (the internal pairs' formulas, in `K`; the port
pairs' fingerprints at the holes, in `E`, with `γ`), `κ` the setup's constants, `σ` the setup's tags (inside `V` for an
internal position, a bijection of the internal positions; the outside tag `τ_J = ω_{N+J}` at port `J`'s hole). A hole
pulls too: no push reaches it, so its value is forced to zero, which the circuit compiler already writes
(`circuit::spec`, "every hole's pull is 0").

**The linear copy argument.** With `α` drawn after `W`,

`h(x) = w(x) / (α + x) + (P_v(x) + κ(x)) / (α + σ(x))` on `V`, and `Σ_V h = c(α) := Σ_J F_J / (α + τ_J)`

over the ports `J` of nonzero public value `F_J` (π1's zero checks and their padding, ports of value zero, are in no
term). As rational functions of `α`, the poles are `V ∪ T` (`T` the outside tags), all distinct; the residue at `ℓ ∈ V`
is `w(ℓ) + push(σ⁻¹ ℓ)` (or `w(ℓ)` if nothing pushes there), at `τ_J` the hole's push `+ F_J`. So the sum is `c(α)`
identically iff every pull is the push sent to it, every hole is zero and every port pushes its public value: no
multiset argument, no `β` (the tag is the pole), no `1_S`, no `T`, no `Φ`.

**The identity.** `D = (α + x)(α + σ)`; on `V`, `h D = w (α + σ) + (P_v + κ)(α + x)`, so

`Z q = h D + w (α + σ) + (P_v + κ)(α + x)`

with `deg (P_v + κ)(α + x) ≤ 3N − 1` (`I_p` below `N − 2^s + 1`, the formulas below `2N − 1`), `deg h D ≤ 2N − 1`:
**`q` below `2N` with `P_v` uncommitted** (π2v5 needed `P` committed to keep `d_push` below `N` in a denominator).

**The sum by the layout.** The prover commits `H = mul_x(h)`, `x h` without its coefficient `N`. In the novel basis
`x X_{N−1} = X_N + (lower)` and `X_N = Z`, so `mul_x(h) = x h + h_{N−1} Z = x (h + h_{N−1} L_0)`, `L_0 = Z / x` the
Lagrange polynomial of `0` (`Z'(0) = 1`); and `Σ_V h = h_{N−1}` (`Σ_V X_{N−1} = 1`; `tests`:
`the_sum_is_the_top_coefficient_and_mul_x_drops_it_at_zero`). For a witness `h_{N−1} = c(α)`, so `H = x h'` with

`h' = h + c(α) L_0`, `Σ_V h' = 0`,

and the verifier, knowing `c(α)`, reads `h(t) = h'(t) + c(α) w_m(t) / t`. The prover is π2v5's step for step (the
honest `H` is the same `mul_x`); only the check changes (`h_{N−1} = c(α)` instead of `0`).

**`Q`** keeps π2v5's sixteen slots of `N` (`2^28` words): `slot = b_0 + 2 b_1 + 4 limb`, `H` at `(0, 0)`, `q`'s digits
at `(1, 0)` and `(0, 1)`, `G` (zero) at `(1, 1)`, limbs 0..2; **limb code 3 (slots 12–15) zero** (π2v5's `P`, `q_P`,
`S`). Nine nonzero slots of sixteen.

**Transcript** `leanvm-rec-pi2v7` (IV unchanged, `leanvm-rec-iv-v4`): public data; `W`'s root and out-of-domain answer;
`α, γ`; `Q`'s root and answer; `t`; the `2^r` fold values, **`σ(t)`, `κ(t)`**; `ρ`.

**The verifier at `t`** (`pi2::verifier::reduce`): the digits, the row's cells, the groups' indicator fractions as in
π2v5; `P_v(t) = v_0 + w_m A / B` over every group (the ports' too); `c(α) = C_n / C_d`, three products a port of
nonzero value; then

`R = c(α) (w_m / t) c_h + v_0 (α + σ(t)) + (P_v(t) + κ(t))(α + t)`, `c_h = (α + t)(α + σ(t))`,

and `c_h h'(t) + w_m q(t) = R` is the claim on `Q` at `(u, z_0, z_1, y_0, y_1)` with π2v5's ratios `a = t w_m / c_h`,
`b = a w_m`: `H + a q_0 + b q_1 + a b G = (t / c_h) R`, value `scale · t c_h · num_1 / (w_m Y_1 Y_2 B C_d)` with
`num_1 = R t B C_d`. One inversion, of `w_m Y_1 Y_2 B C_d c_h` (nonzero required; `Y_1 = c_h + t w_m`, `Y_2 = c_h + t
w_m²`).

**The three claims** (after π1's three): `W` at `(ρ, ρ², …, ρ^{2^{r−1}}, w_r, …, w_{m−1})`, value the fold; the setup
(halves `κ`, `κ + σ`, unchanged commitment) at `(w_0, …, w_{m−1}, ρ)`, value `κ(t) + ρ σ(t)`; `Q` at `(u, z_0, z_1,
y_0, y_1)`, the identity's value.

## 2. What changed in the code

- `pi2::verifier`: `NAME`, the stream (`σ(t)`, `κ(t)`), `Spec::port_terms` (the public side's terms, `PortTerm { tag,
  value }`) instead of `Spec::phi`, `reduce` (§1), `Reduced` without `pushes`, `CLAIMS = 3`, `EMPTY_SLOTS` (`G`'s three
  limbs and limb code 3).
- `pi2::prover`: `h_on_v` (the linear `h`, one batched inversion of `(α + x)(α + σ) = α² + α (x + σ) + x σ`; a `K`
  push's numerator `α (w + p) + (w σ + p x)`: one `E × K` product), `quotient_on_extension` (no `P`'s transform, no
  `q_P`, no `Φ`: `q = (h D + w (α + σ) + (P_v + κ)(α + x)) / Z`, the ports' fingerprints `Σ S_g (E_g + w)` times `α +
  x`), one opening on `Q` instead of two batched, `public_side`, `broken_holes`; the cheats (§3).
- `pi2::contract`: π2's claim count. The contract is the recorded verifier, so it follows.
- Tests: `tests/pi2.rs` (§3), `pi2_real.rs` (the frame attacks over six claims; the reference proof, contract and gas
  re-pinned), `pipeline.rs` (π2's prints re-pinned: `7da57367`, `e35c9793`; π1's unchanged), `params/`
  (`pi2v7_rounds`).

## 3. Soundness (as `Q/ε`)

Fix `W`'s list element `w` (committed before `α, γ`), and later `Q`'s list element (sixteen polynomials of degree
below `N`, all the prover's): `X_j = Σ_{l<3} Y^l Q_{j + 4l} + Y³ Q_{12 + j}` for the super-slot `j = b_0 + 2 b_1`
(limb code 3 an alias: the claim reads `Y³ Q_{12+j}` with `X_j`'s weight), `H = X_0`, `A = X_1 + Z X_2`, `G = X_3`.

**Step 1: the values at `t`.** `W`'s claim (degree `2^r − 1 = 15` in `ρ`, `ρ` drawn after the fold values) gives the
row's cells `v_c = w(t + ω_c)`; the setup's claim (the setup honest, `L = 1`; degree 1 in `ρ`) gives `σ(t)` and `κ(t)`:
both values are fixed before `ρ`, and `(1 + ρ) κ + ρ (κ + σ) = κ + ρ σ` binds the pair. Error `16/|E|` over `L_W L_Q`.

**Step 2: the identity as polynomials** (`t`). With step 1, the verifier's `c_h = D(t)` and `R = R(t)` for

`R(x) = c(α) L_0 D + w (α + σ) + (P_v + κ)(α + x)` (`deg ≤ 3N − 1`),

and the claim on `Q` holding, times `c_h²`, reads `I(t) = 0` for

`I = D² H + x Z D A + x² Z³ G + x D R` (characteristic 2),

fixed before `t`, of degree at most `4N + 1` (`D² H ≤ 3N − 1`, `x Z D A ≤ 4N`, `x² Z³ G ≤ 4N + 1`, `x D R ≤ 4N`).
So `I ≡ 0` but with probability `(4N + 1)/|E|` over `L_W L_Q`.

**Step 3: the layout lemma** (π2v4's, `PI2.md` §7 steps 5–6, unchanged in shape).

1. At `x = 0`: every term but the first has a factor `x` or `Z` (`Z(0) = 0`), so `D(0)² H(0) = 0`; `D(0) = α (α +
   σ(0))` is nonzero unless `α ∈ V ∪ T` (below). So `H(0) = 0`: `h' := H / x` is a polynomial of degree at most `N −
   2`, and `Σ_V h' = 0` (only `x^{N−1}` sums to nonzero on an `F_2`-subspace of `N` points).
2. `I / x = D² h' + Z D A + x Z³ G + D R = 0`; on `V`, `Z = 0`: `D (D h' + R) = 0`, and `D ≠ 0` on `V` (`α ∉ V ∪ T`):
   `D h' = R` on `V`. With `h := h' + c(α) L_0` (so `Σ_V h = c(α)`, `Σ_V L_0 = 1`) this is `h D = w (α + σ) + (P_v +
   κ)(α + x)` on `V`, i.e. `h = w / (α + x) + (P_v + κ) / (α + σ)` there.

So `Σ_{x ∈ V} [w(x) / (α + x) + (P_v(x) + κ(x)) / (α + σ(x))] = c(α)`.

**Step 4: the copy argument** (`α, γ`). Let `F(α) = Σ_V w / (α + x) + Σ_V (P_v + κ) / (α + σ) + Σ_J F_J / (α + τ_J)`,
for this `w` and `γ` (`P_v`, `σ`, `κ` and the `F_J` do not depend on `α`). Its poles are in `V ∪ T`, `|V ∪ T| = N +
J`, with residues as in §1. If `w` is not a witness, some residue is nonzero (a pull that is not its push; a hole not
zero; a port whose fingerprint `E_J(γ)` is not `F_J(γ)` — the fingerprints are injective on the limbs for all but one
`γ`, degree 1: `1/|E|`), so `F ≢ 0`, its numerator has degree below `N + J`, and step 3's `F(α) = 0` has probability
at most `(N + J)/|E|`; `α ∈ V ∪ T` (step 3's `D ≠ 0`) adds `(N + J)/|E|`. Error `(2N + 2J + 1)/|E|` over `L_W` (π2v5:
`(4N + 4)/|E|`). Push values may be in `E` (the ports'). One assumption is needed, though: the ports' three-limb fingerprint `L_0 + Y L_1 + Y² L_2` (`pi2/adapt.rs`, the zero ports included: π1's zero checks and the hashed claims' element equalities) is injective only on `K`-valued limbs, so `W`'s list element must be `K`-valued on `V`. It is on leanPCS: leaves are `K` words, and at rate 1/2 an `E`-codeword within the proximity radius of a `K`-valued word agrees with it on more than `k` positions, so it is `K`-valued (the recursion review's argument, 2026-12-19; a lemma for the Lean port).

**The rounds** (`python3 -I params/leanvm_rec_params.py`, "on leanPCS", `pi2v7_rounds`; `N = 2^24`, `J ≤ 128`; `L_W`
825 at `2^24`, `L_Q` 277 at `2^28`, leanPCS's `listHi`):

| round | error | alone | after the lists |
|---|---|---:|---:|
| copy argument `(α, γ)` | `(2N + 2J + 1)/2^192` over `L_W` | 167.0 | 157.3 |
| `t`: `I`, degree `≤ 4N + 1` | over `L_W L_Q` | 166.0 | **148.2** |
| `ρ`: `W`'s fold, degree 15 | over `L_W L_Q` | 188.1 | 170.3 |
| `ρ`: the setup's `κ(t) + ρ σ(t)`, degree 1 | over `L_W L_Q` | 192.0 | 174.2 |

π2 at **148.20 bits** as `Q/ε` at `Q = 2^64` (π2v5 147.88: its `t` round had `5N`, `I` and `P`'s definition); with the
Johnson lists `jl` 152.71. The recursion stays π1-rec4's 139.61 bits.

**Completeness.** The honest `Q` meets the claim exactly. The nonzero requirements: `w_m(t)` (`t ∉ V`), `Y_1`, `Y_2`
(nonzero polynomials in `t` of degree below `2N + 2`), `c_h` (`t ≠ α`, `σ(t) ≠ α`: degree below `N`), `B` (the groups'
denominators, as π2v5) and `C_d = Π_J (α + τ_J)` (`α ∉ T`). In all below `2^-160`. `α ∈ V ∪ σ(V)` would make `h`
undefined: `(N + J)/|E|`.

**Why π2v4's dishonest-port attack fails here** (the negative control). Let `δ = Σ_V h − c(α) ≠ 0` (a dishonest port,
or a broken copy; the prover's `h` on `V` is the honest formula, so the identity `Z q = h D + …` holds as polynomials).
`H = x (h + c(α) L_0)` would need `x h + c(α) Z`, whose coefficient `N` is `δ`: the slot cannot hold it. The prover may
drop it (`mul_x`: `H(0) = 0` and `h' = h + Σ_V h · L_0`, so the verifier's `h(t)` is off by `δ w_m(t) / t`), keep it in
`q` (`OverflowInQ`), or put it elsewhere. A layout in which a free slot weighs `Z` against `H` lets it through: with `G`
the constant `δ`, `I' = D H + x Z A + D Z G + x R` vanishes (`H = x h' + δ Z`, `(Z / x)(0) = 1`). In π2v5's layout,
which π2v7 keeps, `G` weighs `a b`, that is `x² Z³` after clearing `c_h²`: a multiple of `x Z` past `Z`'s simple zero,
so `G` moves neither `H(0)` nor `h'` on `V` (step 3); the limb-code-3 slots are aliases of the four super-slots (`Y³`
times their weights). Tested (`tests/pi2.rs`, `the_copy_sum_from_the_layout`, `prover::Cheat`):

- on a witness, `None`, `AbsorbInG`, `OverflowInQ`, `AbsorbInK(12 | 15)` are the honest proof (every claim holds, both
  layouts' relations hold);
- a dishonest port (a public element changed) with `None`, `AbsorbInG` (`δ` in `G`), `OverflowInQ`: `[true, true,
  false]`, the identity's relation false; **`AbsorbInG` meets the relation of the `Z`-weighted layout** (the negative
  control, `identity_relations`), and only it; `AbsorbInK(12 | 13 | 15)`: `[true, true, false]`;
- a broken internal copy with `None`, `AbsorbInG`, `AbsorbInK(12)`, `OverflowInQ`: a false claim each;
- **a hole moved off zero**: `[true, true, false]` (nothing pushes to a hole; π2v5 left holes unconstrained);
- `G` filled, each limb-code-3 slot filled, `H(0)` moved: `[true, true, false]`;
- `σ(t)` or `κ(t)` sent off: `[true, false, false]` (the setup's claim, and the claim on `Q`, whose value uses them).

`small_d16v`'s witness mutations now include the holes (constrained), the interface example's dishonest port, the
contract's parity and flipped bytes, and `pi2_real`'s frame and calldata attacks (every one of 592 calldata bytes at two
bits, the raw frame's payloads, the six claims' values, points, answers and roots) pass on the real proofs at 128 and
400 signatures.

## 4. Gas

`real_gas`, `real_end_to_end`:

| | 128 signatures | 400 signatures |
|---|---:|---:|
| execution | 32,747 (π2v5 34,345) | 40,982 (42,605) |
| `FIELD_MUL` | 839 | 1,055 |
| claims, frame | 6, 241 B | 6, 241 B |
| standard / floor | 57,067 / 64,376 | 65,278 / 64,376 |
| **paid** | **64,376** | **65,278** |

The verifier's phases at 128 (gas): indicators 9,770 (the pairs, unchanged), pushes 9,476 (every group now, ports
included: the port groups' `Δ`, `Φ` and `R` fraction gone), claims 3,585 (three encoded instead of four), identity and
claims 2,514, fold 2,246, inversion 1,208, public side 544 (`c(α)`, as `Φ` was). At 400 signatures the standard rate
binds (305 pairs): the pairs' indicators are the lever there (`fable-ideas.md` §5), not this protocol.

## 5. Prover time and memory (measured)

The pipeline (`tests/pipeline.rs`: trace of 128 signatures → π1-rec4 and its openings → π2's witness, proof and
openings), 8 threads, one run = 3 warm passes (median), runs interleaved base / π2v7. Base
= `night-opt` `6fbd6a5a`; π2v7 = `c7e094aa` (`Q`'s leading `11 N` words held). Low = the pipeline's default
(`prover::Memory::Low`), Fast = `PIPELINE_FAST`. Phases: π1 / π1's openings / π2's witness / π2's proof / π2's openings.

**Intel Core Ultra 7 265** (AVX2 + GFNI + 256-bit VPCLMULQDQ, 8 P-cores `taskset -c 0-7`, `-C target-cpu=native`):

| | base | π2v7 | Δ |
|---|---:|---:|---:|
| Low: total (3 runs) | 5.257 / 5.331 / 5.323 s | **4.381 / 4.358 / 4.381 s** | **−0.94 s (−17.7%)** |
| Low: phases (a run) | 1.72 / 0.45 / 0.02 / 1.72 / 1.44 | 1.71 / 0.45 / 0.02 / 1.44 / 0.77 | π2 −0.28, openings −0.67 |
| Low: live peak / warm RSS | 5.77 GB / 7.7–8.4 GB | **5.23 GB** / 6.4–7.9 GB | −0.54 GB live |
| Fast: total (`c7e094aa`; 3 runs of `f44a9425` before: 4.047 / 4.056 / 3.965 against 4.744 / 4.762 / 4.764) | 4.656 s | **3.934 s** | −0.72 s (−15.5%) |
| Fast: live peak / warm RSS | 9.53 / 13.25 GB | 8.49 / 9.5 GB | −1.04 GB live |

**AMD EPYC 9355P** (AVX-512, `taskset -c 0-7`; binaries built with `AGENTS.md`'s Zen 5 flags):

| | base | π2v7 | Δ |
|---|---:|---:|---:|
| Low: total (3 runs) | 2.669 / 2.675 / 2.661 s | **2.193 / 2.202 / 2.198 s** | **−0.47 s (−17.7%)** |
| Low: phases | 0.88 / 0.22 / 0.01 / 0.86 / 0.71 | 0.88 / 0.22 / 0.01 / 0.73 / 0.37 | π2 −0.13, openings −0.34 |
| Low: live peak by phase (π1, π2's proof, π2's openings) | 5.23 / 4.85 / 5.76 GB | 5.23 / **4.04** / **4.89** GB | π2's peak −0.87 GB |
| Fast: total (2 runs) | 2.402 / 2.418 s | **2.039 / 2.042 s** | −0.37 s (−15%) |
| Fast: live peak / warm RSS | 9.52 / 13.25 GB | 8.48 / 11.5–11.9 GB | −1.04 GB live |

Where π2's time went (AMD EPYC 9575F, 8 threads, `PI2_PROFILE=1`, Fast): `Q`'s commitment 0.31 s (36 nonzero lanes of 64, its
leaves' 20 zero lanes a SHAKE block from a precomputed state; 0.34 s with `12 N` words held), `q` on `D` 0.27 s (`w`,
`h` on `D` 0.07, numerators 0.15, coefficients 0.04: no `P` transform, no `q_P` column, no `Φ`), `h` on `V` 0.07 s;
openings: `Q` 0.27 s (one claim, where π2v5 batched two), setup 0.05, `W` 0.03.

**Memory.** With π2's peak down to 4.04 / 4.89 GB (proof / openings, Low), the pipeline's live peak is now π1's phase
(5.23 GB, unchanged: π1's prover). Reaching 4 GiB needs π1's prover (Flock's witness, `rprov.md` §1.3) and about 0.6
GB more off π2's openings (`Q`'s 1.48 GB stack, its 0.67 GB tree, the level-1 message): not attempted here.

## 6. `κ`'s removal: not done here (done in π2v8, `rgas2.md`)

Sending `κ(t)` costs 24 B (1,536 gas at the floor). It cannot be dropped inside the PIOP: the verifier needs `σ(t)` and
`κ(t)` apart (`σ(t)` enters the claim on `Q`'s point through `c_h`, `κ(t)` its value), and any claim's value is a
number the contract must compute, so a setup claim on a fixed combination of the two still needs one sent value per
unknown. Removing `κ` means a setup without constants: the circuit's constants (ι's round-constant bits, the sponges'
padding and capacity words) as role variants on cosets periodic across permutations (about 86 more pairs, at about 76
gas a pair: +6.5K execution, which makes the standard side bind near 63.5K at 128 signatures: −0.9K at best, and +5K
at 400) or as public terms of `c(α)` (thousands of fractions). It is a circuit-layout change (`rd8t`'s ground), worth
revisiting with aligned regions (`fable-ideas.md` §5), where role cosets periodic across permutations come with the
layout.

## 7. Independent adversarial review (2026-12-19)

An independent reviewer, given the diff and `PI2.md` but not §3's argument, derived the soundness argument from `reduce`,
`prover.rs` and `circuit.rs` and found **no soundness break**. It matched §3 round by round: `ρ` at 16/|E|, `t` at
`(4N + 1)/|E|` over `L_W L_Q`, the layout lemma, `(2N + 2J + 1)/|E|` for `α, γ` over `L_W`. It found the limb-code-3
aliases harmless, and checked that every division is covered by the one nonzero requirement. Its own attack, run on a
copy, was `Cheat::FixSum`: `h` moved at one position after `h_on_v`, so that `Σ_V h = c(α)` and `H` fits its slot,
with `q` made from the moved `h`. Every one of 32 broken-copy variants, a dishonest port with the sum fixed at 8 holes
and at 3 positions, and a hole moved off zero, left a false claim. Its findings, all low, are fixed:

- `Circuit::check` now requires the holes to be zero, the relation π2v7 proves;
- stale docs: `pi2/mod.rs`, `Reduced`, `pipeline.rs`, `adapt.rs`, `circuit.rs`, the public term's doc.

## 8. On top of D8t and the frame scan (merged 2026-12-19)

`night-opt`'s frame scan (`fscan`: no index byte) and `rd8t`'s D8t (π2's Keccak-f in rows of 8, 8 fold values,
`48a79f0d`) merged into this branch. The PIOP is unchanged (`r = 3`), the transcript stays `leanvm-rec-pi2v7` (the IV
binds the circuit's digest, so its rows), and π2v7's overlap with D8t was only the transcript's name and the pins.

| 128 signatures | D8t (π2v5's PIOP, `rd8t.md`) | **D8t + π2v7** |
|---|---:|---:|
| calldata | 401 B (index byte; 400 with the scan) | **400 B** (8 fold values, `σ(t)`, `κ(t)`) |
| claims, frame | 7, 281 B | **6, 241 B** |
| execution | 22,715 | **21,073** |
| standard / floor | (floor binds) / 55,648 | 42,293 / 52,024 |
| **total** | 55,648 (55,584 with the scan) | **52,024** |
| at 400 signatures | | **52,024** (execution 21,665; the floor binds) |
| contract code | | 9,527 B |
| π2's soundness | | 148.20 bits (`W`'s fold of degree 7) |

Prover (the pipeline, 8 threads, 3 warm passes a run, interleaved with D8t's own tip `48a79f0d`):

| | D8t | D8t + π2v7 | Δ |
|---|---:|---:|---:|
| AVX2, Low: total | 5.183 / 5.203 s | **4.218 / 4.235 / 4.227 s** | **−0.97 s (−18.6%)** |
| AVX2 Low: π2's proof / openings | 1.65 / 1.41 | 1.37 / 0.75 | |
| AVX2 Low: live peak / warm RSS | 5.83 / 7.3–9.3 GB | **5.30** / 6.5–6.9 GB | |
| AVX2 Fast: total | 4.725 s | **3.952 s** | −0.77 s |
| AVX-512, Low: total | 2.641 / 2.645 / 2.644 s | **2.153 / 2.153 / 2.158 s** | **−0.49 s (−18.5%)** |
| AVX-512 Low: live peak / warm RSS | 5.83 / 7.3–7.7 GB | **5.29** / 6.5–6.9 GB | |
| AVX-512 Fast: total | 2.373 / 2.370 s | **2.004 / 1.988 s** | −0.38 s |
| AVX-512 Fast: live peak / warm RSS | 9.59 / 13.1–13.3 GB | 8.55 / 10.2–11.8 GB | |

(One D8t run on the Core Ultra printed nothing, a failed start; the two others are shown.) Tests on the merge: every default
`leanvm_rec` test, `pi2_real` (`real_gas`, `real_end_to_end` at 128 and 400 signatures with every frame and calldata
attack, the dropped-claim fallback at 664 B) and the pipeline's pins (`681a57d7`, `412c8976` for π2's stream and
openings).
