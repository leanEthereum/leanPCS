<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# S32's sumcheck fold: benchmark 2.b (906 B, 62,984 gas)

Benchmark 2.b since 2026-12-23: π2 in S32's rows of 32 at `2^23` ([`s32gas.md`](s32gas.md)), the row's 32 fold
values replaced by a sumcheck. `Spec::of` takes it in rows of 32 or more (`verifier::Fold::Sumcheck`); D8t (2.a) keeps
the fold values, its proofs, contract and pins unchanged. Explored on the branches `x5h-s32diet` and `x5h-s32diet-2`.

## 0. Result

| 8 signatures (`keccak8_rec4`) | S32 with the fold values (2.b until 2026-12-23) | **2.b: S32 + sumcheck fold** |
|---|---:|---:|
| values after `t` | 33 (32 fold values, `σ(t)`) | **23** (21 sumcheck coefficients, 2 scaled evaluations) |
| proof frame (transcript) | 1,146 B (1,040) | **906 B** (800) |
| π2's claims (statement) | 3 (6) | 4 (7): `W` twice |
| PIOP execution | 49,139 | **39,777** (40,003 at 128 signatures) |
| standard / floor | 74,703 / 78,344 | 61,501 / **62,984** |
| **paid gas** (8, 128 and 400 signatures) | 78,344 | **62,984 (−15,360, −19.6%)** |
| contract code (EIP-170: 24,576) | 22,718 B | 18,586 B (18,691 at 128) |
| π2's soundness (`Q/ε`, `Q = 2^64`, `listHi`) | 148.62 bits | 148.62 bits (the `t` round; the sumcheck 169.3) |

The paid gas is the floor, 64 · 906 + 5,000. The prover's cost: `W` opened twice and a seventh opening aggregated (§5).

## 1. Why the row's values, and what does not work

The identity at `t` reads the row's cells `v_c = w(t + ω_c)`, `c < 32`, through `P_v(t) = v_0 + w_m Σ_g (N_g/D_g)(E_g(v)
+ v_0)`: quadratic `E_g` reading all 32 offsets (103 distinct products on the 8-signature circuit). π2v10 sends the 32
fold values `a_k` and binds them by one claim on `W` at `(ρ, …, ρ^16, w_5, …)`.

- **Recomputing some values**: at a random `t` the 32 cells are values of a polynomial of degree `N` at 32 points, with
  no relation between them, and every offset is read. Dead.
- **A combination checked by an extra claim**: the verifier needs a quadratic form of the cells, and even a linear
  combination of the cells is no tensor in the cube (`w_l(ω_c)` depends on every bit of `c` from `l` up). Dead.
- **The values in a committed oracle**: a root and an answer (64 B) and the formulas' coefficients in `2^10` slots.
  Dead.
- **A sumcheck in the fold values' basis**: what works (§2). The quadratic form in the `a_k` (a cube: `a_k = ĝ(k)`, `ĝ`
  the multilinear `W`'s claims evaluate at `(·, w_5, …, w_{m−1})`) is `Σ_{k_1, k_2} M(k_1, k_2) a_{k_1} a_{k_2} + …`:
  `2r = 10` rounds of degree 2, two claims on `W` at the end.

## 2. The protocol (`verifier::reduce_sumcheck`, `prover::sumcheck_fold`)

Everything the identity reads of the cells is one number,

`Θ = X v_0 + Y A(v)`, `X = t C_d B ((α + σ(t)) + (α + t)) = t C_d B (σ(t) + t)`, `Y = t C_d w_m (α + t)`,

`A / B` the pushes' fraction (`B` reads no cell), so that `num_1 = w_m c_h C_n B + Θ` (π2v10's identity, regrouped:
`verifier::theta_coefficients`). In the fold values (`v = A_t a`, `A_t[c][k] = eq(k, y(c))`), `Θ` is a quadratic form
`Σ M'(k_1, k_2) a_{k_1} a_{k_2} + Σ L'(k) a_k + Θ_0`. The stream after `Q`'s commitment and `t`:

- a sumcheck of `F(k_1, k_2) = M'(k_1, k_2) a_{k_1} a_{k_2} + L'(k_1) a_{k_1} [k_2 = 0] + Θ_0 [k_1 = k_2 = 0]` over
  `x = k_1 + 2^r k_2 ∈ {0,1}^{2r}`, top bit first, every round of degree 2: round 0 sends `c_0, c_1, c_2` and **defines
  `Θ = c_1 + c_2`**, rounds 1 … 9 send `c_0, c_2` (`c_1` is the running sum plus `c_2`); a challenge each;
- `g_1 = ĝ(r_1) / eq(0, r_1)` and `g_2 = ĝ(r_2) / eq(0, r_2)` (`r_1`, `r_2` the point's low and high halves).

**The last round.** `F(r) = M̃'(r_1, r_2) ĝ(r_1) ĝ(r_2) + L̃'(r_1) ĝ(r_1) eq(0, r_2) + Θ_0 eq(0, r_1) eq(0, r_2)`, with
`M̃'(r_1, r_2) = Σ_{a, b} M_ab p_a q_b`, `p_c = eq(y(c), r_1)`. Divided by `e_1 e_2 = eq(0, r_1) eq(0, r_2)`, a cell
weighs `g_1 p_c`, a product `(g_1 p_a)(g_2 q_b)`, a constant 1: the verifier evaluates **π2v10's pushes' fraction**
with its atoms substituted (`verifier::pushes_bilinear`, `formula_bilinear`), `p̂ = g_1 eq(y(·), r_1)` a tree of 31
products (`verifier::eq_cells`). Sending `g_i` rather than `ĝ(r_i)` keeps one accumulation.

**`σ(t)` is not sent.** The last round's check `F(r) = e_1 e_2 (X p̂_0 + Y A(p̂, q̂))` is affine in `σ(t)`, and nothing
before it reads `σ(t)`. The verifier solves it,

`σ(t) = t + (F(r) + e_1 e_2 Y A) / (e_1 e_2 t C_d B p̂_0)`, the denominator required nonzero,

and the setup's claim asserts the solution.

**The claims** (contract order): `W` at `(r_1, w_5, …, w_{m−1})` value `g_1 e_1`; the setup at `t`'s digits value
`σ(t)`; `Q` as π2v10; `W` at `(r_2, w_5, …)` value `g_2 e_2`. The transcript is `leanvm-rec-pi2v10-sumcheck` (the IV
binds the circuit, not the fold, and the tests run both folds on one circuit). The prover reads `Θ`'s coefficients off
the verifier's own `pushes_bilinear` at unit vectors (~180 evaluations: milliseconds), changes basis with `A_t`, and
runs the sumcheck on 1,024-entry tables. `W` is opened twice (`Stack::open_ref`, then `open_once`).

## 3. Indicators by runs (`verifier::IndicatorRun`)

A group's pairs in one block whose roles form a coset `k + R` of a subspace of the row have denominators `X + γ(ρ)`,
`ρ ∈ R` (`γ = Ẑ_s` on the row: `F_2`-linear, injective). Their sum is `c_R / Z_R(X)`, `Z_R` the subspace polynomial of
`γ(R)` (`Z_{j+1}(x) = Z_j(x)(Z_j(x) + κ_j)`, `κ_j = Z_j(γ(b_{j+1}))`, `c_R = Π κ_j`): the same rational function, for
`dim R` products instead of `2^{dim R}`. In rows of 32 a glue region's four units share a relative formula, and whole
blocks of one group are common. The greedy split into largest cosets (`indicator_runs`) takes the indicators' execution
from 16.4K to 6.6K gas. D8t's groups are one role each: nothing to merge.

## 4. Soundness (`params/leanvm_rec_params.py`, "2.b")

π2v8's argument (`rgas2.md` §3, `rlcvp.md` §3) with the `ρ` fold replaced. Fix `W`'s and `Q`'s list elements (bound
before `t`). The sumcheck's `2r` rounds, each of degree 2 with its challenge drawn after its coefficients, show that the
`Θ` the verifier uses is `Σ F` for the list element's fold values, except for events of probability `2 · 2r / |E|`,
given the last round's check with `g_1 e_1 = ĝ(r_1)` and `g_2 e_2 = ĝ(r_2)`, which `W`'s two claims assert. Then `Θ =
X v_0 + Y A(v)` for the true cells, and π2v8's steps 2–4 apply unchanged (`t`, degree `4N + 1`; the layout lemma; the
copy argument). The union over `L_W L_Q` (824 · 414 at `2^23` / `2^27`, `listHi`):

| round | error | after the lists |
|---|---|---:|
| copy argument `(α, γ)` | `(2N + 2J + 1)/|E|` over `L_W` | 158.3 |
| `t`: `I`, degree `≤ 4N + 1` | over `L_W L_Q` | **148.6** |
| the sumcheck, 10 rounds of degree 2 | `20/|E|` over `L_W L_Q` | 169.3 |
| `W`'s two claims answered by one table | `C(L_W, 2) · n / |E|` (leanPCS's out-of-domain binding) | ≈169.1 |

**148.62 bits** as `Q/ε` at `Q = 2^64`; the recursion stays π1-rec4's (137.63 bits at 8 signatures). `W`'s two claims
must be answered by the same list element, which leanPCS's out-of-domain answer gives (`docs/PCS_CLAIM.md`; without it
the `t` round's union over `L_W² L_Q` would give 138.9 bits).

**Solving for `σ(t)` changes nothing**: the verifier accepts iff the one that reads `σ(t)` would, on the stream with the
true `σ(t)` inserted, and `p̂_0 ≠ 0`. The setup's claim holds iff the solution is the true `σ(t)`, iff that check holds
with it; the setup is a fixed table, its root bound by its out-of-domain answer, so `σ(t)` is a function of `t` and
absorbing it bound nothing. **Completeness**: π2v10's nonzero requirements and `p̂_0 ≠ 0`, `e_1 e_2 ≠ 0`, at most
`2r / |E|` more. Reviewed independently twice (2026-12-23): sound. The Lean (`formal/`) states neither S32 nor this
fold.

## 5. Prover and aggregation

The prover's sumcheck is milliseconds; the cost is `W`'s second opening (about 0.02 s on x86) and a seventh opening in
the aggregation (`mobile/aggregate`). Before and after, on an idle AMD Ryzen 7 PRO 8700GE (8 threads, `taskset -c
0-7`, the 8-signature trace; `tests/pipeline.rs`, `Memory::Low`, three interleaved runs of 5 warm passes; the
aggregation two runs a mode, median of 5; 2.b measured on `x5h-s32diet`, whose prover differs only by sending `σ(t)`):

| | S32, fold values (6 openings) | **2.b** (7 openings) |
|---|---:|---:|
| prover (π1 + π2) | 1.468 s, 1.86 GB | 1.491 s (+1.6%), 1.87 GB |
| aggregation, default / low memory | 0.881 / 1.35 s | 0.947 / 1.51 s |
| **end to end**, default / low memory | 2.35 / 2.82 s | **2.44 / 3.00 s** (+3.8% / +6.4%) |
| aggregate proof | 325,488 B | 332,272 B |

Phones: [`docs/mobile/PHONES.md`](../mobile/PHONES.md).

## 6. Tests

- `tests/pi2.rs` (rows of 16, both folds through `Spec::with_fold`): `small_d16v_sumcheck` (the honest proof's four
  claims hold and its openings prove them; a flipped stream byte gives claims the openings do not prove; broken pushes,
  a public element or the public input changed: a false claim), `contract_d16v_sumcheck` (the contract = the Rust
  verifier word for word, flipped and cut calldata rejected, `g_1 = 0` rejected as degenerate),
  `sumcheck_fold_rejects_a_false_theta` (the generic attack: `Θ` sent off, the later rounds honest, `g_1` solved so
  that the last round checks: the solved `σ(t)` is not the setup's, and its claim is false).
- `tests/pi2_real.rs` with `PI2_ROWS=32`: `real_gas` (parity on the real circuits at 8, 128 and 400 signatures),
  `real_end_to_end` (the four openings verified by `lean_pcs_verifier`, the contract's statement the seven claims',
  every one of 866 calldata bytes flipped at two bits rejected, the frame attacks), pinned at 8 and 128 signatures.
- The synthetic circuits are rows of 16 (no shared atoms, no multi-pair runs); the real S32 circuit covers both (its
  openings verify only if the runs' indicator sums are the pairs').

## 7. What is left

860 B (60K gas) needs two fewer values, and no cheap one is left:

- `g_2` solved from the same check: +6K execution, so the standard side (61.5K) would bind near 67K;
- round 0's third value: `Θ` and `Q`'s value are two unknowns of one identity;
- one claim on `W` (`r_1 = r_2`): sums `F` over the diagonal only, unsound;
- π1's three claim hashes (120 B): `pcs_statement` needs each one.
