<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `s32diet`: S32's calldata cut by a sumcheck over the row (930 B, 64,520 gas)

Base: `zk-with-basic-WHIR` `e4725d84` (S32, `docs/night/s32gas.md`: π2 in rows of 32 at `2^23`, 1,146 B, 78,344
gas). Goal: keep S32's prover, cut its calldata toward 860 B (60K gas). **The sumcheck fold is an option**
(`PI2_FOLD=sumcheck`, `verifier::Fold::Sumcheck`, `Spec::with_fold`); D8t and S32 with the fold values are unchanged
(their proofs, contracts and pins).

## 0. Result

| 8 signatures (`keccak8_rec4`) | S32 | **S32 + sumcheck fold** |
|---|---:|---:|
| values after `t` | 33 (32 fold values, `σ(t)`) | **24** (`σ(t)`, 21 sumcheck coefficients, 2 scaled evaluations) |
| proof frame (transcript) | 1,146 B (1,040) | **930 B** (824) |
| π2's claims (statement) | 3 (6) | 4 (7): `W` twice |
| PIOP execution | 49,139 | **37,330** (128 signatures: 37,529) |
| standard / floor | 74,703 / 78,344 | 59,438 / **64,520** |
| **paid gas** | 78,344 | **64,520 (−13,824, −17.6%)**; 128 signatures the same |
| contract code (EIP-170: 24,576) | 22,720 B | 18,253 B |
| π2's soundness (`Q/ε`, `Q = 2^64`, `listHi`) | 148.62 bits | 148.62 bits (the `t` round; the sumcheck 169.3) |
| π2's openings | 3 | 4 (`W` opened twice) |
| prover, 8 threads x86 (π1 + π2) | 1.17 s (`s32gas.md`) | about 1.21 s (+0.04: `W`'s second opening; §5) |
| aggregation of the openings, low-memory / default | 1.13 / 0.81 s (6) | 1.22 / 0.86 s (7) |

The paid gas is the floor: 64 · 930 + 5,000. The standard side is 5,082 below it, so execution is no longer the
limit. 860 B needs three fewer values (§6).

## 1. Why S32 sends 32 values, and the four ideas

The identity at `t` reads the row's cells `v_c = w(t + ω_c)`, `c < 32`, through `P_v(t) = v_0 + w_m Σ_g (N_g/D_g)(E_g(v)
+ v_0)`. The `E_g` are quadratic, and S32's groups (relative to the role) read all 32 offsets: 103 distinct products,
each offset read by 9 to 93 groups (measured on the 8-signature circuit). The fold claim on `W` at `(ρ, …, ρ^16, w_5,
…)` binds the values it spans (`ideas.md` §4.6).

1. **Recompute some values.** At a random `t` the 32 values are those of a polynomial of degree `N` at 32 points:
   no relation holds between them, and no constant or setup column enters the cells (the setup is `σ` alone; `κ` is
   zero). The cells an identity never reads could be dropped only if the fold claim's point gave them weight zero, and
   S32's formulas read every offset. Dead.
2. **A random combination checked by an extra claim.** A claim checks a value the contract computes, at a point whose
   weights on the row are a tensor (`eq(z, k)` on the fold values' cube). The verifier needs a quadratic form of the
   cells, not a linear one; and even a linear combination `Σ_c λ_c v_c` with verifier-chosen `λ` is no tensor (the
   cells sit at `y(c) = (w_l + ω_{c >> l})_l`, a triangular image of the cube: `w_l(ω_c)` depends on every bit of `c`
   from `l` up, `w_0(x) = x` never vanishes on the row). A claim saves calldata only as the last step of a reduction.
3. **A second short round.** This is what works, as a sumcheck (§2): the quadratic form in the 32 fold values `a_k`
   (which *are* a cube: `a_k = ĝ(k)`, `ĝ` the multilinear that `W`'s claims evaluate at `(·, w_5, …, w_{m−1})`) is
   `Σ_{k_1, k_2} M(k_1, k_2) a_{k_1} a_{k_2} + …`: `2r = 10` rounds of degree 2, two claims on `W` at the end.
4. **The values in a committed oracle opened at `t`.** Committing them costs a root and an answer (64 B) and leaves
   the verifier without them; a commitment holding the formulas' selector-weighted coefficients (so that the verifier
   need not evaluate them) has `2^10` slots of `N` per `(k_1, k_2)`, or ~135 non-tensor slots: far past leanPCS's
   sizes. Dead.

**The execution was the other wall.** S32's verifier spends 49K of execution (indicators 16.4K for 304 pairs, formulas
15.2K, the cells' fold 5.6K). Its standard side is `15.7 · bytes + execution + 7,600`, so at 860 B it would bind at
70K whatever the calldata: a cut of the bytes alone buys little. §3 cuts the indicators by two thirds.

## 2. The sumcheck fold (`verifier::reduce_sumcheck`, `prover::sumcheck_fold`)

Everything the identity reads of the cells is one number,

`Θ = X v_0 + Y A(v)`, `X = t C_d B ((α + σ(t)) + (α + t))`, `Y = t C_d w_m (α + t)`,

`A / B` the pushes' fraction (`B` reads no cell), so that `num_1 = w_m c_h C_n B + Θ` (π2v10's identity, regrouped:
`verifier::theta_coefficients`). In the fold values, with `v = A_t a` (`A_t[c][k] = eq(k, y(c))`), `Θ` is a quadratic
form `Σ M'(k_1, k_2) a_{k_1} a_{k_2} + Σ L'(k) a_k + Θ_0`. The stream after `Q`'s commitment and `t`:

- `σ(t)`;
- a sumcheck of `F(k_1, k_2) = M'(k_1, k_2) a_{k_1} a_{k_2} + L'(k_1) a_{k_1} [k_2 = 0] + Θ_0 [k_1 = k_2 = 0]` over
  `x = k_1 + 2^r k_2 ∈ {0,1}^{2r}`, top bit first: every round of degree 2 (each variable of `F` meets at most two
  multilinear factors); round 0 sends `c_0, c_1, c_2` and **defines `Θ = c_1 + c_2`**, rounds 1 … 9 send `c_0, c_2`
  (`c_1` is the running sum plus `c_2`); a challenge each;
- `g_1 = ĝ(r_1) / eq(0, r_1)` and `g_2 = ĝ(r_2) / eq(0, r_2)` (`r_1`, `r_2` the point's low and high halves).

**The last round without a second accumulation.** `F(r) = M̃'(r_1, r_2) ĝ(r_1) ĝ(r_2) + L̃'(r_1) ĝ(r_1) eq(0, r_2) +
Θ_0 eq(0, r_1) eq(0, r_2)`, and `M̃'(r_1, r_2) = Σ_{a, b} M_ab p_a q_b` with `p_c = eq(y(c), r_1)` (`Σ_k eq(k, y)
eq(k, r) = eq(y, r)`). Dividing by `e_1 e_2 = eq(0, r_1) eq(0, r_2)`, the weights become: a cell `g_1 p_c`, a product
`(g_1 p_a)(g_2 q_b)`, a constant 1. So the verifier evaluates **the same pushes' fraction as π2v10**, its atoms
substituted (a cell → `p̂_c`, a product → `p̂_a q̂_b`, `v_0 → p̂_0`; `verifier::pushes_bilinear`,
`formula_bilinear` for products of linear forms with constants), and checks `F(r) = e_1 e_2 (X p̂_0 + Y A(p̂, q̂))`
(`RecSumcheck`), no inversion (§12: on `x5h-s32diet-2` the check is solved for `σ(t)` instead). `p̂ = g_1 eq(y(·), r_1)` is a tree of 31 products (`verifier::eq_cells`: the odd child
is the even one plus the parent, as π2v10's fold). Sending `g_i` rather than `ĝ(r_i)` is what keeps one accumulation:
deriving one of them would need the bilinear and the other parts apart (two numerators a group, +2 products × 110
groups ≈ +6K execution against 1,536 gas of calldata).

**The claims** (contract order): `W` at `(r_1, w_5, …, w_{m−1})` value `g_1 e_1`, the setup at `t`'s digits value
`σ(t)`, `Q` as π2v10, `W` at `(r_2, w_5, …)` value `g_2 e_2`; the verifier requires `e_1 e_2 ≠ 0` (else `g_i` would be
free). The transcript is `leanvm-rec-pi2v10-sumcheck` (the IV binds the circuit, not the fold, so the name keeps the
streams apart). The prover reads `Θ`'s coefficients off the verifier's own `pushes_bilinear` at unit vectors (1 + 32 +
the formulas' product pairs, ~150 evaluations of 110 groups: milliseconds), changes basis with `A_t`, and runs the
sumcheck on 1,024-entry tables. `W` is opened twice (`Stack::open_ref`, then `open_once`).

## 3. Indicators by runs (`verifier::IndicatorRun`)

A group's pairs in one block whose roles form a coset `k + R` of a subspace of the row have denominators `X + γ(ρ)`,
`ρ ∈ R` (`γ = Ẑ_s` on the row: `F_2`-linear, injective since `V_r ∩ U_s = 0`). Their sum is `c_R / Z_R(X)`, `Z_R` the
subspace polynomial of `γ(R)` (`Z_{j+1}(x) = Z_j(x)(Z_j(x) + κ_j)`, `κ_j = Z_j(γ(b_{j+1}))`, `c_R = Π κ_j`, the
logarithmic derivative of a linearized polynomial): **the same rational function**, so the same `P_v` and the same
proof, for `dim R` products instead of `2^{dim R}`. In rows of 32 a glue region's four units share a relative formula
(roles `8u + k`), and whole blocks of one group are common (one block holds 32 pairs of one formula). The greedy split
into largest cosets (`indicator_runs`) took the indicators from 16.4K to 6.6K. It needs no prover change and could
serve S32 as is (left out to keep S32's contract and pins unchanged; it alone would not change S32's paid gas, which
the floor sets).

## 4. Soundness (`params/leanvm_rec_params.py`, "S32 with the sumcheck fold")

π2v8's argument (`rgas2.md` §3, `rlcvp.md` §3) with step 1 replaced. Fix `W`'s and `Q`'s list elements (bound before
`t`). The sumcheck's `2r` rounds, each of degree 2 with its challenge drawn after its coefficients, show that the `Θ`
the verifier uses is `Σ F` for the list element's fold values, unless one of `2 · 2r / |E|` events, provided the last
round's check holds with `g_1 e_1 = ĝ(r_1)` and `g_2 e_2 = ĝ(r_2)`, which `W`'s two claims assert (`e_1 e_2 ≠ 0`
required). Then `Θ = X v_0 + Y A(v)` for the true cells, and π2v8's steps 2–4 apply unchanged (`t`, degree `4N + 1`;
the layout lemma; the copy argument). The union over `L_W L_Q` (824 · 414 at `2^23` / `2^27`, `listHi`):

| round | error | after the lists |
|---|---|---:|
| copy argument `(α, γ)` | `(2N + 2J + 1)/|E|` over `L_W` | 158.3 |
| `t`: `I`, degree `≤ 4N + 1` | over `L_W L_Q` | **148.6** |
| the sumcheck fold, 10 rounds of degree 2 | `20/|E|` over `L_W L_Q` | 169.3 |
| `W`'s two claims answered by one table | `C(L_W, 2) · n / |E|` (leanPCS's out-of-domain binding) | ≈169.1 |

**148.62 bits** as `Q/ε` at `Q = 2^64` (S32's; with the Johnson lists `jl` 153.14). The recursion stays π1-rec4's.
Completeness: π2v10's nonzero requirements and `e_1 e_2 ≠ 0` (`10/|E|`). One more ingredient than π2v10: `W`'s two
claims must be answered by the same list element, which leanPCS's out-of-domain answer gives (`docs/PCS_CLAIM.md`;
without it, the `t` round's union over `L_W² L_Q` would give 138.9 bits). The Lean (`formal/`) does not state it (nor
S32).

## 5. Numbers

Gas: `pi2_real`'s `real_gas` and `real_end_to_end` (`PI2_ROWS=32 PI2_FOLD=sumcheck`), on the AMD Ryzen 7 PRO 8700GE.
The verifier's phases at 8 signatures (gas): push formulas 14,720, indicators 6,552 (S32: 16,382), claims 4,310 (four
encoded), the cells' eq trees 3,587 (S32's fold 5,621), identity 2,044, transcript 1,528 (14 hashes), inversion 1,208,
the sumcheck's rounds 476.

**Prover** (`tests/pipeline.rs`, the 8-signature trace, `Memory::Low`, 8 threads `taskset -c 0-7`, Intel Core Ultra 7
265; three runs a fold interleaved, 5 warm passes each). The host carried a load of 7–10 from other work, so the
medians are noise (1.2–2.6 s for both); the best passes, π1 / π1's openings / π2's proof / π2's openings / total:

| | S32 | S32 + sumcheck fold |
|---|---|---|
| best pass | 0.138 / 0.071 / 0.711 / 0.229 / **1.148 s** | 0.14 / 0.07 / 0.719 / 0.264 / **1.208 s** |
| peak RSS (warm passes) | 1.87 GB | 1.90 GB |

The difference is `W`'s second opening (+0.035 s: `W` at `2^23` words, opened from its kept tree); the sumcheck's
prover (the form read off the verifier at ~180 unit vectors, a change of basis, ten rounds on 1,024-entry tables) is
milliseconds. On an idle host: S32's 1.17 s (`s32gas.md`) + about 0.04 s, **about 1.21 s** (estimate).

**Aggregation** (`mobile/aggregate`, the statements exported by `examples/recursion_statement.rs`, the same host, 8
threads, median of 5 warm proofs, two runs each, the statement checked against the contract's):

| | S32 (6 openings) | S32 + sumcheck fold (7) |
|---|---:|---:|
| default | 0.809 s, 4.47 GB | 0.862 s (+0.053), 4.83 GB |
| `--low-memory` | 1.127 s, 1.53 GB | 1.219 s (+0.092), 1.63 GB |
| proof | 325,488 B | 332,272 B |

**End to end** (π1 + π2 + the aggregation, x86): S32 about 1.17 + 1.13 = 2.30 s low-memory (1.98 s default); with
the sumcheck fold about 1.21 + 1.22 = **2.43 s** (2.07 s default): **+0.13 s (+6%) for −13.8K gas**. Phones
(estimate from the measured ratios to this host, S25 ≈ 2.3×, A56 / S21 ≈ 7×): about +0.3 s on a Galaxy S25 and +0.9 s
on an A56 or S21, end to end; π2's prover alone +0.1 s / +0.3 s. Not run on a phone.

## 6. Tests

- `tests/pi2.rs`: `small_d16v_sumcheck` (the honest proof's four claims hold and the openings prove them; a flipped
  stream byte is rejected (`RecSumcheck`; §12: none since `σ(t)` is solved for) or gives claims the openings do not prove; 24 broken pushes, a public
  element or the public input changed: a false claim), `contract_d16v_sumcheck` (the contract = the Rust verifier word
  for word, its statement the honest claims', flipped and cut calldata rejected), `sumcheck_fold_rejects_a_false_theta`
  (the generic attack: `Θ` sent off, the later rounds honest, `g_1` solved so that the last round checks: the verifier
  accepts the stream, and `W`'s first claim and `Q`'s are false, on a witness and on a broken one; a round's
  coefficient changed: `RecSumcheck`; §12: the solved `σ(t)` not the setup's, its claim false).
- `tests/pi2_real.rs` with `PI2_ROWS=32 PI2_FOLD=sumcheck`: `real_gas` (parity on the real circuits at 8, 128, 400
  signatures), `real_end_to_end` (the four openings verified by `lean_pcs_verifier`, the contract's statement the
  seven claims', every one of 890 calldata bytes flipped at two bits rejected, the frame attacks), **pinned at 8
  signatures** (`S32sc`).
- The synthetic circuits are rows of 16 (no shared atoms, no multi-pair runs): the generic formula path. The real S32
  circuit covers the shared atoms and the runs (its openings verify only if the runs' indicator sums are the pairs').

## 7. What is left

- **860 B** needs three fewer values. Within this design: `g_2` derived from the last round (−24 B, +~6K execution:
  the standard side would then bind near 65.6K, worse), or the claims merged by a line through `r_1, r_2` (+4 values).
  No cheaper reduction of a quadratic form of 32 values exists here: the cells are not a cube (§1.2), so a sumcheck
  must run in the fold values' basis over both factors (`2 · 5` variables, 2 values each).
- Rows of 16 with the sumcheck fold are worse than with values (`4r + 4 = 20` against 17); rows of 64 would send 28
  (against 65), for no fewer positions (S32's slice row is already 25 state bits, 5 sums, ι and a spare).
- The runs (§3) could go to S32 and D8t's contracts (D8t's groups are one role each: nothing to merge).
- Phones: not run (the prover differs from S32's by the sumcheck's tables and one more opening of `W`; estimate from
  §5's x86 ratio).

## 8. On phones (2026-12-23, Device Farm; proof + aggregation of the openings, low memory)

Every proof and aggregate proof byte-identical to x86's (π2's prints `a01c7928` / `b64b0870`). Seconds, prover (π1 + π2) +
aggregation (`mobile/aggregate`, low memory, the e2e branch's aggregator) = total:

| phone | 2.a (41,480 gas) | 2.b (78,344 gas) | S32 + fold (64,520 gas) |
|---|---:|---:|---:|
| Galaxy S25 | 4.41 + 2.92 = 7.33 | 2.56 + 2.90 = 5.46 | 2.68 + 3.11 = **5.79** |
| iPhone 13 | — | 7.95 + 7.71 = 15.7 | 8.18 + 8.21 = **16.4** |
| Galaxy A56 | 15.52 + 9.31 = 24.8 | 8.44 + 9.01 = 17.5 | 8.71 + 9.72 = **18.4** |
| Galaxy S21 | 16.54 + 9.77 = 26.3 | 9.97 + 9.35 = 19.3 | 10.35 + 9.96 = **20.3** |

The fold costs 5–6% over 2.b end to end (`W`'s second opening, a seventh opening aggregated) for 13,824 less gas, and
is 21–26% faster than 2.a.

## 9. Against today's table (2026-12-23, Device Farm, `docs/mobile/PHONES.md`'s method)

The same phones, builds and aggregation modes as `PHONES.md` at `0a4af615` (the default mode on the 8 GB phones, the
low-memory mode on the 4 GB ones; medians of 2 rounds, the Pixel 3a one). π2's print `a01c7928` and the aggregate
proof (332,272 B, `ee4b82b1`) equal to x86's. Prover + aggregation (7 openings) = total, seconds, and `PHONES.md`'s:

| phone | S32 + fold (64,520 gas) | 2.b (78,344 gas) | 2.a (41,480 gas) |
|---|---:|---:|---:|
| Galaxy S25 | 2.56 + 2.21 = **4.8** | 4.6 | 6.3 |
| Galaxy A56 | 8.63 + 6.46 = **15.1** | 13.9 | 21.2 |
| Galaxy S21 | 9.03 + 7.52 = **16.5** | 14.2 | 20.7 |
| Pixel 3a | 36.9 + 24.9 = **61.8** | 48.6 | 89.6 |

The fold costs 4–16% over 2.b on the 8 GB phones (one run on the Pixel 3a: +27%) and is 20–31% faster than 2.a.

## 10. The last three values (2026-12-23)

860 B is 21 values after `t` (858 B, 59,912 gas). Checked and dead, each for one reason:

- **Round 0's third value.** `Θ` and `Q`'s claim value are two unknowns of one identity at `t`: one is sent.
- **One `W` claim instead of two (`r_1 = r_2`).** Binding bit `i` of `k_1` and of `k_2` by one challenge sums `F` over
  the diagonal only (`(0,0), (1,1)`), not over `{0,1}²`: unsound. Over the full square the rounds are the 2r of §2.
- **`σ(t)`.** A claim on the setup needs its value; `σ` cannot share `W`'s commitment (it is the circuit's).
- **`g_2` derived** from the last round's check: +6K execution (§7), so the standard side binds at about 65K.
- **π1's three claim hashes (120 B).** `pcs_statement` needs each `h40("leanPCS-claim", c)`; a sponge state carried
  instead is 200 B. Two π1 claims would need one commitment for π1's two stages, which its challenges forbid.
- **The phones' aggregation by fewer threads** (low memory, 4 GB phones, `b.pcs`, 8 / 6 / 4 / 2 threads): A14 17.7 /
  19.2 / 20.9 / 23.5 s, A15 17.4 / 18.0 / 20.1 / 23.4 s; 8 stays.

## 11. x86 on an idle host (2026-12-23)

AMD Ryzen 7 PRO 8700GE (load 0.06), 8 threads `taskset -c 0-7`, the 8-signature trace; three runs a fold
interleaved, 5 warm passes each (`tests/pipeline.rs`, `Memory::Low`); the aggregation (`mobile/aggregate`) two runs a
mode, median of 5. π2's prints and the aggregate proofs as on the phones.

| | S32 (2.b) | S32 + sumcheck fold |
|---|---:|---:|
| prover (π1 + π2), median of the runs | 1.468 s | 1.491 s (+0.023, +1.6%) |
| peak RSS (warm passes) | 1.86 GB | 1.87 GB |
| aggregation, default / low memory | 0.881 / 1.35 s (6 openings) | 0.947 / 1.51 s (7) |
| **end to end**, default / low memory | 2.35 / 2.82 s | **2.44 / 3.00 s** (+3.8% / +6.4%) |

§5's estimate (+0.04 s for the prover) was high: `W`'s second opening costs about 0.02 s here.

## 12. `σ(t)` solved for: 906 B, 62,984 gas (branch `x5h-s32diet-2`)

§10 counted the identity at `t` as the only equation. With the sumcheck fold there are two: the identity (which gives
`Q`'s value from `Θ`) and **the last round's check**, `F(r) = e_1 e_2 (X p_0 + Y A(p, q))` with
`X = t C_d B ((α + σ(t)) + (α + t)) = t C_d B (σ(t) + t)` (characteristic 2). It is affine in `σ(t)`, and `σ(t)` enters
nothing before it (`Y`, `A`, the points do not read it). So the stream drops `σ(t)` and the verifier solves:

`σ(t) = t + (F(r) + e_1 e_2 Y A) / (e_1 e_2 t C_d B p_0)`, requiring the denominator nonzero,

and the setup's claim asserts the solution. **Soundness is unchanged**: the verifier accepts iff the old one would
have on the stream with the true `σ(t)` inserted and `p_0 ≠ 0` (the setup's claim holds iff the solution is the true `σ(t)`, iff the
old check holds with it; the setup is a fixed table, its root bound to it by its out-of-domain answer, so `σ(t)` is a
function of `t` and absorbing it into the transcript bound nothing). Completeness loses `p_0 ≠ 0`, at most
`2r / |E|` more (`ĝ(r_1) = 0` or a factor of `eq(y(0), r_1)` zero). Reviewed independently (2026-12-23): sound. The transcript is renamed `leanvm-rec-pi2v10-sumcheck2`.

| 8 signatures (`keccak8_rec4`) | §0 | **σ(t) solved for** |
|---|---:|---:|
| values after `t` | 24 | **23** |
| proof frame (transcript) | 930 B (824) | **906 B (800)** |
| PIOP execution | 37,330 | 39,777 (+2,447: one inversion, its products); 128 signatures 40,003, the same 906 B and 62,984 |
| standard / floor | 59,438 / 64,520 | 61,501 / **62,984** |
| **paid gas** | 64,520 | **62,984 (−1,536)** |
| contract code | 18,253 B | 18,586 B |

The prover only stops sending `σ(t)`: its time and memory are §11's. Tests: `tests/pi2.rs` (the flipped-byte and the
changed-coefficient tests now see the solved `σ(t)` differ from the setup's: the setup's claim false; the false `Θ`
attack as before), `pi2_real`'s `real_end_to_end` (every one of 866 calldata bytes flipped at 2 bits rejected, the
frame attacks rejected, the seven claims proven by the openings), re-pinned (`S32sc`).

**What is left toward 860 B**: two values. `g_2` solved from the same check costs +6K execution (§7), and the
standard side, already 61.5K, would then bind near 67K: worse. No third equation exists.
