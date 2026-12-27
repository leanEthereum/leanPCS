<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# A sumcheck π2 (p4)

Prototype p4 of the recursion's prover-time / gas frontier ([`pareto.md`](pareto.md) §2): π2 proves the same circuit as
the deployed π2 ([`recursion.md`](recursion.md) §1–5: π1-rec4's recorded verifier compiled by
`crates/leanvm/rec/src/circuit`, its rows, formulas, `σ`, ports), by a multilinear PIOP with no quotient. The
8 signatures are still verified by leanVM (π1's proof of the Keccak VM's execution, its real trace); π1 is unchanged.
Code: `crates/leanvm/rec/src/pi2z` (`verifier`, `prover`), the pipeline's `PI2_PIOP=sumcheck`; tests
`tests/pi2z.rs`, `tests/pi2z_real.rs`; the soundness model `params/leanvm_rec_pi2z_params.py`.

## 1. The protocol

Positions `i = y · 2^r + k` (`k` the role, `y` the row; S32: `r = 5`, `N = 2^23`; D8t: `r = 3`, `N = 2^24`), every
table a multilinear in `m` variables, bit 0 first. The tag of position `i` is `ω_i = Σ_j i_j β_j` (the Cantor basis:
linear in the bits, so `id(x) = Σ_j x_j β_j` is the verifier's), `σ`'s table the push tags `ω_{σ(i)}`.

1. `W`, the witness, committed (`2^m` words, its values: no transform). `α, γ` (one wide draw).
2. The helper `H = W / (α + id) + P / (α + σ)`, `P` every position's push (its pair's formula of its row, a port's
   fingerprint at a hole, its own value at a forward), committed as three limbs (`3 · 2^m` words of a `2^{m+2}` stack,
   limb code 3 zero). `τ, λ` (one wide draw); `ϱ_j = τ^{2^j}`.
3. One sumcheck of
   `g(x) = eq(ϱ, x) (H A S + W S + A P(x)) + λ H`, `A = α + id`, `S = α + σ`, claimed sum `λ c(α)`
   (`c(α) = Σ_J F_J / (α + τ_J)` the public side, as in [`recursion.md`](recursion.md) §6), where
   `P(k, y) = W(k, y) + Σ_p sel_p(y) eq(k, role_p)(F_p(c(y)) + c_{role_p}(y))`, `c_j(y) = W(j, y)` the row's cells and
   `sel_p` the multilinear indicator of pair `p`'s aligned block of rows (a product of `eq`s on the row's top bits).
   On the cube `P` is the push and `Z = H A S + W S + A P` vanishes iff `H = W / A + P / S`; so the sum is
   `Σ_x eq(ϱ, x) Z(x) + λ Σ H`. The role variables first (`r` rounds, degree 4: `eq · H · A · S`), then the row
   variables (`m − r` rounds, degree 5: `eq · A · sel · F`, `F` of degree two). Each round sends `c_0, c_2, …, c_d`
   (`c_1` from the claim: in characteristic 2 `s(0) + s(1) = c_1 + … + c_d`).
4. At the point `ρ = (ρ_k, ρ_y)`, in D8t (`Fold::Values`): the row's `2^r` cells `v_j = W(j, ρ_y)` and `σ(ρ)`; then
   `ρ'`. The verifier computes `Θ = W(ρ) S + A P(ρ)`: `W(ρ) = Σ_j eq(ρ_k, j) v_j`, `P(ρ) = Σ_k eq(ρ_k, k) v_k (1 +
   Σ_{p: role k} sel_p(ρ_y)) + Σ_formulas F(v) Σ_{p ∈ F} eq(ρ_k, role_p) sel_p(ρ_y)` (`pi2z::verifier::pushes_at`),
   `A(ρ)`, `eq(ϱ, ρ)`, and solves the last round's value `eq (H A S + Θ) + λ H` for `H(ρ)` (one inversion;
   `eq A S + λ ≠ 0` required).
   **In S32, the block fold** (`Fold::Block`, transcript `leanvm-rec-pi2z-block`; as the quotient π2's,
   [`recursion.md`](recursion.md) §6): every product a formula reads is of two cells of one half of the row, so with
   `b(μ)` the half row's 16 cells on the line through the two halves (`b(μ)_κ = W((κ, μ), ρ_y)`), the cells
   `u = (b(μ), b(μ))`, the weighted cells `p = ((1 + μ) b(μ), μ b(μ))` and the constants weighed `1 + μ`,
   `P(μ) = S Σ_j eq(ρ_k, j) p_j + A P_w(p, u)` is a cubic with `P(0) + P(1) = Θ`. The stream: `P`'s four
   coefficients, `x`, the 16 values `b(x)`, then `ρ'`: 20 values for 33. `σ(ρ)` is not sent: `P(x)` is affine in it
   (`W_p ≠ 0` required), the verifier solves it, and the setup's claim asserts the solution.
5. Three claims (after π1's three in the statement): `W` at `(ρ', ρ'^2, …, ρ'^{2^{r-1}}, ρ_y)` (S32:
   `(ρ', …, ρ'^8, x, ρ_y)`), value the cells' fold `Σ_j eq((ρ'^{2^l}), j) v_j` (S32: of `b(x)`); the setup (`σ`'s
   table, its commitment a constant of the contract) at `ρ`, value `σ(ρ)`; `H` at `(ρ, y_0, y_1)`, value
   `scale · H(ρ)` (`y_0, y_1, scale`: `pi2::verifier::extension`, the limbs weighed `1, Y, Y²`).

The transcript is π2's chain (`evm_link::chain`, the 40-byte state), name `leanvm-rec-pi2z` (S32:
`leanvm-rec-pi2z-block`), the IV as today's
(`pi2::prover::iv`: the circuit's digest, the setup's commitment, `log_n`): the stream up to `α, γ` is the quotient π2's
(π1's claim hashes, the public reads, `W`'s commitment), `pi2::verifier::reduce` hands the rest to
`pi2z::verifier::reduce_rest` when its spec carries the sumcheck's (`Spec::with_sumcheck`), so `pi2::contract`
records and compiles it unchanged and the contract returns `pcs_statement` of π1's three claims (their hashes from the
stream) and π2's three. `κ` (zero in D8t and S32) is the verifier's sparse sum, as before.

## 2. The prover

`pi2z::prover` (S32 at 8 signatures, the EPYC, 8 threads, `tests/pipeline.rs`'s warm medians, 2026-12-27):

| step | |
|---|---:|
| `W` committed (its values) | 0.016 s |
| `P` (the value at each position's tag: `w[σ(i)]`, a port's public term apart) and `H` (eight lanes, one inversion a lane a run of 4096) | 0.019 |
| `H` committed (`3 · 2^23` words) | 0.039 |
| role round 0: `Z` vanishes at both ends of each pair (`H` is made from `W`, `P`), so its `X²`, `X³` coefficients alone; the folds | 0.020 |
| role rounds 1–4, eight pairs a step, and the folds | 0.035 |
| row rounds: each kind of row (its formulas by role) one quadratic form of the cells weighed by `eq(ρ_k, ·)`, on the pair's line; kinds mixed where a fold joins rows of two | 0.025 |
| **π2's proof** | **0.151** |
| openings (`W` 0.013, the setup 0.014, `H` 0.032) | 0.061 |

against the quotient π2's 0.429 s and 0.125 s, measured interleaved ([`pareto.md`](pareto.md) §1): no extension coset,
no `Q` (`11N` words). The proofs from the trace (π1 0.14 s): **0.360 s** against 2.b's 0.695 s (medians of 3
interleaved runs of 5 warm passes); with the aggregation of the six openings (0.432 s; 2.b's 0.435): **0.79 s**
against 1.13 s. Peak RSS 1.32 GB (2.b: 1.87). In D8t's rows (`2^24`)
π2 takes 0.31 + 0.10 s: 0.55 s from the trace, 0.99 s with the aggregation, 2.78 GB.

## 3. Soundness

By the repo's metric ([`recursion.md`](recursion.md) §7): each commitment (`W`, `H`) bound by its out-of-domain answer
to one element of leanPCS's list, read as two words; a query's error over them; the openings `2^-160` a query, charged
once (`params/leanvm_rec_pi2z_params.py`).

1. **The copy argument** (`α, γ`), as the quotient π2's: with `W*` and `H*` the list elements and `α` off the
   poles, `Z* = 0` on the cube gives `H* = W*/A + P*/S` there, and `Σ H* = c(α)` is the linear copy argument's sum,
   whose rational function in `α` is zero iff every pull is its push, every hole zero, every port its value:
   `(2N + 2J + 1)/|E|`. **168.0 bits** in S32 (167.0 in D8t).
2. **The zerocheck and the sum** (`τ, λ`, one wide draw): `Σ_x eq(ϱ(τ), x) Z*(x) + λ (Σ H* − c(α))`. If
   `Σ H* ≠ c(α)`, one `λ` a `τ`; else, if `Z* ≠ 0` on the cube, the polynomial in `τ` is nonzero (the lowest monomial
   of `eq(ϱ(τ), x)` is `τ^x`, so the least `x` with `Z*(x) ≠ 0` keeps its coefficient) of degree `2^m − 1`:
   `2^m / |E|`, **169.0 bits** (168.0).
3. **The rounds**: `g` is fixed once `τ, λ` are drawn (`W*`, `H*`, `σ`, the challenges); a false claim survives a round
   of degree `d` with `d/|E|`: 190.0 bits (degree 4), 189.7 (degree 5).
4. **The cells** `v`: `ρ'` is drawn after them and `W`'s claim is the polynomial `Σ_j eq((ρ'^{2^l}), j)(v_j −
   W*(j, ρ_y))` in `ρ'` (nonzero, lowest monomials distinct), of degree `2^r − 1`: 187.0 bits (189.2).
5. `σ(ρ)` is the setup's fixed table's (its claim, exact); `H(ρ)` solved from the last check is `H*`'s by `H`'s claim;
   `P(ρ)` is the verifier's from the cells.

6. **S32's block fold**: `b(x)` is `W*`'s by `W`'s claim but with `15/|E|` (degree 15 in `ρ'`); the `σ(ρ)` solved is the
   setup's only if the sent `P` agrees with the true cubic at `x`, drawn after it: `3/|E|`; then `P(0) + P(1)` is the
   true `Θ` (as the quotient π2's block fold, [`recursion.md`](recursion.md) §7).

**π2's rounds: 159.99 bits in S32, 159.98 in D8t** (the weakest round 167.0 and 166.0 over two words a commitment,
with the out-of-domain events; the openings the limit), against 159.96 and 159.91 for the quotient π2; **the recursion's
rounds 158.99 bits at 8 signatures, 158.98 at 128** (π1-rec4's and π2's, as `params/leanvm_rec_params.py` composes
them). Over the lists (`listHi`, 824 · 414) the zerocheck's round would be at 150.6 bits, as the quotient π2's `t` at
148.6. The composition, π1's Fiat–Shamir at Keccak-f[1600] and the collisions are as in [`recursion.md`](recursion.md)
§7: π2's circuit is the same, only its PIOP changes. **Completeness**: `C_d ≠ 0`, `eq(ϱ, ρ) A S + λ ≠ 0` and in S32 `W_p(x) ≠ 0`, below
`2^-170`; `α` off the tags (`(α + ω_i)(α + σ_i) ≠ 0` for the prover's inversion).

## 4. Gas and the contract

At 8 signatures (`tests/pi2z_real.rs`, the committed `keccak8_rec4.txt`):

| | S32 (`2^23`) | D8t (`2^24`) |
|---|---:|---:|
| transcript | 3,368 B: claim hashes 120, `W` 64, `H` 64, 5 role rounds × 96, 18 row rounds × 120, the block fold's 4 + 16 values × 24 | 3,272 B (3 role rounds, 21 row rounds, 8 cells and `σ(ρ)`) |
| proof frame | 3,474 B | 3,378 B |
| PIOP execution | 49,073 | 28,600 |
| standard / floor, **paid** | 112,113 / **227,336** (floor) | 90,104 / **221,192** (floor) |
| claims | 6 | 6 |
| contract code (EIP-170: 24,576 B) | 22,027 B | 13,355 B |

At 128 signatures the frames are the same (S32 227,336 gas, 22,162 B of code; D8t 221,192 gas).

Floor-bound: the rounds and the cells are calldata at 64 gas a byte.

## 5. Tests

- `tests/pi2z.rs` (synthetic circuits of `pi2::synth`, rows of 16, both folds): the honest claims hold and their
  openings verify; flipped stream bytes, broken pushes, a public element or the public input changed: a false claim;
  the contract = the Rust verifier word for word (`contract::parity`), its statement the honest claims', calldata
  flipped or cut rejected, a zero half row (the block fold's degenerate `W_p = 0`) rejected by both.
- `tests/pi2z_real.rs` (ignored; `PI2_ROWS`, `PI2_VECTOR`): the real circuit end to end, as `pi2_real.rs`'s
  `real_end_to_end`: openings verified by `lean_pcs_verifier`, the contract's statement that of exactly the six claims,
  `LEANPCS_VERIFIER` with exactly its `limits.execution`, the statement and frame attacks, every calldata byte flipped
  at bits 0 and 7, a broken witness and another public input leaving a false claim; the `BENCH` line.
- The pipeline (`tests/pipeline.rs`, `PI2_PIOP=sumcheck`) checks π2's openings each pass and the proofs deterministic.

## 6. What productionising would take

The Lean (the sumcheck π2's `Spec` and soundness bound: the copy argument is the quotient π2's, the rest a zerocheck and
a sumcheck), an adversarial review, pins at 8 and 128 signatures, and the prover on phones (its tables are `E` after the
first fold: about 1.5 GB at `2^23`). Capacity is the circuit's (S32's `2^23` holds 400 signatures). The contract fits
EIP-170 in S32 with 2.5 KB to spare. The prover's further levers: the row rounds' forms in eight lanes, and the
role rounds' passes fused (both memory-bound now). p3's single setup commitment (five openings) is built on it: p6,
§7.

## 7. p6: with one setup commitment

p6 combines this π2 with p3's single setup commitment (`pi2::one_setup`, [`pareto.md`](pareto.md); the pipeline's
`PI2_PIOP=sumcheck PI2_SETUP=one`). π1's `F` and π2's setup are both fixed tables, committed once as `G`: `F`'s stack
(zero-padded to the block), then `σ`'s table (this π2's setup, the tags `ω_{σ(i)}`, not committed alone:
`pi2z::prover::Setup::uncommitted`, its words adopted by `G`'s stack, `one_setup::SetupStack`). `G`'s root and
out-of-domain answer are constants of the contract and of π2's IV (`one_setup::iv`).

- π2's circuit hashes π1's `C1` and `C2` claims; `F`'s claim (its point, a prefix of π1's batch point, and its value) is
  π2's public data, bound by π2's ports (the dropped-claim path, [`recursion.md`](recursion.md) §5); π1 opens `C1`
  and `C2` alone.
- After π2's stream (§1, unchanged), the line `ℓ(s) = a + s(a + b)` from `F`'s claim at `a = (p_F, 0, …, 0)` to the
  setup's at `b = (ρ, 0, …, 1)` (the last coordinate the block): the prover sends `c_2 … c_n` of `G`'s restriction to
  it (`n = 24` in S32, 25 in D8t), the verifier has `c_0 = v_F` and `c_1 = σ(ρ) + c_0 + Σ c_k` (in S32 `σ(ρ)` is the
  block fold's solved value), draws `s*`, and leaves one claim on `G`: `G(ℓ(s*)) = Σ c_k s*^k`
  (`one_setup::line_reduce`). Five claims: `C1`, `C2`, `G`, `W`, `H`.
- **Soundness**: the hypothesis that `G` is the honest commitment of `F`'s stack and `σ`'s table (as the separate setup
  commitments were); if `F`'s claim or the setup's is false, the true restriction differs from the sent polynomial at
  `0` or `1`, and `G`'s claim holds only if `s*` is a root of their difference: `n/|E|`, 187.4 bits
  (`params/leanvm_rec_pi2z_params.py`'s p6 rows). The other rounds are §3's; one opening fewer to extract. Composed as
  p3's ([`pareto.md`](pareto.md)): the line's `24/2^192` is far below the weakest round, so π2's rounds stay
  **159.99 bits** in S32 (159.98 in D8t) with the openings, and the recursion's rounds 158.99 at 8 signatures; the
  Lean-style bound adds `24/2^192` to the `(2^29 + 2^18)/2^192` a call: **157.11 bits** for π2, **the recursion about
  155.4 bits** as before, π1-rec4's composition and its unbounded terms (π1's Fiat–Shamir at Keccak-f[1600], `h40`
  collisions) the same (argued, not in the Lean: the sumcheck π2 has no Lean of its own).
- **Gas** (`tests/pi2z_one_setup.rs`, at 8 signatures): S32 4,298 B frame (transcript 4,192 B: `F`'s data 272 B and the
  line's 23 coefficients 552 B more than p4), PIOP 54,428, standard 130,652, **paid 280,072** (floor), code 24,420 B
  (EIP-170: 156 B to spare); D8t 4,226 B, 275,464, code 15,772 B.
- **Prover** (the EPYC, cores 8–15, 8 threads, 3 interleaved runs of 5 warm passes, 2026-12-27, a busier session than
  §2's): the proofs from the trace 0.357 s (π2's proof 0.162 with the line 0.009, its openings `G`, `W`, `H` 0.062;
  π1's openings 0.032, two), the aggregation of the five openings 0.327 s: **0.68 s**, against p4's 0.417 + 0.453 and
  2.b's 0.701 + 0.458 in the same session (1.16 s). Peak RSS 1.46 GB.
