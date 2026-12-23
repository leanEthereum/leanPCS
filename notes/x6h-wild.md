<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `x6h-wild`: designs for the recursion as a whole, and the one-round block fold

Base: `zk-with-basic-WHIR` `7e391f8e`, benchmark 2 at 8 leanXMSS signatures. Question: is there a design of the whole
recursion (π1, π2, the aggregation of the frame's openings) that is faster end to end at a paid gas near 2.a's
(41,480) or 2.b's (62,984)?

**Answer.** No new architecture beats the two-layer one: every chain with a third proof, every sumcheck or lookup
replacement of π2 and every way to merge claims loses, with the bounds of §4. What the search did find is a better
fold for rows of 32, **built and measured here as an option** (`PI2_FOLD=block`, §2): 2.b's seven claims and 23
values become **six claims and 20 values, 834 B and 58,376 gas (−7.3%)**, the prover 4% faster, one opening fewer to
aggregate (end to end −4% at full memory, −10% in low memory). It is also the fold that makes a packed S32 at `2^22` affordable (§3, a model: the packing is the branch
`x6h-arith`'s). 2.a and 2.b are unchanged (their pins pass).

## 0. Figures

8 signatures (`keccak8_rec4`), the Intel Core Ultra 7 265, 8 threads. Measured unless marked.

| | 2.a (D8t) | 2.b (S32, sumcheck fold) | **S32, block fold (this branch)** | packed S32 + block fold (model, §3) |
|---|---:|---:|---:|---:|
| `N` (positions used) | `2^24` (14,771,440) | `2^23` (6,359,168) | `2^23` (6,381,600) | `2^22` (about 3.9M) |
| values after `t` | 9 | 23 | **20** | 21 |
| proof frame | 570 B | 906 B | **834 B** | 858 B |
| PIOP execution | 19,206 | 39,777 | **36,988** | about 40K |
| standard / floor | 35,554 / 41,480 | 61,501 / 62,984 | 57,560 / **58,376** | about 61K / 59,912 |
| **paid gas** | 41,480 | 62,984 | **58,376** | about 60–62K |
| claims (openings to aggregate) | 6 | 7 | **6** | 6 |
| contract code | 8,584 B | 18,586 B | 17,240 B | — |
| π2's soundness (`Q/ε`) | 148.20 | 148.62 | 148.62 | about 149 |
| pipeline (π1 + π2), interleaved | 1.97 s | 1.195 s | **1.146 s** | about 0.75 s |
| aggregation, full / low memory | (6 openings) | 0.866 / 1.376 s | **0.829 / 1.156 s** | as the block fold's |
| **end to end**, full / low memory | | 2.06 / 2.57 s | **1.98 / 2.30 s** | about 1.6 / 1.9 s |

At 128 and 400 signatures the block fold's frame and paid gas are the same (834 B, 58,376; execution 37,213 and
36,988, code 17,345 and 17,240 B). **The pipeline**: six rounds of 2.b then the block fold, 5 warm passes each
(`tests/pipeline.rs`, low memory, `taskset -c 0-7`). The host was shared, so a pass counts only if π1's proof, the
same code in both, took at most 0.145 s (0.138–0.143 s when alone): 23 passes of 2.b, 1.171–1.204 s, median 1.195 s;
13 of the block fold, 1.134–1.169 s, median **1.146 s** (−4%: π2's proof 0.71 s in both, its openings 0.26 → 0.23 s,
three instead of four). Peak RSS 1.87 GB in both.

**The aggregation** (`mobile/aggregate` on the two statement files `recursion_statement` writes, 8 threads, three
interleaved rounds of 5 warm proofs, the medians' median; leanVM's verifier accepts every opening and its statement
is the contract's): seven openings 0.866 s (4.84 GB) and 1.376 s in low memory (1.63 GB); the block fold's six
0.829 s (4.47 GB) and 1.156 s (1.53 GB): −4% and −16%. **End to end** on the Core Ultra: 2.06 → 1.98 s at full
memory, 2.57 → 2.30 s in low memory (−10%).

On the AMD Ryzen 7 PRO 8700GE (shared too; the one round whose passes agree): the pipeline 1.508 → 1.457 s (−3%);
the aggregation in low memory 1.63 → 1.40 s (two rounds, −14%), at full memory too disturbed to compare.

Estimates beyond that. With the guest of `x5h-guest` (−12% `MUL` rows an opening), six openings fall under the
aggregation's `2^19` step and seven do not (`7 · 82K > 2^19`): if six then aggregate as five do today (`x5h-e2e`
§2.1: −31%), the block fold's end to end is about 1.7 / 1.95 s. Phones aggregate in the low or medium memory mode
and spend about half of 2.b there: about −9% (an A56 about 13.3 s for 14.6 s, an S25 about 4.5 s for 4.8 s). Not run
on a phone.

## 1. What shapes every design

1. **Bytes are gas.** Every frame is floor-bound: an element of `E` in the transcript is 1,536 gas, a commitment
   4,096, a claim hash carried for the statement 2,560. The frame's fixed part (claim, statement, π1's three claim
   hashes, two commitments) is 354 B, 27,656 gas.
2. **A challenge is a Keccak-f in the next layer.** Whatever verifies a proof replays its Keccak-256 chain: one
   permutation a challenge and one per 136 bytes. A sumcheck over `n` variables costs at least `n` permutations.
3. **The outer layer is one `K` word a bit.** A quotient PIOP sees a word only through polynomials of low degree, so
   a bit costs a position, and a position costs `W`'s word and about ten of `Q`'s. A Keccak-f is at least 38,400
   positions (`x5h-s64`), 49,152 in S32, 122,880 in D8t.
4. **A claim is an opening to aggregate.** The aggregation's time is a step function of the openings (`x5h-e2e`:
   5 openings 31% faster than 6), and each claim of an inner proof is also 6 or 7 Keccak-f in the layer that hashes
   it and 40 B on chain.
5. **π1's Fiat–Shamir is at least 75 Keccak-f** (`x5h-pi1piop`), 99 today, and its three claim hashes 18.

So `N ≥ 2^23` for the layer that verifies π1 (117 · 38,400 > `2^22`), and the frontier question is the gas at
`2^23`, then what can halve the positions (packing, §3).

## 2. The one-round block fold (built)

**The idea.** A row of `2^r` cells is the coset `t + V_r`; its halves are `t + V_{r−1}` and `t + β_{r−1} +
V_{r−1}`. The cells of the half `s ∈ {0, 1}` are linear functions of the `2^{r−1}` values
`b(w_{r−1} + s)`, where `b(X)_κ = ĝ(κ, X) = a_κ + X (a_κ + a_{κ + 2^{r−1}})` (`a` the fold values, `ĝ` the
multilinear `W`'s claims read at `(·, w_r, …)`; this is the first split of `reduce`'s fold tree). If **every product
a formula reads is of two cells of one half**, then `Θ = Θ^(0)(b(w_{r−1})) + Θ^(1)(b(w_{r−1} + 1)) + Θ^c`: a sum
over the two points of a line, which one sumcheck round reduces to the 16 values of `b` at one random point.

**The protocol** (`verifier::reduce_block`, `prover::block_fold`; transcript `leanvm-rec-pi2v10-block`). With `u(μ)`
the row's 32 virtual cells made of `b(w_{r−1} + μ)` (both halves from the same 16 values, each by its own subtree:
`verifier::block_cells`), `p = (1 + μ) u` on the first half and `μ u` on the second, `q = u`, and the formulas'
constants weighed `1 + μ` (`verifier::pushes_weighted`):

`P(μ) = X p_0 + Y A(p, q)`, a cubic, with `P(0) + P(1) = Θ`

(at `μ = 0` the first half's cells are the true ones and the second half's terms vanish; at `μ = 1` the reverse, and
the constants vanish). After `Q`'s commitment and `t`, the stream is

- `P`'s four coefficients (`Θ = c_1 + c_2 + c_3`), then a challenge `x`;
- the 16 values `b(w_{r−1} + x)`, then a challenge `ρ`.

The verifier evaluates `P(x)`'s right side from the 16 values, **solves the check for `σ(t)`** (it is affine in it,
as 2.b's last round; `σ(t)` is not sent), and leaves **one claim on `W`** at `(ρ, ρ², ρ⁴, ρ⁸, w_4 + x, w_5, …)`,
value the 16 values' fold, the setup's claim and `Q`'s. 20 values, against 23 and two claims on `W`.

**The layout it needs** (`compile::block_fold_from_env`; `Spec::block_diagonal` asserts it). S32's products are χ's,
inside a plane-row `(·, y, z)`, and the glue's `E` product units. Two changes of the circuit, none of the gadget:

- `keccak32.rs`: cells renumbered (`at`): plane-rows 0, 1, 2 at cells 0–14, ι at 15, plane-rows 3, 4 at 16–25, the
  five sums at 26–30 (the `chi` region likewise);
- `units.rs`: an `E` unit is an aligned block of 8 cells (four a row, not five of 6 cells: a unit at cells 12–17
  would straddle the halves): +22,432 positions (+0.35%).

The circuit differs from 2.b's (its digest, setup and IV), so it is another option, not a change of 2.b.

**Soundness.** Fix `W`'s and `Q`'s list elements (bound before `t`). `ρ` is drawn after the 16 values: the claim on
`W` is a polynomial identity of degree 15 in `ρ`, so the values are `b(w_{r−1} + x)` of the list element but with
probability `15/|E|`. Then the verifier's `σ(t)` is the one for which `P(x)` (sent) equals the true cubic's value at
`x`; the setup's claim holds only if it is the true `σ(t)` (the setup is a fixed table), so the sent `P` agrees with
the true cubic at `x`, drawn after it: `P` is the true cubic but with `3/|E|`, and `Θ = P(0) + P(1)` is the true
`Θ`. π2v10's steps 2–4 then apply unchanged. One claim on `W`: no term for two claims by one table.

| round | error | after the lists (824 · 414) |
|---|---|---:|
| copy argument, `t` | as 2.b | 158.3, **148.6** |
| the block fold's round, degree 3 | `3/|E|` | 172.0 |
| `ρ`: the half row's fold, degree 15 | `15/|E|` | 169.7 |

**148.62 bits** (`params/leanvm_rec_params.py`, "the block fold"); the recursion stays π1-rec4's 137.63 at 8
signatures. Completeness: 2.b's nonzero requirements with `p_0 = (1 + x) u_0` for `e_1 e_2 p̂_0`. Reviewed once by an
independent reader (2026-12-23: the identity re-derived and tested against the cube formula of the cells, the
Fiat–Shamir order, the claim's point, the unchanged path of 2.a and 2.b: no flaw found; its tests are in
`tests/pi2.rs`). Not in the Lean.

**Against `x6h-agg`'s route to one claim on `W`** (send `g_1` after the sumcheck's round 4, draw `λ`, fold
`λ (eq(r_1, ·) g − g_1)` into rounds 5–9):

| | 2.b | `x6h-agg`'s | block fold |
|---|---:|---:|---:|
| values after `t` | 23 | 23 | 20 |
| claims | 7 | 6 | 6 |
| frame, paid gas | 906 B, 62,984 | 906 B, 62,984 | 834 B, 58,376 |
| the circuit | 2.b's | 2.b's | renumbered cells, units of 8 (another setup and IV) |
| fold's soundness terms | 10 rounds of degree 2, two claims by one table | 10 rounds, one of them with `λ` | one round of degree 3, a fold of degree 15 |
| a gate of degree 3 (packing) | a third sumcheck and claim | the same | one more coefficient |

The two are independent: `x6h-agg`'s keeps 2.b's circuit and bytes; this one needs the products in halves and saves
three values. If only one is kept, this one dominates on gas at the same claims.

**Tests** (all pass): `tests/pi2.rs`: `small_d16v_block` (honest and mutated on `synth::small_block`),
`block_fold_rejects_a_false_theta` (a false `Θ`, a broken witness, every value after `t` changed: a false claim each),
`contract_d16v_block` (the contract = the Rust verifier word for word, every calldata byte flipped),
`block_identity_on_random_values` and `block_identity_on_formulas_with_constants` (`P(0) + P(1) = Θ` against the
cells' cube formula, `P` a cubic, with constants, several cells and `γ` in the products' factors; a product across
the halves breaks it), `block_fold_refuses_products_across_the_halves`;
`tests/pi2_real.rs` with `PI2_ROWS=32 PI2_FOLD=block`: `real_gas` at 8, 128 and 400 signatures and `real_end_to_end`
at 8 and 128 (the openings verified by `lean_pcs_verifier`, the statement the six claims', the frame's attacks and
every calldata byte flipped rejected; the proofs, bytecode and gas pinned as `S32-block`); `tests/pipeline.rs` with the same variables. 2.a's and 2.b's pins at 8 and 128
signatures pass with the variable unset.

`tests/circuit_audit.rs`'s `audit_s32_8` passes in both layouts (with `PI2_FOLD=block` its transcription places the
tables' cells by its own copy of the map, `s32_at`): the witness from the description alone, every role's formula,
the sums' cycles, ρπ, ι, 179 wrong pushes and 6 wire swaps rejected, the claim hashes.

**Status: a measured prototype, reviewed once.** Left: the option is an environment variable read once a process
(to become an argument of the compiler, as the width is); a false-`Θ` cheat on the real circuit (the synthetic one
has it); the phones; the Lean.

## 3. Packed S32 with the block fold (a model)

`x6h-arith` packs two Keccak-f in one cell (a word of `GF(4) ⊂ K`, χ of degree 3 because the conjugate of the
bitwise product is `v_1 v_2 + v_1 v_2² + v_1² v_2`). In rows of 32 the row's form `Θ` is then cubic, which a sumcheck
over the fold values' cube would pay with a third index (15 rounds, three claims on `W`). The block fold pays **one
coefficient**: `P` has degree 4, five coefficients and 16 values, 21 in all, one claim.

| | count | |
|---|---:|---|
| Keccak-f | 117 → 59 pairs · 49,152 = 2,899,968 positions | (2.b: 5,750,784) |
| glue, block layout | about 0.63M | 6,381,600 − 117 · 49,152 |
| pack and unpack at the sponges' ends | about 0.4M (estimate: 3–4 positions a bit, 1,344 in and 256–1,088 out a permutation) | |
| **total** | **about 3.9M of `2^22` = 4,194,304 (93%)** | 128 signatures: about 4.2M, **does not fit without π1-rec5's 14 fewer Keccak-f** |
| `Q` | `H` and three digits: `12 N` = 50.3M words in a `2^26` stack | 2.b: `11 N` = 92.3M in `2^27` |
| frame | 106 + 120 + 128 + 21 · 24 = **858 B**, floor 59,912 | the standard side may bind by 1–2K |
| π2's prover | about 0.55 of 2.b's (0.5 s); pipeline about 0.75 s | estimate |

Open points for whoever builds it: the fit at 128 signatures; `Q`'s zero slot `G` is taken by the third digit, so
the layout lemma (`docs/recursion.md` §7.3) needs its argument redone; the contract's size with cubic formulas.

## 4. The ranked list

Paid gas, the pipeline on the Core Ultra, claims. "Model" rows are estimates from the measured rows.

| # | design | gas | pipeline | claims | verdict |
|---|---|---:|---:|---:|---|
| 1 | **S32 + block fold** (§2, built) | 58,376 | 1.146 s | 6 | dominates 2.b |
| 2 | packed S32 + block fold (§3, model) | about 60–62K | about 0.75 s | 6 | the best point seen, if it fits |
| 3 | 2.b with `x6h-agg`'s single claim (model) | 62,984 | about 1.15 s | 6 | dominated by 1 |
| 4 | three layers: π1 → S32 π2 (off chain) → D8t π3 at `2^22` | 49,160 | about 1.6 s | 9 | on the line between 2.a and 2.b before the aggregation, behind it after |
| 5 | three layers, both outer layers packed | 49,160 | about 1.0 s | 9 | between the packed two-layer variants, three more openings |
| 6 | Keccak-f by limb lookups in π2 | — | no gain | 6 | under twice fewer cells, a quotient of degree `4N` |
| 7 | a domain of `3 · 2^21` positions | 2.b's | −8% of π2 at most | 7 | `q`'s degree does not shrink |
| 8 | a sumcheck or GKR middle layer | ≥ 70K | — | ≥ 9 | its transcript costs the outer layer 40–85 Keccak-f |
| 9 | five claims (merged setups, `F` in `C1`, one π1 commitment) | +68K or unsound | — | 5 | none (`x5h-e2e` §2.3, confirmed) |

**4, the three-layer chain.** π3 (on chain, D8t) proves π2's verifier; π2 is never on chain and may be S32 with all
32 values. π3's circuit, estimated from the contract's own counts: π2's chain is 6 hashes over about 1.0–1.3 KB,
11–13 Keccak-f; π2's three claims' hashes 6 + 6 + 7 (23, 23 and 27 variables); 950–1,300 `FIELD_MUL` of glue: about
30–32 Keccak-f and 0.15M positions, **about 3.9M of `2^22`** (not compiled). π1's claim hashes pass through as π2's public data. The frame is
2.a's plus π2's three claim hashes (the statement hashes the nine): 690 B, **49,160 gas**. Prover: π1 0.21 s, π2
0.95 s, π3 a quarter of 2.a's π2, 0.44 s: **1.60 s**. The line from 2.a (41,480; 1.97 s) to 2.b (62,984; 1.17 s)
gives 1.68 s at 49,160: a gain of 5% before the aggregation, which then proves nine openings instead of six or
seven (the guest's tables step up: about +0.2–0.3 s on x86, more than the gain). A sumcheck middle layer does not
shrink π3 (40–85 Keccak-f: `2^23` in D8t). **It loses**, and with packing it still sits between the two packed
two-layer designs (row 5). The Keccak state after the statement's first two blocks (`tag ‖ H_1 … H_6`, exactly 272
B) cannot be handed to the contract (the EVM has no sponge continuation), so the carried hashes cannot be saved.

**6, lookups.** In characteristic 2 a logarithmic-derivative lookup sees multiplicities mod 2. It can be repaired:
weigh the lookup at position `i` by `ρ(ω_i)`, a polynomial whose basis-`B` coefficients are a tensor of a challenge
drawn after `W` (`ρ(t)` costs `m` products), so that no nonempty set of lookups cancels, and let the table side
commit `M_e = Σ ρ(ω_i)` with `Q`. But Keccak's ρ offsets are generic modulo any limb size, so limbs of `k` bits
split into about 1.7 pieces: under twice fewer cells than bits at `k = 3`, and the lookup's witness-dependent
denominator takes the quotient from `2N` to `4N`. No gain. (The same weights give a logUp memory argument in
characteristic 2 if each tuple carries its own position and its partner's; π1's bus is 4% of the pipeline, not
pursued.)

**Packing in a quotient PIOP, in general.** A word of a subfield holds `d` bits only up to conjugates, and each
conjugate is a degree-2 cell or a claim at a conjugate point. What works is what `x6h-arith` found: **raise the
gate's degree instead of adding cells** (`d = 2`: degree 3, `N` halves, `Q` 12 slots of `N/2`). `d = 4` would need
degree about 7 and `Q` of `7N/4`: no further gain.

**7.** With a quarter of the positions dead, `w` and `h` are multiples of the dead coset's vanishing polynomial and
commit 0.75 `N` words, but `q`'s degree is the push formulas' (`3N`), so `Q` loses 0.75 of its 11 slots' words and
none of its hashing.

**9.** Six claims are the minimum of two layers (two commitment rounds and a setup each). `F`'s claim can be made a
direct claim at π1's `t` (one tensor point reads the bytecode's fingerprint and the addresses with a challenge
after their values), but it then needs π2's `t` to share a claim with `σ`'s, which is drawn later.

## 5. What would change the answer

- **The aggregation's guest** (`x5h-guest`): with it six openings aggregate about 31% faster and seven do not, so
  the block fold's sixth claim is worth about 0.3 s on x86 and 1–2.5 s on a phone, not 0.05 s.
- A leanPCS opening of two points of one commitment (2.b's seventh claim free), a sponge continuation in the EVM
  (three-layer statements), or a weighted-sum claim: all outside the fixed EIP.

## 6. Reproduce

```sh
cargo test --release -p leanvm_rec --test pi2 -- block
PI2_ROWS=32 PI2_FOLD=block cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_gas
PI2_ROWS=32 PI2_FOLD=block PI2_VECTOR=keccak8_rec4 cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_end_to_end
LEANVM_TRACE=<trace> PI2_ROWS=32 PI2_FOLD=block cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture
python3 -I params/leanvm_rec_params.py
```
