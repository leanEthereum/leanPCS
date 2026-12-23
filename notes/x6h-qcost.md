<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# x6h-qcost: π2's prover after the circuit (the quotient and the commitments)

Branch `x6h-qcost`, 2026-12-23. An option, `PI2_QTOP=k` (`pi2::verifier::Top::K`), for both variants of π2: `Q` in
eight slots instead of sixteen, one variable less. The deployed proofs (2.a, 2.b) are unchanged and their pins pass.
Status and figures: §4, §5.

## 1. Where the time goes (8 signatures, 8 threads of an Intel Core Ultra 7 265, low memory, warm)

`PI2_PROFILE=1` on `tests/pipeline.rs` now prints π2's steps; `PIPELINE_TRACING=1` gives leanPCS's spans.

| step | 2.a (D8t, `N = 2^24`) | 2.b (S32, `N = 2^23`) |
|---|---:|---:|
| π1-rec4 (proof and openings) | 0.21 s | 0.21 s |
| `W`: transform, commit (`N` words) | 0.094 | 0.040 |
| `h` on `V_m`, its coefficients | 0.117 | 0.061 |
| `q` on the extension coset: `σ`'s coefficients / `w, h` on `D` / numerators / `q`'s coefficients | 0.49: 0.033 / 0.212 / 0.121 / 0.098 | 0.31: 0.011 / 0.103 / 0.135 / 0.048 |
| `Q`: commit (`9 N` words in `16 N`) | 0.60 | 0.30 |
| openings: `W` / the setup / `Q` | 0.040 / 0.036 / 0.339 | 0.048 (two) / 0.029 / 0.185 |
| total | 1.94 | 1.19 |

`Q` is half of π2 (2.a: 0.94 s of 1.73). What its cost depends on, from the spans and three measured layouts:

- **Its commitment is not linear in its words.** A fit of the three layouts measured (`9 N` and `7 N` words at 28
  variables: 595 and 538 ms; `7 N` at 27: 0.39 s): about 28 ms a slot of `N` words (the encode) plus a part that
  follows the variables, about 0.34 s at 28 and 0.19 s at 27 (the tree: `2^(n − 5)` leaves of 64 lanes). By leanPCS's
  layout (not measured apart), a commitment's absent trailing lanes are at the front of every leaf, where whole
  SHAKE256 blocks of them (17 lanes) are one shared state: 20 absent lanes of 64 save one block of four, 34 save two
  (at most 30 leading lanes, seven and a half slots of sixteen).
- **Its opening follows its variables, not its words**: after the first fold everything is a table of `2^(n − 6)`
  elements of `E` whatever the zero lanes. `W`'s opening at 24 variables is 0.04 s, `Q`'s at 28 is 0.34 s, at 27
  0.21 s.

So the lever is `Q`'s number of variables, not its count of words.

## 2. The bound on what may change: the frame

The floor binds: 64 gas a byte. "+5% of paid gas" is **32 bytes in 2.a** (41,480 → at most 43,554) and 49 in 2.b
(62,984 → 66,133). A commitment is 64 bytes (a root and its answer), an element 24. So at similar gas: no new
commitment, at most one element (2.a) or two (2.b) more in the stream. That rules out, without building them:

- a committed push or product polynomial (which would bring `q` below `N`): its eight values at `t` are 192 bytes;
- a sumcheck or zerocheck for the copy identity: three or four elements a round, 24 rounds;
- batching the copy argument's fractions by pairs of positions: a second setup value at `t`, the pushes at two
  positions in the contract, for about one slot in seven by my count (not pursued).

What is free: what `Q` holds and how it is laid out, the claims (execution has room under the floor: 5.9K gas in 2.a,
1.5K in 2.b; but each claim is an opening more to aggregate).

## 3. The design: the top digit is one polynomial over `K`

`Z_V q = h D + w (α + σ) + (P_v + κ)(α + x)`, `q = q_0 + Z_V q_1`. Every term but the pushes of the `K` groups has
degree below `2N` (`h D ≤ 2N − 1`; a port's fingerprint is linear in the cells), so `q_1` is the `Z_V²` digit of
`(α + x) P`, `P` the `K` groups' pushes, **a polynomial over `K` that does not depend on `α`**:
`P = p_0 + Z_V p_1 + Z_V² p_2`, and since `x p_i = c_i Z_V + (x p_i mod Z_V)` with `c_i` the leading coefficient,

`q_1 = (α + x) A + c_1`, `A = p_2` over `K` (degree below `N − 1`), `c_1` in `K`.

Today `q_1` is committed as three limbs (`3 N` words), which are `α_1 A`, `α_2 A` and `α_0 A + x A + c_1`.

**First attempt (commit `7ac534f3`)**: `A` alone in the slot `(0, 1)` of the sixteen, `c_1` in the stream (8 bytes),
the slot weighed by `a w_m (α + t)`. `Q` holds `7 N` words; 578 B, 41,992 gas. Measured: **−2%** only (2.a 1.942 →
1.905 s, 2.b 1.200 → 1.169 s), because the tree and the opening are those of 28 variables (§1).

**Eight slots.** `Q`'s cube is (super-slot) × (limb code): four limb codes of weights `scale (1, Y, Y², Y³)`, three
used. With `H`, `q_0` and `A` there are three super-slots, so four, so sixteen slots. `A` cannot take a spare limb
code in the identity's claim: its weight there is `Y³` (or `a Y³`), and it needs `a w_m (α + t)`, whose ratio to both
depends on `t`, while the prover fills the slots before `t`. Mixing the slots over `K` does not help: the limb
coordinates' four weights `(1, ρ_0, ρ_1, ρ_0 ρ_1)` would have to span `E` and one function of `t` more, and then
`ρ_0 ρ_1` leaves that span unless a `ρ` is in `K`; the other arrangements of a cube of three variables I tried fail
the same way (argued by cases, not proved in general). But a second claim reads a slot alone:

- `Q` is eight slots, slot `d + 2 · limb`: `H`'s limbs at 0, 2, 4, `q_0`'s at 1, 3, 5, **`A` at 6** (`H`'s limb code
  3), slot 7 zero. `7 N` words, the leading 28 lanes of 64: `m + 3` variables (and, by §1's count, two SHAKE256
  blocks a leaf).
- The stream: `c_1` (8 bytes) after `Q`'s commitment, before `t`; `A(t)` (24 bytes) after `t`.
- `Q`'s claims: the identity's at `(u, z_d, y_0, y_1)`, `z_d / (1 + z_d) = a = t w_m / c_h`, whose value is
  `scale (t / (w_m Y_1)) (t R + t w_m² (c_1 + (α + t) A(t)) + c_h Y³ A(t))` (the slot of `A` counted with its limb
  code's weight); and `A(t)`'s at `(u, 0, 1, 1)`, value `(t / w_m) A(t)`.
- The prover makes `q` as today, takes `A = q_1`'s limb 1 over `α_1` in place and `c_1 = q_1`'s limb 0's constant
  `+ α_0 A_0`, and writes `H` and `q_0` into the eight slots (two copies of `N` words). No file-mapped tables yet.

**Soundness** (`params/leanvm_rec_params.py`, the lines `PI2_QTOP=k`). `Q`'s root and its out-of-domain answer fix one
table before `t`; its two claims are on that table (`C(L_Q, 2) (m + 3) / |E|`, 170.9 bits, as `W`'s two in 2.b). Let
`s_6, s_7` be the polynomials of slots 6 and 7, whatever they are. The second claim says `s_6(t)` is the stream's
`A(t)`; substituted in the first, times `c_h²`: `I(t) = 0` for
`I = D² H + x Z_V D (q_0 + Y³ s_7) + x Z_V² D (α + x) s_6 + x D (R + Z_V² c_1)`, fixed before `t`, degree `≤ 4N + 1`
as today's. At `x = 0` every term but `D² H` vanishes, so `H(0) = 0`; on `V`, `D h' = R`: the layout lemma and the
copy argument are unchanged, and no zero slot `G` is needed (a cheating `s_7` only moves `q_0`). `c_1` and `A` need
not be the honest ones: any polynomial quotient proves the identity. **2.a: 147.62 bits** (`Q` at 27 variables has
the list 414, not 277; 148.20 today); **2.b: 148.62**, unchanged. The recursion stays π1-rec4's 137.63 at 8
signatures. No new assumption.

## 4. Figures (measured, 8 signatures)

The frame and the gas, on the committed proof `keccak8_rec4.txt` (`PI2_QTOP=k PI2_VECTOR=keccak8_rec4 … pi2_real
real_end_to_end`: the openings verified, the contract's statement that of the claims they prove, every calldata byte
flipped rejected, the frame's attacks rejected):

| | 2.a | 2.a, `PI2_QTOP=k` | 2.b | 2.b, `PI2_QTOP=k` |
|---|---:|---:|---:|---:|
| proof frame | 570 B | 602 B | 906 B | 938 B |
| PIOP execution | 19,206 | 20,132 | 39,777 | 40,678 |
| gas, standard / **paid** | 35,554 / **41,480** | 36,992 / **43,528** (+4.9%) | 61,501 / **62,984** | 62,914 / **65,032** (+3.3%) |
| PCS claims | 6 | 7 | 7 | 8 |
| contract code | 8,584 B | 8,953 B | 18,586 B | 18,947 B |
| `Q`: variables, words, openings | 28, `9 N`, 544 KB | 27, `7 N`, 522 + 520 KB | 27, `9 N` | 26, `7 N` |
| π2's soundness | 148.20 bits | 147.62 | 148.62 | 148.62 |

At 128 and 400 signatures 2.a with the option is 602 B and 43,528 gas too (code 10,156 and 10,471 B, `real_gas`).

The prover (`tests/pipeline.rs`, low memory, 8 threads, medians of warm passes, runs interleaved with the baseline;
the Core Ultra was shared with other jobs, so its figures are the undisturbed runs') and leanVM's aggregation of the
frame's openings (`mobile/aggregate`, default mode, median of 3 warm proofs, 3 runs):

| | 2.a | 2.a, `k` | 2.b | 2.b, `k` |
|---|---:|---:|---:|---:|
| prover, Core Ultra 7 265 | 1.95 s | 1.83 s (−6%) | 1.19 s | 1.12 s (−6%) |
| prover, Ryzen 7 PRO 8700GE | 2.57 s | 2.41 s (−6.3%) | 1.51 s | 1.45 s (−4.2%) |
| peak RSS | 3.59 GB | 3.25 GB | 1.87 GB | 1.78 GB |
| aggregation, Core Ultra | 0.84 s | 0.87 s | 0.85 s | 0.90 s |
| aggregation, Ryzen | 0.89 s | 0.96 s | 0.94 s | 0.99 s |
| **end to end, Ryzen** | 3.46 s | 3.37 s (**−2.8%**) | 2.45 s | 2.43 s (**−0.7%**) |

By step (2.a, Core Ultra): `Q`'s commitment 0.60 → 0.39 s; `Q`'s openings 0.34 → 0.21 + 0.21 s; the rest unchanged.
Phones, from the same ratios: about −3% (2.a) and −1% (2.b). The low-memory aggregation was measured once a
configuration on loaded hosts (2.b on the Core Ultra: 1.21 → 1.25 s) and is not a figure.

## 5. Status and what it shows

- **Status**: a measured prototype, behind `PI2_QTOP=k`, both folds. Tests (`tests/pi2.rs`, `ktop_*`): honest and
  mutated witnesses, a public element or the public input changed, another `c_1`, another `A(t)`, a filled eighth
  slot, flipped bytes of `c_1` and `A(t)`, low memory = fast, the contract = the Rust verifier word for word; the
  extraction of `A` and `c_1` (`prover::tests`); `pi2_real` end to end on the real proof. Not done: file-mapped
  tables (4 GB phones), an `α` in `K` (probability `2^-128`: the prover stops), the docs, a review.
- **It is not a Pareto point.** −6% of the prover is −3% end to end in 2.a and −1% in 2.b, for +4.9% and +3.3% of
  gas and one opening more to aggregate. The second claim on `Q` gives back in openings (+0.08 s in 2.a) over a third
  of what the smaller commitment saves (0.21 s), and the aggregation takes 0.04 to 0.06 s more.
- **What is left in this direction.** At similar gas the frame allows nothing that lowers `q`'s degree (§2), so `Q`
  keeps `H` and `q_0` (`6 N` words, three limbs each: `h` is over `E`) and the question is only where `A` lives and
  what its value at `t` costs. One claim cannot read it from `Q`'s eight slots (§3) nor, in 2.a, from `W` (its claim's
  low coordinates are `ρ`'s, drawn after the fold values). **`A` in `W`'s stack** is the better layout, not built:
  `A` and `c_1` depend on `w` alone, so they can be committed with it, before `α` (`W`: `2 N` words, one variable
  more), and `Q` is `H` and `q_0` alone, six slots of eight, one claim.
  - **2.b**: `A`'s value is read by the sumcheck fold: one linear term `ω_A Σ_k eq(k, t's low digits) Â(k, w_5, …)`
    in the sumcheck's function, `Â(r_1, …)` sent with `ĝ(r_1)` and bound by `W`'s first claim at one more coordinate
    `ζ`. **No claim more**, +32 B (65,032 gas, +3.3%).
  - **2.a**: a second claim on `W` (`A(t)` at `t`'s digits), 25 variables: 7 claims, +32 B, as here.
  - leanPCS's part of it, **measured** on random stacks of these shapes (`tests/qcost_shapes.rs`, Core Ultra, the
    commitments and openings of `W` and `Q`):

    | | today | `PI2_QTOP=k` | `A` in `W` |
    |---|---:|---:|---:|
    | 2.a | 1.10 s | 0.94 s (−0.16; the pipeline: −0.13) | **0.82 s (−0.28)** |
    | 2.b | 0.59 s | 0.50 s (−0.09; the pipeline: −0.07) | **0.42 s (−0.17)** |

  - The rest is **modelled**: it needs the pushes' top digit before `α`, that is the `K` groups' pushes on `V` and on
    the extension coset in a pass of their own, kept (`3 N` words) for `h` and for the quotient's pass, which then
    make them no more; what it adds is two transforms of `p` (about 0.05 s in 2.a, 0.025 in 2.b). So about
    **2.a 1.95 → 1.72 s (−12%)** with one opening more (about −7% end to end), and **2.b 1.19 → 1.05 s (−12%) with
    as many openings** (about −7% end to end), each for +32 B. To build: that pass, `W`'s stack and claims, and for
    2.b the sumcheck fold's prover and verifier.
- The first attempt (§3, `7ac534f3`) is the only variant measured with no claim more: +8 B (+1.2% gas), −2% of the
  prover.

So, for the quotient and the commitments, at similar gas: 6% of the prover measured (3% and 1% end to end), about 12%
within reach (7% end to end) by the layout above, for +3 to 5% of gas. The larger costs are fixed by leanPCS (a leaf
every 64 words of a rate-1/2 codeword, an opening by its variables) and by `h` and `q_0` being over `E`.

## 6. Reproduce

```sh
cargo test --release -p leanvm_rec --test pi2 ktop
PI2_QTOP=k PI2_VECTOR=keccak8_rec4 cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_end_to_end
PI2_QTOP=k PI2_PROFILE=1 LEANVM_TRACE=<trace> cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture
PI2_QTOP=k LEANVM_TRACE=<trace> cargo run --release -p leanvm_rec --example recursion_statement -- a.pcs   # then mobile/aggregate
LEANVM_NUM_THREADS=8 cargo test --release -p leanvm_rec --test qcost_shapes -- --ignored --nocapture   # §5's table
python3 -I params/leanvm_rec_params.py
```
(`PI2_ROWS=32` for 2.b.)
