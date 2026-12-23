<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `x6h-agg`: the aggregation of the openings, and their number

Base: `zk-with-basic-WHIR` `7e391f8e`. Benchmark 2 at 8 leanXMSS signatures: the pipeline (π1-rec4, π2, their
openings) and then the aggregation of the frame's leanPCS openings into one leanVM proof (`mobile/aggregate`). The
aggregation is 40–50% of the end-to-end time on x86 and about half on the phones. Three things here, each an option
that leaves 2.a's and 2.b's proofs and the default aggregate proofs unchanged:

1. **The sumcheck fold with one claim on `W`** (`PI2_FOLD=one`, §2): 2.b's protocol with the same 906 B and
   **62,984 gas**, and **six claims instead of seven**. New here.
2. **The aggregation's prover speedups** of `x5h-e2e` (the same proofs, §1.1) on today's tree, with a medium memory mode.
3. **leanVM's candidate guest** of `x5h-guest` behind the feature `guest-v15` (other aggregate proofs, §1.2).

## 0. Result

8 threads (`taskset -c 0-7`), medians of 3 to 6 interleaved rounds (each the median of 3 warm proofs for the
aggregation, its setup apart, and of 5 warm passes for the pipeline), every run under the hosts' benchmark lock. The
hosts were shared (other builds ran beside the lock): the Ryzen's rounds agree within 1%; on the Core Ultra a few
rounds were 15–100% off and the median leaves them out. "base" is `7e391f8e`.

**An AMD Ryzen 7 PRO 8700GE** (AVX-512):

| 2.b at 62,984 gas | pipeline | aggregation full / medium / low | end to end full / low | peak, aggregation full / medium / low |
|---|---:|---|---|---|
| base (7 openings) | 1.498 s | 0.945 / – / 1.517 s | **2.44 / 3.02 s** | 4.44 / – / 1.63 GB |
| + the prover speedups (the same proofs) | 1.498 | 0.890 / 1.013 / 1.233 | 2.39 / 2.73 | 4.45 / 3.11 / 1.64 |
| + one claim on `W` (6 openings) | 1.477 | 0.841 / 0.959 / 1.148 | 2.32 / 2.63 | 4.15 / 2.80 / 1.55 |
| + the candidate guest, 7 openings | 1.498 | 0.853 / 0.973 / 1.158 | 2.35 / 2.66 | 4.15 / 2.81 / 1.48 |
| **+ one claim and the candidate guest** | 1.477 | **0.611 / 0.694 / 0.843** | **2.09 / 2.32 s** (−14% / −23%) | **3.05 / 2.12 / 1.15** |

**An Intel Core Ultra 7 265** (AVX2):

| 2.b at 62,984 gas | pipeline | aggregation full / medium / low | end to end full / low | peak, aggregation full / medium / low |
|---|---:|---|---|---|
| base (7 openings) | 1.193 s | 0.865 / – / 1.221 s | **2.06 / 2.41 s** | 4.84 / – / 1.63 GB |
| + the prover speedups (the same proofs) | 1.193 | 0.826 / 0.925 / 1.037 | 2.02 / 2.23 | 4.85 / 3.50 / 1.64 |
| + one claim on `W` (6 openings) | 1.167 | 0.794 / 0.875 / 0.974 | 1.96 / 2.14 | 4.49 / 3.15 / 1.55 |
| + the candidate guest, 7 openings | 1.193 | 0.805 / 0.893 / 0.996 | 2.00 / 2.19 | 4.51 / 3.16 / 1.48 |
| **+ one claim and the candidate guest** | 1.167 | **0.562 / 0.624 / 0.690** | **1.73 / 1.86 s** (−16% / −23%) | **3.36 / 2.43 / 1.15** |

**2.a (41,480 gas, 6 openings; its pipeline 1.969 s on the Core Ultra, 2.56 s on the Ryzen)**: aggregation on the Core
Ultra, base 0.821 / – / 1.138 s; with the speedups 0.795 / 0.884 / 0.972; with the candidate guest **0.560 / 0.624 /
0.690 s** (peaks 3.37 / 2.42 / 1.15 GB). End to end 2.79 → **2.53 s** full, 3.11 → **2.66 s** low. The Ryzen: 0.885 / – /
1.377 → 0.842 / 0.958 / 1.153 → **0.606 / 0.697 / 0.844 s**.

So the front (paid gas, end to end on the Core Ultra, full memory / low): 2.a 41,480 gas, 2.79 / 3.11 s → 2.53 / 2.66 s
with the candidate guest; 2.b 62,984 gas, 2.06 / 2.42 s → **1.73 / 1.86 s** with one claim on `W` and the candidate
guest (1.96 / 2.14 s on leanVM's guest as it is).

**Why the pair matters**: the aggregation's cost is a step function of the guest's rows (its tables are padded to
powers of two). Today's seven openings sit above `2^19` rows of `MUL` (649,215), `XOR` (571,694) and `DEREF`
(626,145); six on today's guest are still above it (`MUL` 558,060, `DEREF` 538,585) and seven on the candidate guest
too (`MUL` 572,024, `XOR` 570,132). Six on the candidate guest are under every threshold (`XOR` 490,074, `MUL`
491,898, `SET` 238,278 of `2^18`, `DEREF` 431,071): 53.1M committed words instead of 78.8M. After the prover
speedups each change alone is worth 2–7% of the aggregation; together 32–33% (0.826 → 0.562 s full, 1.037 → 0.690 s
low on the Core Ultra), and with the speedups 35% (full) and 43–44% (low) of the base's.

## 1. The two x5h branches on today's tree

### 1.1 `x5h-e2e`: safe, the same proofs

Commit `54ca9578` applies as it was (one conflict, in a README table): each opening's hints a task of the pool, the
low-memory leaf rebuild a chunk a task, folded GKR layers under 32 MiB stored without streaming stores, and the
memory modes `full | medium | low | auto`. Nothing leanVM proves changes: on both hosts the aggregate proof's
Keccak-256 is the base's in every mode (2.a `bff06a47…`, 2.b's seven openings `e50b14a8…`), `lean_vm_core`'s
`low_memory` test proves its fixture to the same bytes in the three modes, and `aggregation`'s pin
(`PROTOCOL_VERSION` 14, IV `3197ce60…`) passes. Worth, at 2.b's seven openings: full −4% (Core Ultra) to −6% (Ryzen),
low **−15% to −19%**; medium is 11–18% faster than low at 3.1–3.5 GB. **Safe to merge as it is.**

### 1.2 `x5h-guest`: behind `guest-v15`, another guest

The candidate guest is `crates/upstream/guests/lean_ethereum_v15.py`; `guests/lean_ethereum.py` is untouched and the
default. `cargo build -p aggregate --features guest-v15` selects it with `PROTOCOL_VERSION` 15 and its IV pin
(`90516b1b…`). The host code (the hints) is the same in both builds. It verifies the same openings
([`x5h-guest.md`](x5h-guest.md) §2: the checks reordered, equalities as write-once stores, a table for a merge's
part) with `MUL` −12%, `DEREF` −21%, `SET` −14% rows an opening. **Not safe to deploy by this repository alone**: it is
another bytecode, so other aggregate proofs than leanVM `6a633f64`'s, and leanVM's `formal/` transcribes the guest.
It is leanVM's to take; its tests pass here in both builds (`cargo test -p aggregation`, with and without the
feature).

At seven openings it buys little (`MUL` and `XOR` stay over `2^19`); at six, the step (§0).

## 2. The sumcheck fold with one claim on `W`

### 2.1 The protocol

2.b's sumcheck fold ([`docs/recursion.md`](../docs/recursion.md) §6) sums
`F(k_1, k_2) = M(k_1, k_2) a_{k_1} a_{k_2} + L(k_1) a_{k_1} [k_2 = 0] + Θ_0 [k_1 = k_2 = 0]` over `{0,1}^{10}`,
`a_k = ĝ(k)` the row's 32 fold values, and ends with two evaluations `ĝ(r_1)`, `ĝ(r_2)`: two claims on `W`.

The rounds bind `k_2` first. After round 4, `k_2 = r_2`, and what is left to sum over `k_1`,

`F(k_1, r_2) = [M̂(k_1, r_2) ĝ(r_2) + L(k_1) eq(r_2, 0)] a_{k_1} + Θ_0 [k_1 = 0] eq(r_2, 0)`,

is **linear in the `a_{k_1}`**, and `ĝ(r_2) = Σ_k eq(r_2, k) a_k` is linear in them too. So:

1. rounds 0–4 as in 2.b (11 values);
2. the prover sends `g_2 = ĝ(r_2) / eq(0, r_2)` (the value 2.b sends last), the verifier draws `λ` and adds
   `λ ĝ(r_2)` to the running sum;
3. rounds 5–9 on `F(k_1, r_2) + λ eq(r_2, k_1) a_{k_1}` (10 values): still of degree 2;
4. the prover sends `g_1 = ĝ(r_1) / eq(0, r_1)`; the last round's check is 2.b's plus `λ eq(r_1, r_2) ĝ(r_1)`, and is
   solved for `σ(t)` as in 2.b.

The same `4r + 3 = 23` values, in another order; one more challenge; **`W` is opened at `(r_1, w_5, …)` only**. Claims:
`W`, the setup, `Q`: three, as in D8t; six in the statement. Transcript name `leanvm-rec-pi2v10-sumcheck-one`
(`Fold::SumcheckOne`, `Spec::with_sumcheck_fold`; the tests, the example and the benchmarks take it by
`PI2_FOLD=one` with `PI2_ROWS=32`).

A line through `r_1` and `r_2` (the restriction of `ĝ`, degree 5: four more values) would have cost 96 B, 6,144 gas
(69,128 paid, +9.8%); a second sumcheck for the two evaluations 10 values. This costs none: the second half of the
sumcheck that is already there carries the first evaluation.

### 2.2 Soundness

Fix `W`'s list element `ĝ` (the one the claim at `(r_1, w_5, …)` is answered by; the union over `L_W L_Q` as for
2.b's rounds), `a` its fold values at `t` and `Θ*` their form. Suppose the `Θ` sent (round 0's `c_1 + c_2`) is not `Θ*`.

- Rounds 0–4: off `10/|E|`, the running sum `s` is not `Σ_{k_1} F(k_1, r_2)`.
- The verifier's last check evaluates, at `r_1`, the summand `G(k_1) = F_{g}(k_1, r_2) + λ eq(r_2, k_1) a_{k_1}`,
  where `F_g` is `F(·, r_2)` with the **sent** `ĝ₂ = g_2 eq(0, r_2)` in place of `ĝ(r_2)`; the sum it holds is
  `s + λ ĝ₂`, the true one `Σ F_g + λ ĝ(r_2)`. If `ĝ₂ = ĝ(r_2)`, `Σ F_g = Σ F(·, r_2) ≠ s` and the sum is false for
  every `λ`. If not, it is true for exactly one `λ`: `1/|E|`.
- Rounds 5–9 on a false sum: off `10/|E|`, the last check fails with `ĝ(r_1)` and the true `σ(t)`; solved for
  `σ(t)`, the setup's claim is false (2.b's argument, unchanged).

`21/|E|` over `L_W L_Q` (2.b: `20/|E|`): 169.2 bits. **`W` has one claim, so 2.b's term for two claims answered by one
table (`C(L_W, 2) n / |E|`, 169.1 bits, resting on leanPCS's out-of-domain binding) is gone.** π2 stays at
**148.62 bits** (the `t` round), the recursion at 137.63 (8 signatures) and 139.61 (128):
`params/leanvm_rec_params.py`, `pi2_sumcheck_one_rounds`. No new assumption.

### 2.3 Measured

`PI2_ROWS=32 PI2_FOLD=one`, the committed real proofs (`pi2_real`'s `real_end_to_end`: the contract's statement the
`pcs_statement` of exactly the claims the openings prove, `LEANPCS_VERIFIER` accepting with exactly its
`limits.execution`, every calldata byte flipped rejected, the frame's attacks rejected):

| | 2.b | one claim on `W` |
|---|---:|---:|
| frame | 906 B | 906 B |
| PIOP execution (8 / 128 signatures) | 39,777 / 40,003 | **39,243** / 39,469 |
| standard / **paid** | 61,501 / **62,984** | 60,967 / **62,984** |
| contract code (8 / 128) | 18,586 / 18,691 B | **18,392** / 18,497 B |
| claims in the statement | 7 | **6** |
| π2's openings (Core Ultra / Ryzen) | 0.264 / 0.288 s | **0.236 / 0.259 s** |
| pipeline (Core Ultra / Ryzen) | 1.193 / 1.498 s | **1.167 / 1.477 s** |
| the openings' bytes (the statement file) | 3.08 MB | 2.65 MB |

2.a's and 2.b's pins (stream, roots, openings, bytecode, gas, at 8 and 128 signatures) pass unchanged.

Tests (`crates/leanvm/rec/tests/pi2.rs`): `small_d16v_sumcheck_one` (honest claims hold, the openings verify,
mutations leave a false claim), `contract_d16v_sumcheck_one` (the contract = the Rust verifier word for word, every
claim byte and stream bytes flipped, `g_1 = 0` reverted), `sumcheck_one_rejects_a_false_folded_claim`:

- `Cheat::ShiftFolded`: a prover that sends a false `ĝ(r_2)` after round 4 and then does the best it can (the later
  rounds honest for the value sent, `g_1` solved so that the last round checks) is accepted by the verifier with
  **`W`'s claim false**;
- `Cheat::AbsorbTheta`, **the attack `λ` is there for**: `Θ` is sent off, and after round 4 the prover sends the
  `ĝ(r_2)` that absorbs the running sum's error (`ĝ(r_2) + ε / A`, `A` its coefficient in what is left to sum; the
  cheat asserts, in every build, that the sum is then true before `λ`). Without `λ` the later rounds and the last
  check would hold with the true `ĝ(r_1)`: a false `Θ` with `W`'s claim true. With `λ`, `W`'s claim is false;
- a false `Θ` alone leaves `W`'s and `Q`'s claims false; a value after `t` changed makes the `σ(t)` solved for differ
  from the setup's (a regression check: any changed byte moves the later challenges).

**Reviewed** by an independent agent from the code alone (read-only, no build): sound, the same `21/|E|`; it checked
the Fiat–Shamir order (`g_2` absorbed before `λ`), the bit order of `r_1`, `r_2` in the tables and in `eq(r_1, r_2)`,
the degenerate cases and that the last check reads `g_2` only affinely. Its points are applied: the `AbsorbTheta`
attack test above, and the option is an explicit parameter (`Spec::with_sumcheck_fold`, the pipeline's
`Options::sumcheck`), not an environment variable read by the library (`PI2_FOLD` is read by the tests, the example
and the benchmarks only, as `PI2_ROWS` is).

## 3. What does not help

- **Fewer than six claims**: `W`, `Q` and the setup are three commitments made at three different times (the setup
  fixed, `Q` after `α, γ`), π1's three likewise; `x5h-e2e`'s note §2.3 gives each merge's cost (the two setups in one
  commitment: +68,000 gas). Six is this architecture's floor, and five would be the next step of the aggregation only
  on today's guest (`MUL` 466,763).
- **Smaller opened tables**: the guest's rows an opening are nearly flat in the table's size (`MUL` 68.7k at `2^16`,
  91.0k at `2^23`, 102.1k at `2^27`: about 2k a variable; the 290 level-0 queries dominate), so six openings on
  today's guest (6.4% over `2^19` `MUL` rows) would need about 17 variables fewer in all. The opening's own prover
  time is linear in the table (`W` at `2^23`: 0.028 s of the Core Ultra's pipeline; `Q` at `2^27` most of the rest).
- **`--log-inv-rate`** above 1 (leanVM's aggregation at a lower rate, the same security): slower, a smaller proof. Only
  for a block builder that pays for the proof's bytes: §4.

## 4. The aggregation's parameters, for phones

- **Memory mode**: with one claim and the candidate guest the peaks are 3.05–3.36 GB full, 2.1–2.4 GB medium,
  **1.15 GB low**. An 8 GB phone (about 3.7 GB available) holds medium with a margin (full is at the limit); a 4 GB
  phone runs low at 1.15 GB, 0.5 GB under today's 1.63 GB, which is also what makes it swap less. On today's guest
  with seven openings the same phones need low (1.64 GB) and medium (3.1–3.5 GB, at the limit of 8 GB).
- **Threads** (the Ryzen, `taskset` to as many cores, the faster of two rounds; 8 threads from §0):

  | threads | 2 | 4 | 6 | 8 |
  |---|---:|---:|---:|---:|
  | 7 openings, today's guest (with the speedups), full / low | 2.19 / 3.17 s | 1.29 / 1.83 | 1.02 / 1.44 | 0.89 / 1.23 |
  | one claim and the candidate guest, full / low | 1.49 / 2.06 s | 0.90 / 1.23 | 0.74 / 0.96 | 0.61 / 0.84 |

  The gain is the same at every count (−30% to −35%): it is work removed, not parallelism, so it carries to a
  phone's two to four fast cores. From 4 to 8 threads the aggregation gains ×1.45, as before.
- **The rate** (`--log-inv-rate 2`, the same security): 0.80 s against 0.60 s and 4.0 GB against 3.05 GB, for a proof
  of 249 KB instead of 344 KB (one claim, the candidate guest); 1.31 s against 0.89 s on today's seven. Rate 1/2 (the
  default) is the phone's setting; nothing to gain there. (The aggregate proof is 344 KB with the candidate guest's
  six openings, 332 KB today.)

## 5. Phones (estimates, not run)

From 2.b's measured end-to-end times and the x86 ratios of §0 (the Core Ultra's, full memory for the 12 GB and 8 GB
phones, low for the 4 GB ones; the phones' aggregation share is about half, as on x86):

| | 2.b today | one claim, today's guest (the speedups) | one claim, the candidate guest |
|---|---:|---:|---:|
| Galaxy S25 (full) | 4.8 s | 4.6 s | **4.0 s** |
| Galaxy A56, S21 (full) | 14.6, 14.4 s | 13.9, 13.7 s | **12.3, 12.1 s** |
| iPhone 13 (low) | 16.3 s | 14.4 s | **12.5 s** |
| Pixel 3a, Galaxy A15 (low) | 54, 47 s | 48, 42 s | **41, 36 s** |

(ratios: full 1.961 / 2.058 and 1.729 / 2.058; low 2.141 / 2.414 and 1.857 / 2.414.) A phone whose low-memory passes
are slower relative to its full mode than x86's gains more.

## 6. Status and next steps

- **One claim on `W`**: implemented as an option, tested (synthetic circuits, the real proofs at 8 and 128
  signatures, the contract = the verifier, the attacks on the folded claim), measured on both hosts, reviewed once
  by an independent agent (§2.3). Not in Lean, not on a phone. It dominates 2.b (the same gas and bytes, one
  opening fewer, a smaller contract, one soundness term fewer): the next step is an independent review, then making
  it 2.b (a re-pin of S32's vectors).
- **The prover speedups**: the same proofs, measured; ready to merge.
- **The candidate guest**: measured; leanVM's decision (its Lean transcribes the guest). With it and one claim on
  `W`, 2.b's aggregation is 0.56 s instead of 0.86 s (Core Ultra) and its low-memory peak 1.15 GB.
- Then: the phones (Device Farm) at `PI2_FOLD=one` with `--features guest-v15`, in the three memory modes.

## 7. Reproduce

```sh
cargo test --release -p leanvm_rec --test pi2                                     # the one-claim fold's tests
PI2_ROWS=32 PI2_FOLD=one PI2_VECTOR=keccak8_rec4 cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_end_to_end
PI2_ROWS=32 PI2_FOLD=one LEANVM_TRACE=<trace> cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture
PI2_ROWS=32 PI2_FOLD=one LEANVM_TRACE=<trace> cargo run --release -p leanvm_rec --example recursion_statement -- one.pcs
cargo build --release -p aggregate [--features guest-v15]
taskset -c 0-7 target/release/aggregate --threads 8 --repeat 3 --memory full|medium|low one.pcs
python3 params/leanvm_rec_params.py
```
