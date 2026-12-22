<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Night run `rgas2`: the recursion's next cut, from an inventory (π2v8: no setup constant)

Base: `night-opt` `55eea311` (π2v7 on D8t with the frame scan: 400 B, 6 claims, **52,024 gas**, standard 42,293).
π1 is fixed (its PIOP, format, commitments, three claims); only π2 changes. Measured figures are this branch's (timings on an Intel Core
Ultra 7 265 and an AMD EPYC 9355P); "estimate" marks the rest.

**Status (2026-12-21).** π2v8's PIOP and constant-free circuit are current (π2v10 keeps them, `eipfaithful.md` §7).
The gas figures here are of the frame-of-claims model (`pcs_gas` 5,000 + 1,000 a claim, 40 B of frame a claim), history;
today π2v10's proof frame pays 41,480 at 128 signatures.

## 0. Result

| 128 signatures | π2v7 (`55eea311`) | **π2v8** (`1d9af007`) |
|---|---:|---:|
| calldata | 400 B | **376 B** (`κ(t)` gone) |
| claims, frame | 6, 241 B | 6, 241 B |
| execution | 21,073 | 21,800 (+727: 9 more selector pairs) |
| standard / floor | 42,293 / 52,024 | 42,660 / 50,488 |
| **paid** | **52,024** | **50,488 (−1,536, −3.0%)** |
| 400 signatures | 52,024 | **50,488** (execution 22,467, standard 43,303) |
| contract code | 9,527 B | 9,863 B (10,177 B at 400) |
| `F`'s claim dropped (the fallback) | 664 B, 72,480 | 640 B, 67,384 |
| π2's soundness (`Q/ε`, `Q = 2^64`) | 148.20 bits | 148.20 bits (the `t` round; the setup's `ρ` round is gone) |
| circuit: positions used / pairs | 15,967,064 / 110 | 16,023,880 (95.5% of `2^24`) / 119 |
| the setup commitment | `2^25` words (`κ`, `κ + σ`) | `2^24` words (`σ`) |

Prover (the pipeline, 8 threads, interleaved with the base): §4.

## 1. The inventory (π2v7, 128 signatures)

**The 400 bytes**, each with why it is there:

| item | bytes | gas at the floor | why |
|---|---:|---:|---|
| π1's statement (the public input) | 32 | 2,048 | the statement itself |
| `W`'s root, out-of-domain answer | 40 + 24 | 4,096 | the witness must be bound before `α, γ` (the copy argument); the EIP's commitment format |
| `Q`'s root, out-of-domain answer | 40 + 24 | 4,096 | the quotient depends on `α`: a second commitment |
| the 8 fold values `w(t + ω_k)` | 192 | 12,288 | every role's quadratic formula reads its row's 8 cells (permuted by `XOR k`): a rank-one claim binds exactly the values it spans (`ideas.md` §4.6) |
| `σ(t)` | 24 | 1,536 | the identity's `c_h = (α + t)(α + σ(t))` (the claim on `Q`'s point and value) and the setup claim's value |
| `κ(t)` | 24 | 1,536 | `R`'s `(P_v(t) + κ(t))(α + t)` and the setup claim's value: **removable** (§2) |

**The 6 claims** (3,560 gas each: 1,000 + 40 B of frame): π1's `C1`, `C2`, `F` (fixed by π1, hashed in π2's circuit);
π2's `W` (the row's fold, `ρ` after the fold values), the setup (`κ(t) + ρ σ(t)`), `Q` (the identity).

**The floor of this family** (rows of 8 at `N = 2^24`, a quotient PIOP with a copy argument and one non-succinct
setup): two prover commitments and the setup, so three claims of π2's own; the statement, two commitments, the 8 fold
values and `σ(t)`: **376 B, 6 claims, 50,488 gas**. π2v8 reaches it.

## 2. π2v8: no setup constant

**Observation.** In π2v7 the verifier needs `σ(t)` and `κ(t)` apart (`rlcvp.md` §6), and any claim's value is a number
the contract computes, so each costs a sent value. But `κ` is a fixed public column: the verifier can evaluate it
itself if it is sparse, `κ(t) = Σ_i κ_i L_{ω_i}(t) = w_m(t) Σ_i κ_i / (t + ω_i)` (the Lagrange polynomial of a point of
the Cantor subspace, `Z_V' = 1`; it is the indicator of a pair of one position, which the verifier already evaluates).
D8t's `κ` had 11,853 nonzero entries (128 signatures): 10,922 of ι (86 set bits of `RC` a permutation, 127
permutations), 594 other ones (pad10*1, `K320`'s suffix bits, the later blocks' padding XORs), and 337 `K` words (π1's
verifier's 333 `E` constants). So the circuit must make its constants without `κ`; rlcvp's estimate for ι alone was 86
more selector pairs (+6.5K execution).

**The circuit, constant-free** (`crates/leanvm/rec/src/circuit/{keccak,keccak8,compile}.rs`):

- **ι as a cell, not a region.** Χ row role 0 pushes `χ_0 + c_7` in every Χ row; cell 7 (a forward, no longer a free
  self-loop) pulls `RC_j[z']`: a one at the plane-0 rows where `RC_j`'s bit is set, else the row's own role-6 push
  (role 6 is a spare slot of formula 0, so it pushes 0: one wire inside the row). No new region, no new pair, one more
  formula term; the forward then ends at a free end (junk).
- **Ones as a region's constant formula.** `spec::Poly` gets a constant term. The `one` region has every role's formula
  the constant 1 (its pulls are free ends); `Constants::fresh(1)` hands out its slots. Its rows are filled to a power of
  two (`Constants::close`), so no layout block pads it with rows whose push (1) would not be their pull (0). A
  permutation's ones (ι's 86, its input's) are made before its rows (`Sponge::absorb`), so its rows stay consecutive and
  one witness-plan template serves every permutation of a shape (`tests/witness_plan.rs`: four templates).
- **`K` constants packed from ones.** A constant word `c ∉ {0, 1}` is `Σ_{e ∈ bits(c)} x^e` by the existing packer
  (Horner windows of 7), its bits the `one` region's slots, absent bits a shared zero (`compile::konst`).

Cost in positions: 15,967,064 → 16,023,880 (+56,816: 4,096 `one` rows, 32,768 positions, and 337 packings; 95.5%
of `2^24`; 97.1% at 400 signatures). Pairs 110 → 119 (the `one` region's 8 roles, one block of `2^12` rows, and one
more block; `tests/circuit.rs`'s report: 4,096 `one` rows at 128 and at 400 signatures). `κ` = 0 at both shapes.

**The PIOP** (`pi2/{verifier,prover}.rs`, transcript `leanvm-rec-pi2v8`, IV tag unchanged: the IV hashes the circuit's
digest, which binds its formulas, their constants and `κ`):

- the setup commits `σ`'s `B` coefficients alone (`2^m` words; π2v7: `κ` then `κ + σ`, `2^(m+1)`);
- the stream after `Q`'s commitment and `t`: the `2^r` fold values and `σ(t)` (no `κ(t)`); then `ρ`, `W`'s fold alone;
- the setup's claim at `t`'s digits `(w_0, …, w_{m−1})`, value `σ(t)`;
- `κ(t)` is the verifier's: `Spec::kappa` lists `κ`'s nonzero entries as one-position pairs, whose `κ_i / (t + ω_i)`
  join the pushes' fraction `A / B` (so `P_v(t) + κ(t) = v_0 + w_m A / B`, one inversion as before). The real circuits
  have none; the synthetic test circuits (`pi2::synth`) keep a few, which exercises the sum;
- the formula constants are part of `P_v` (`E_g` evaluates `Lin::constant`), in the prover's coset pass as in the
  verifier (both already supported linear forms with constants, for the ports).

## 3. Soundness (as `Q/ε`)

π2v7's argument (`rlcvp.md` §3) with two changes in step 1:

1. **The values at `t`.** `W`'s claim (degree 7 in `ρ`, `ρ` drawn after the fold values) binds the row's cells, error
   `8/|E|` over `L_W L_Q`. The setup is honest (`L = 1`, its commitment the contract's constant): its claim at `t`'s
   digits holding means the sent `σ(t)` is `σ(t)` exactly (no challenge: π2v7's degree-1 `ρ` round is gone). `κ(t)` is
   computed from public data: exact.
2. **The identity, the layout lemma, the copy argument**: unchanged. `κ` is any public column (zero here); the formula
   constants are part of the public formulas, so `P_v` stays a function of `w` and public data, fixed before `α` with
   `w`; `deg P_v ≤ 3N − 2 − 2^s` as before (a constant times an indicator has degree below `N`), so `I` has degree at
   most `4N + 1` and the `t` round keeps its error.

| round | error | after the lists (`listHi`: `L_W` 825, `L_Q` 277) |
|---|---|---:|
| copy argument `(α, γ)` | `(2N + 2J + 1)/2^192` over `L_W` | 157.3 |
| `t`: `I`, degree `≤ 4N + 1` | over `L_W L_Q` | **148.2** |
| `ρ`: `W`'s fold, degree 7 | over `L_W L_Q` | 171.4 |

π2 at 148.20 bits as `Q/ε` at `Q = 2^64` (unchanged); the recursion stays π1-rec4's 139.61 bits.

**The circuit** (the Keccak-f argument of `rd8t.md` §3 with ι moved): a Χ row's role 0 pushes `χ_0 + c_7`, and `c_7`
is the push `σ` sends there: a `one` slot's (the constant 1) where `RC_j[z']` is 1 at plane 0, else the same row's
role-6 push (formula 0: the constant 0). So role 0 pushes `χ_0 ⊕ RC_j[z']` at plane 0 and `χ_0` elsewhere: ι∘χ. Cell 7
then forwards its value to a free end (a pull no formula reads). A `one` slot's push is 1 whatever its pull (its
formula reads nothing). A packed constant is `Σ_e b_e x^e` by the packer's formulas (`units::Packer`, unchanged), its
bits ones or the shared zero. Every input constant of a permutation (pad10*1, the capacity's zeros) is a `one` slot's
push or a spare slot's (zero). Tested: `tests/d8t_attacks.rs` (adapted: ι skipped at a round's set bits, a padding one
made zero, an input constant changed, B's second-block padding ones; a raw change at every role of the Keccak regions,
**Χ role 7 included, now caught**), `tests/circuit_audit.rs` (the three real shapes), `circuit::tests` (Keccak-256 at
every length, both widths), `tests/witness_plan.rs`.

**Completeness**: π2v7's nonzero requirements, unchanged.

## 4. Prover (measured)

The pipeline (`tests/pipeline.rs`: trace of 128 signatures → π1-rec4 and its openings → π2's witness, proof and
openings), 8 threads, `Memory::Low` (the default), one run = 3 warm passes (median), base = `55eea311`'s source
(π2v7 on D8t), interleaved. Phases: π1 / π1's openings / π2's witness / π2's proof / π2's
openings / total.

**Intel Core Ultra 7 265** (AVX2 + GFNI + 256-bit VPCLMULQDQ, 8 P-cores `taskset -c 0-7`, `-C target-cpu=native`,
built on it; load 4.8–6.2 from other work on the other cores):

| run | base | π2v8 |
|---|---|---|
| 1 | 1.681 / 0.439 / 0.017 / 1.367 / 0.748 / **4.230** | 1.713 / 0.453 / 0.017 / 1.325 / 0.726 / **4.217** |
| 2 | 1.708 / 0.454 / 0.017 / 1.390 / 0.765 / **4.315** | 1.669 / 0.440 / 0.017 / 1.298 / 0.709 / **4.114** |
| 3 | 1.684 / 0.440 / 0.017 / 1.372 / 0.747 / **4.243** | 1.710 / 0.450 / 0.017 / 1.322 / 0.727 / **4.207** |
| median total | 4.243 s | **4.207 s (−0.04 s, −0.8%)**: π2's proof −0.05 s, its openings −0.02 s |
| live peak / warm RSS | 5.30 GB / 6.5–6.9 GB | 5.12 GB / 6.3–7.6 GB |

**AMD EPYC 9355P** (AVX-512, `taskset -c 0-7`, idle; both binaries built with `AGENTS.md`'s Zen 5 flags, each
from its own target directory):

| run | base | π2v8 |
|---|---|---|
| 1 | 0.868 / 0.217 / 0.011 / 0.686 / 0.376 / **2.148** | 0.876 / 0.216 / 0.009 / 0.684 / 0.376 / **2.147** |
| 2 | 0.877 / 0.215 / 0.011 / 0.681 / 0.374 / **2.150** | 0.877 / 0.216 / 0.009 / 0.687 / 0.371 / **2.172** |
| 3 | 0.871 / 0.215 / 0.012 / 0.681 / 0.374 / **2.136** | 0.874 / 0.213 / 0.011 / 0.672 / 0.373 / **2.135** |
| median total | 2.148 s | **2.147 s** (the same) |
| live peak | 5.29 GB | 5.29 GB (π1's phase) |

Where π2 gains: the setup's opening at `2^24` words instead of `2^25` (π2's openings), and no `κ` on `D` (zero: not
transformed in `Memory::Low`, not stored in `Memory::Fast`; π2v7 kept `2N` words of `κ` on `D` in `Fast`). The circuit
is 0.3% larger in used positions; `N` is the same.

## 5. The other candidates (dead ends, with reasons)

- **(a) `κ` removal** (above): done. rlcvp's estimate (86 pairs, +6.5K execution, −0.9K) assumed ι as role variants on
  cosets; ι as a cell costs no pair, and the ones' region 8.
- **(b) An `E` value replaced by a `K` value, or derived.** Every value at `t ∈ E` is in `E`; a `K` challenge costs
  `2^-37.7` a point (`ideas.md` §4.7). `σ(t)` cannot be derived: the setup claim's value is hashed into its payload, so
  the contract must know it; solving it from the identity would need `h(t)` and `q(t)` apart (two values for one). The
  fold values are the row's span (8 at rows of 8).
- **(c) The setup's claim merged, or the setup succinct.** A claim is one commitment at one point: the setup cannot
  ride on `W` or `Q` (prover-chosen tables; a copy of `σ` there must still be checked against the setup at a random
  point, a claim). The setup's out-of-domain answer is `σ` at a point fixed by its root, known to the prover in advance:
  useless as the identity's point. A fully succinct `σ` would save the claim and `σ(t)` (−5,096 at the floor, then the
  standard side binds: about 39.1K + the execution of evaluating `σ(t)`): the Keccak part is periodic (aligned blocks;
  ρ's rotations as carry chains over `z`'s six bits, 8–12K of execution, `fable-ideas.md` §3), but the glue's wiring
  (about 460K positions, π1's verifier's graph) is irregular. A partly succinct setup still costs the claim: no gain.
- **(d) One root for `W` and `Q`.** `α` must follow `W`'s binding; a binding the block cannot open (any hash but a
  leanPCS root) cannot carry `W`'s claim, and drawing `α` from π1's payloads lets the prover choose `W` after `α`
  (`fable-ideas.md` §7(a)). Two roots stay.
- **(e) One of π1's claims absorbed by verifying its opening in π2's circuit** (estimate): a leanPCS opening of a
  `2^26`-word table checks on the order of 100 queries' Merkle paths (about 25 SHAKE256-320 hashes each, a Keccak-f or
  two a hash) plus the folds: a few thousand Keccak-f a claim, against π2's 127 in all at `2^24` positions: `N`
  would grow to `2^28` or more (π2 ×16 or worse) to save 3,560 gas a claim. Dead.
- **Rows of 4** (4 fold values: −96 B, −6,144 gas) need `N = 2^25` (`rd8t.md` §4: about 6 positions a state bit and
  round): π2's proof and openings ×2, far past the +3% budget.
- **What is left** in the family: the statement (32 B) and the EIP's formats. With 7.8K of standard slack, execution
  is free; nothing else in the 376 B can be recomputed by the contract.

## 6. Reproducing

```sh
cargo test --release -p leanvm_rec                                                   # every default test
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture          # gas, end to end at 128, pins
PI2_VECTOR=keccak_rec4 cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_end_to_end
cargo test --release -p leanvm_rec --test circuit --test circuit_audit -- --ignored --nocapture --test-threads 1
LEANVM_TRACE=<trace> cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture    # timing, prints
```

## 7. On top of rtime (merged `night-opt` `6081df4f`, 2026-12-19)

rtime's prover kernels (π2's numerators in interleaved inversion chains; in `Memory::Low` a `σ + κ` column whose `κ`
was added in the numerators' loop) merged in `4b00bad3`: with π2v8 the setup's words are `σ`'s alone, so the
`Memory::Low` column is `σ`'s own and nothing is added; rtime's other changes are kept. The tests after the merge:
every default `leanvm_rec` test, `d8t_attacks`, `pi2_real` (`real_gas`, `real_end_to_end` at 128 and 400
signatures: 376 B, 50,488 gas both; the dropped-claim fallback 640 B, 67,384), unchanged pins.

The pipeline on the Core Ultra (AVX2 + GFNI, 8 P-cores, `Memory::Low`, interleaved, base = `night-opt` `6081df4f`; load 4.7–6.1
from other work), π1 / π1's openings / π2's witness / π2's proof / π2's openings / total:

| run | `night-opt` | `night-opt` + π2v8 |
|---|---|---|
| 1 | 1.539 / 0.459 / 0.017 / 1.375 / 0.767 / **4.141** | 1.545 / 0.467 / 0.017 / 1.302 / 0.730 / **4.032** |
| 2 | 1.535 / 0.461 / 0.030 / 1.367 / 0.769 / **4.131** | 1.531 / 0.463 / 0.016 / 1.306 / 0.730 / **4.022** |
| 3 | 1.538 / 0.456 / 0.031 / 1.370 / 0.766 / **4.137** | 1.502 / 0.449 / 0.017 / 1.284 / 0.713 / **3.943** |
| median | 4.137 s | **4.022 s (−0.115 s, −2.8%)**: π2's proof −0.07 s, its openings −0.04 s |
| live peak | 5.02 GB | 4.84 GB |

The π2 prints `aa63bde2`, `62302112` hold (the pipeline's pin check passed on the Core Ultra). Not adapted at the time: the Lean-facing
`tests/lean_d8_circuit.rs` (ignored; `formal/RecCircuit`'s D8 runner) still describes D8t's pre-π2v8 sponge (ι by
`κ`, no `one` region, `Poly` without its constant): to adapt with the Lean.
