<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion's prover-time / gas frontier

The recursion benchmark (8 leanXMSS signatures verified by leanVM's Keccak VM, π1-rec4, then verified on chain) in
eight designs: the two deployed ones, Slow-Prover/Low-Gas (π2 in D8t) and Fast-Prover/High-Gas (π2 in S32), the most
gas-efficient, and six prototypes that pay more gas for a faster prover (five on the frontier, `pareto.svg`). In every design the signatures are verified
by leanVM (π1's proof of the Keccak VM's execution, from its real trace); what changes is how π1's proof is verified
on chain. **Prover time** is `bench.sh`'s: the proof frame's proofs from the trace plus the aggregation of all their
leanPCS openings into one leanVM proof (`mobile/aggregate`), 8 threads (`taskset -c 0-7`), warm medians. **Gas** is
`evm_link::frame::proof_frame_gas` ([`frame.md`](frame.md) §3).

## 1. Where the time goes (8 signatures, the EPYC)

AMD EPYC 9355P, 8 threads (`taskset -c 0-7`), 2026-12-27; `tests/pipeline.rs` (5 warm passes, medians; it now prints
π2's prover's phases) and `aggregate --repeat 5` (`--keep` for fewer openings).

| | Slow-Prover/Low-Gas (D8t, `2^24`) | Fast-Prover/High-Gas (S32, `2^23`) |
|---|---:|---:|
| π1: proof to its stream (commitments 0.02, Flock 0.016, heap, quotients, batch) | 0.101 s | 0.096 s |
| π1: its three openings (π2's witness replayed meanwhile) | 0.046 | 0.046 |
| π2: witness replayed | 0.005 | 0.003 |
| π2: `W` transformed and committed | 0.041 | 0.020 |
| π2: `h` on `V_m` | 0.056 | 0.034 |
| π2: `q` on the extension coset | 0.254 | **0.218** |
| π2: `Q` committed (`11N` words) | **0.313** | 0.150 |
| π2: its three openings (`Q`'s the largest) | 0.233 | 0.124 |
| **the proofs** (pipeline total) | **1.054** | **0.690** |
| the aggregation of the 6 openings | 0.440 | 0.434 |
| **prover** | **1.49 s** | **1.12 s** |

π2 is 87% (D8t) and 80% (S32) of the proofs; π1 is 0.14 s. π2's cost is its `N`: its circuit is 117 Keccak-f (π1's
transcript 99, π1's claims' hashes 18) at 49,152 positions each in S32 (122,880 in D8t), plus about 0.47M positions
of glue (6,217,504 of `2^23` in S32). No row width does better than 38,400 positions a Keccak-f (`x5h-s64`), and
`2^22` needs at most about 75 Keccak-f in S32, `2^21` about 33.

**The aggregation is a step function of the number of openings** (S32's statement, `--keep`):

| openings | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| time | 0.086 s | 0.143 | 0.232 | 0.258 | **0.293** | **0.434** |
| guest cycles | 349K | 680K | 1.01M | 1.34M | 1.67M | 2.05M |

About 330K cycles an opening (its size hardly matters: π2's `Q` at 27 variables costs 4% more than a 23-variable
one). At 6 openings the guest's MUL and DEREF tables pass `2^19` rows and double: **5 openings save 0.14 s**.

**π1's stream** at 8 signatures is 8,720 B and its chain 99 Keccak-f ([`pi1.md`](pi1.md) §4): the seed 1, `C1`'s
call 1 (88 B), Flock's skip 2 (192 B), Flock's 37 rounds 37 (48 B each, 1,776 B), `C2`'s call 13 (the 64 slices
and `C2`, 1,600 B), the values at `t` 22 (2,832 B), the batch's 11 pairs and plain round 23 (2,160 B). A byte of the
frame costs 64 gas (the floor). So moving a chain call to the contract costs its bytes at 64 gas and saves its
Keccak-f in π2: 48 B a Keccak-f for Flock's rounds, about 33 B for π1's claims' hashes (the contract encodes the
claims: their roots, the batch's point, the values), 96 B for the batch's pairs, about 130 B for the large absorbs.

## 2. The designs

Every prototype keeps π1-rec4's proof from the real trace (Keccak Fiat–Shamir, nothing specialised to XMSS), its
leanPCS openings and the aggregation; each is an option of the same tree, the deployed proofs and contracts unchanged
(their pins), and has a pinned end-to-end test on the real proof: the contract = its Rust verifier word for word,
`LEANPCS_VERIFIER` accepting with exactly its `limits.execution`, the statement the one the real openings prove, every
calldata byte flipped at bits 0 and 7 rejected, the frame's attacks rejected.

- **p1, π1 on chain** (`leanvm_univariate::direct`; `tests/direct.rs`, `tests/direct_pipeline.rs`). No π2: π1's
  recorded verifier is the PIOP contract, the frame's transcript π1's 8,720-byte stream, three claims (`C1`, `C2`,
  `F`). π1's seed absorbs the frame's resolved claim (transcript `leanVM-direct-v1`; past the seed the proof is
  π1-rec4's). The contract's ring weight and transcript sponge are loops (`codegen::Entry::compact`), but it is
  69,546 B: **not deployable under EIP-170** (nor EIP-3860's initcode limit), and it cannot be split (the pure context
  halts every call); it needs a code-size limit of about 70 KB (EIP-7907) or a hand-written looped verifier.
- **p2 and p5, hybrids** ([`hybrid.md`](hybrid.md); `leanvm_rec::side`, `PI2_CUT=22|21`, `tests/hybrid.rs`): the
  contract recomputes chosen runs of π1's chain on `KECCAKF1600` from a side region of π2's stream and encodes and
  hashes π1's claims; π2 (S32, block fold) proves the rest; every value crossing the cut (chain states, challenges,
  scalars, row counts) is a π2 port. p2: the first 30 of Flock's 37 rounds on chain, π2 at `2^22`. p5: everything but
  the values at `t`, π2 at `2^21`. The cuts were moved past the cheapest ones (24 rounds: 158,216 gas; `2^21` with
  `C2`'s call in π2: 331,784) so that the contracts fit EIP-170: the indicators' code grows with a tight layout.
- **p3, one setup commitment** (`pi2::one_setup`, `PI2_SETUP=one`, `tests/one_setup.rs`): π1's `F` and π2's setup
  (`σ`) are one commitment `G` (two blocks); π1's `F` claim travels in π2's data (its point and value bound by ports),
  and the two claims on `G` are reduced to one by the line through their points (`n − 1` coefficients, one challenge
  on π2's chain). Five openings instead of six: the aggregation drops below its step (§1).
- **p4, a sumcheck π2** ([`pi2z.md`](pi2z.md); `PI2_PIOP=sumcheck`, `tests/pi2z_real.rs`): the same compiled circuit
  proved by a multilinear PIOP without quotient: `W`, then a logup helper `H = W/(α + id) + P/(α + σ)` committed after
  `α, γ`, one sumcheck of `eq(ϱ, x)(H A S + W S + A P) + λH` (5 role rounds of degree 4, 18 row rounds of degree 5),
  then S32's block fold. No `q` on the extension coset and no `Q`.
- **p6, p4 with p3's single setup** (`PI2_PIOP=sumcheck PI2_SETUP=one`, `tests/pi2z_one_setup.rs`; [`pi2z.md`](pi2z.md)
  §7): five openings.

## 3. Measured

**One session on h1**, an idle AMD Ryzen 7 PRO 8700GE (Zen 4, AVX-512, 8 cores), 2026-12-27: `docs/pareto.sh`
(`RUSTFLAGS="-C target-cpu=native"`, `taskset -c 0-7`, 8 threads, `REPEAT=3`): the eight designs interleaved, each
run the pipeline's median of 5 warm passes (low-memory provers) and the aggregation's median of 5 warm proofs (default
mode); medians of the 3 runs (each design's runs within 3%). Gas: the `BENCH` lines of the end-to-end tests on the
committed `keccak8_rec4` (p1: its own committed proof from the same trace). `pareto.py` draws
[`pareto.svg`](pareto.svg) from [`pareto.csv`](pareto.csv).

| | design | prover | proofs (π1 + π2) | aggregation (openings) | paid gas | frame | contract | peak RSS proofs / aggregation |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 2.a | D8t (deployed) | 3.44 s | 2.59 (0.28 + 2.31) | 0.85 (6) | **41,480** | 570 B | 10,186 B | 3.43 / 4.15 GB |
| 2.b | S32 (deployed) | 2.38 s | 1.54 (0.28 + 1.26) | 0.84 (6) | **59,865** | 834 B | 18,937 B | 1.86 / 4.15 GB |
| p3 | one setup | 2.12 s | 1.54 (0.26 + 1.28) | 0.58 (5) | **111,112** | 1,658 B | 21,260 B | 2.01 / 2.96 GB |
| p2 | hybrid, `2^22` | 1.74 s | 0.91 (0.29 + 0.62) | 0.84 (6) | **176,648** | 2,682 B | 23,793 B | 1.05 / 4.14 GB |
| p4 | sumcheck π2 | 1.49 s | 0.66 (0.28 + 0.38) | 0.84 (6) | **227,336** | 3,474 B | 22,027 B | 1.32 / 4.14 GB |
| p6 | sumcheck π2, one setup | **1.23 s** | 0.65 (0.26 + 0.39) | 0.58 (5) | **280,072** | 4,298 B | 24,420 B | 1.46 / 2.97 GB |
| p5 | hybrid, `2^21` | 1.29 s | 0.64 (0.28 + 0.37) | 0.64 (6) | 430,088 | 6,642 B | 24,052 B | 0.66 / 3.50 GB |
| p1 | π1 on chain | **0.70 s** | 0.27 (0.27 + 0) | 0.43 (3) | **569,864** | 8,826 B | **69,546 B** | 0.53 / 2.18 GB |

- **The frontier** is 2.a, 2.b, p3, p2, p4, p6, p1; p5 is beaten by p6 (faster, 150K less gas). From 2.b, the
  cheapest prover second costs about 190K gas (2.b → p6: −1.15 s for +220K), the last half second 290K (p6 → p1).
- **Where the time went**: the levers are π2's quotient (p4: π2 1.26 → 0.38 s), π2's `N` (p2, p5) and the
  aggregation's step at six openings (p3, p6: 0.84 → 0.58 s; p5's smaller openings also stay below it). With both,
  p6 is π1 (0.26 s) + a sumcheck π2 (0.39 s) + five openings (0.58 s): the aggregation is now the largest part, and
  p1's 0.70 s is π1 alone and its three openings.
- **The gas** is the frame's bytes in every prototype (all pay the floor, `64 · frame + 5,000`): a sumcheck's rounds
  and the row's values (p4: +2.6 KB over 2.b), π1's chain bytes moved on chain (p2: +1.8 KB, p5: +5.8 KB, p1: the
  whole stream), the line and `F`'s claim data (p3, p6: +0.8 KB). Execution stays below the floor everywhere.
- **The EPYC** (AMD EPYC 9355P, indicative, measured by each prototype's author interleaved with 2.b on a shared host):
  2.b 1.12–1.14 s, p3 about 1.0–1.1, p2 0.88, p4 0.79, p6 0.68, p5 0.70, p1 0.41 s. The ordering is the Ryzen's;
  the aggregation is a larger share there.

**Soundness** (bits as AGENTS.md's "Numbers", argued for each prototype and checked by an independent adversarial
review; none is in the Lean): p2, p3, p4, p5, p6 about 155.4 bits like 2.a and 2.b (π2's rounds 159.9–160.0 with
their openings; p3's and p6's line `n/|E|` = 187.4 bits; p2's and p5's wide ports `9/|E|`; p4's zerocheck at
`τ^(2^j)` of degree `2^m − 1`); p1 155.63 bits (π1's recorded graph, without the recursion's reduction and its two
unbounded terms; its new seed is argued, outside the Lean). New setup hypotheses: p3 and p6, `G` is the honest
commitment of `F`'s and `σ`'s tables.

**Reviews** (2026-12-27, one independent reviewer each): all six **sound as built**, no critical or major finding
but p1's contract size; the minor findings fixed (checks of `F`'s constant claim words in p3, guards in p2/p5's
compiler and loops, a fair setup codeword in p4, documentation), and the reviewers' tests kept
(`tests/{one_setup_review,pi2z_review,pi2z_one_setup_review,hybrid_review}.rs`, `direct.rs`'s and the compact
sponge's).

**What productionising each would take**: the Lean (each design's new rounds: p3/p6 the line and `G`'s setup check,
p4/p6 the zerocheck and logup, p2/p5 the side chains and wide ports; p1 its seed in π1's `Spec`); the 128- and
400-signature shapes (p2/p5's cuts are fixed chain indices at 8 signatures and must be refitted; p4/p6 fit S32's
`2^23`, which holds 400); the contract size (p6 has 156 B to spare under EIP-170, p1 needs EIP-7907); phones (p4/p6
have no file-mapped low-memory mode yet; p1, p2 and p5 need the least memory).
