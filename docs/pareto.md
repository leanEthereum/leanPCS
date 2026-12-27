<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion's prover-time / gas frontier

The recursion benchmark (8 leanXMSS signatures verified by leanVM's Keccak VM, π1-rec4, then verified on chain) in
seven designs: the two deployed ones, Slow-Prover/Low-Gas (π2 in D8t) and Fast-Prover/High-Gas (π2 in S32), the most
gas-efficient, and five prototypes that pay more gas for a faster prover. In every design the signatures are verified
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

Expected positions (EPYC, 8 signatures; the measured ones in §3).

| | design | what is on chain | π2 | openings | gas (expected) | prover (expected) |
|---|---|---|---|---:|---:|---:|
| 2.a | Slow-Prover/Low-Gas | π2's verifier | D8t, `2^24` | 6 | 41,480 | 1.49 s |
| 2.b | Fast-Prover/High-Gas | π2's verifier | S32, `2^23` | 6 | 59,865 | 1.12 s |
| p3 | **one setup** | π2's verifier and a line reduction of π1's `F` claim and π2's setup claim to one claim on one setup commitment | S32, `2^23` | 5 | ~100K | ~0.98 s |
| p4 | **sumcheck π2** | a multilinear π2's verifier (zerocheck over S32's rows, a logup copy argument): no quotient `Q` | S32 rows, `2^23` | 6 | ~250K | ~0.8 s |
| p2 | **hybrid, `2^22`** | π1's cheapest chain calls (Flock's rounds, its claims) and their checks; π2 the rest | S32, `2^22` | 6 | ~230K | ~0.85 s |
| p5 | **hybrid, `2^21`** | p2's and the batch: most of π1's chain but its large absorbs | S32, `2^21` | 6 | ~350K | ~0.7 s |
| p1 | **π1 on chain** | π1's verifier, as its own PIOP contract | none | 3 | ~570K | ~0.37 s |

Why each should land there:

- **p1, π1 on chain** (the extreme): no π2, so the prover is π1 (0.14 s) and the aggregation of π1's three openings
  (0.23 s). The frame carries π1's 8,720-byte stream: about 570K gas at the floor (the contract's execution, π1's 99
  Keccak-f on `KECCAKF1600` at 60 gas and its algebra, stays below). π1's seed absorbs the frame's resolved claim, so
  this π1 has its own transcript name.
- **p2 and p5, hybrids** (built: [`hybrid.md`](hybrid.md)): the frontier between 2.b and p1 is set by π2's `N`, which halves only when about 42 (for
  `2^22`) or 84 (`2^21`) of π2's 117 Keccak-f leave it. The cheapest to move are the chain calls with the fewest
  bytes a Keccak-f: π1's claims (the contract encodes and hashes them, as the fallback of
  [`recursion.md`](recursion.md) §5 does), Flock's rounds, then the batch's pairs. The contract computes those calls
  on `KECCAKF1600` from calldata and the checks local to them (sumcheck rounds); the values crossing the cut (chain
  states, challenges, round values) are π2's public inputs, bound by its ports. π2 halves (0.55 s → about 0.28 s at
  `2^22`, 0.14 s at `2^21`). Moving π1's whole chain on chain (recomputing its Fiat–Shamir there) and leaving π2 only
  the algebra is dominated by p1: the calldata is the whole stream either way, and p1 has no π2 to prove. Moving the
  large absorbs (the values at `t`, the slices) costs the most gas a Keccak-f and is what p1 adds over p5.
- **p3, one setup commitment**: 6 openings cost 0.43 s to aggregate, 5 cost 0.29 s. π1's `F` and π2's setup are
  both fixed tables, so they can be one commitment `G` (two blocks); π1's claim on `F` and π2's claim on `σ` are two
  claims on `G` at two points, reduced to one by the line through them (the restriction of `G`'s multilinear to the
  line, about 24 coefficients in π2's stream, one challenge). One opening fewer for about 40K gas.
- **p4, a sumcheck π2**: a third of π2's prover is `q` on the extension coset and a third `Q`'s commitment and
  opening, both of the quotient. A multilinear PIOP over the same rows commits `W` and a helper for its copy
  argument and proves the rows' formulas by a zerocheck: no quotient, but its rounds and the row's values at the
  sumcheck's point are kilobytes of calldata (`x5h-gkr`'s estimate: about 190K in D8t's rows; S32's has more values).

The levers combine (p3's single setup applies to p2, p4, p5); the combinations measured are in §3.

### p3 as built (`PI2_SETUP=one`, `pi2::one_setup`)

`G` is one leanPCS commitment of two aligned blocks, `F`'s stack (π1's setup, zero-padded) then `σ`'s `B` coefficients
(π2's setup): `2^24` words in S32 (both blocks `2^23`), `2^25` in D8t (`σ` at `2^24`). Its root and out-of-domain
answer are contract constants and enter π2's IV (tag `leanvm-rec-iv-v7-one-setup`, which tells its transcripts apart;
the name stays `leanvm-rec-pi2v12-block`). π2's circuit hashes `C1`'s and `C2`'s claims only; `F`'s point (12 batch
challenges, its 23 coordinates their pairs) and value are π2's public data, bound by its ports (recursion.md §5).
After π2's stream (unchanged), the line `ℓ(s) = a + s (a + b)` through `a = (p_F, 0)` and `b = (t's digits, 1)`: the
prover sends `c_2 … c_n` of `ĝ(ℓ(s)) = Σ c_k s^k` (`c_0 = v_F`, `c_1` from `ĝ(1) = σ(t)`), the verifier draws `s*`
on π2's chain and the claim on `G` is `(ℓ(s*), ĝ(s*))`. The statement's five claims: `C1`, `C2`, `G`, `W`, `Q`. π1 is
unchanged (it opens `C1` and `C2` only). The prover's line: the low 10 variables by `dot_base` against the
coefficients of their `eq` weights in `s`, the rest by two small tables (10 ms in S32, 18 ms in D8t).

Soundness: `G` is the honest commitment of `F`'s and `σ`'s tables (the setup hypothesis, as both setups are today), so
a false `F` or `σ` claim makes the true restriction differ from the sent one at `0` or `1`, and `G`'s claim holds only
if `s*` is a root of their difference: `n/|E|` (`24/2^192`, 187.4 bits in S32; 25 in D8t). π2's other rounds, `W`'s
and `Q`'s out-of-domain binding are unchanged; `G` needs none (fixed). π2's rounds stay `2^-165.0` a query (S32),
159.96 bits with the openings; the Lean-style bound adds `24/2^192` to the `(2^29 + 2^18)/2^192` a call: 157.11 bits,
the recursion about 155.4 as before.

8 signatures (the trace of `keccak8_rec4.txt`), EPYC, 8 threads on cores 8–15 of a shared host (indicative: other
agents' builds ran meanwhile), 3 interleaved runs each, medians; `tests/one_setup.rs` pins the proofs and gas.

| | 2.b (S32) | p3 on S32 | 2.a (D8t) | p3 on D8t |
|---|---:|---:|---:|---:|
| proofs (pipeline, 5 warm passes) | 0.838 s | 0.780 s (the line 0.010) | 1.124 s | 1.159 s (0.018) |
| π1's openings | 0.054 | 0.036 | 0.047 | 0.038 |
| aggregation | 0.479 s (6 openings) | **0.328 s** (5) | 0.450 s (6) | **0.335 s** (5) |
| **prover** | **1.317 s** | **1.108 s** | **1.574 s** | **1.494 s** |
| guest rows (MUL, DEREF) | 558,127, 538,692 | 467,184, 451,293 (below `2^19`) | 562,267, 541,930 | 475,073, 458,069 |
| peak RSS (pipeline) | 1.86 GB | 2.00 GB | 3.44 GB | 3.84 GB |
| frame / transcript | 834 / 728 B | 1,658 / 1,552 B | 570 / 464 B | 1,418 / 1,312 B |
| PIOP execution | 39,065 | 44,306 | 21,218 | 26,600 |
| gas: standard / floor, paid | 59,865 / 58,376 | 78,290 / **111,112** | 37,794 / **41,480** | 56,744 / **95,752** |
| contract code | 18,940 B | 21,260 B | 10,188 B | 12,579 B |

After the review's fixes (`G`'s words are π2's setup's stack, `σ` not committed alone; the line on π2's chain resumed,
not a second run of its verifier; the same proofs and gas), S32 again, 3 interleaved runs on a busier host: 2.b
0.892 + 0.502 = **1.394 s**, p3 0.877 + 0.368 = **1.245 s** (the line 0.010 s); the per-circuit setup's resident
memory 0.40 GB (2.b) against 0.47 GB (0.54 GB before the fix), the warm peak RSS 1.87 against 1.99 GB: `G`'s first block
holds `F`'s words a second time (π1's batch reads its own `F` stack), 64 MB.

The frame grows by `F`'s 13 elements (312 B), the line's `n − 1` coefficients (552 B in S32, 576 in D8t), less `F`'s
claim hash (40 B). On an idle EPYC (§1's figures) p3 on S32 should be about 1.12 − 0.14 (aggregation) − 0.015 (π1's
`F` opening) + 0.010 (the line) + 0.015 (`G`'s larger opening) ≈ 0.99 s.

## 3. Measured

To be filled: the seven points measured in one session, interleaved, on an idle AMD Ryzen 7 PRO 8700GE (Zen 4,
AVX-512, 8 cores; `taskset -c 0-7`, 8 threads, `RUSTFLAGS="-C target-cpu=native"`); the EPYC served the development
and the profile of §1. `pareto.py` draws `pareto.svg` from `pareto.csv`.
