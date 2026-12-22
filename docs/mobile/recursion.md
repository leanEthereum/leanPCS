# The recursion's prover on phones: where the time goes, the AArch64 kernels

The pipeline at 8 signatures (`crates/leanvm/rec/tests/pipeline.rs`, low memory, 8 threads; [`PHONES.md`](PHONES.md))
on AWS Device Farm, 2026-12-22. Every change below keeps the proofs: the pipeline's four Keccak-256 prints are x86's
on every phone (`42060b4b`, `6b89896b`, `1a98876d`, `170fc185`).

## Where the time goes

π2 is most of it: its circuit has `2^24` positions at 8 signatures as at 128 (π1's verifier, mostly Keccak-f, does
not shrink with the signatures), while π1 takes 0.4 s on the S25 and 1.4 s on the A56. One warm pass, `PI2_PROFILE`:

| | S25 | A56 |
|---|---:|---:|
| π1-rec4, to its stream + its openings | 0.59 s | 1.86 s |
| π2: `W`, transform and commit | 0.20 | 0.55 |
| π2: `h` on `V_m` | 0.23 | 0.57 |
| π2: `q` on the extension coset (`w`, `h` on `D` 1.2 s on the A56; the numerators 1.0; `q`'s coefficients 0.6) | 1.15 | 3.05 |
| π2: `Q`'s table and commitment | 1.86 | 5.59 |
| π2: openings (`Q`'s 1.0 / 3.5 s) | 1.22 | 4.0 |
| **total** | **5.3** | **15.8** |

`Q`'s commitment and opening (leanPCS on `11 · 2^24` words) are 2.9 s of the S25's 5.3 and 9.1 s of the A56's 15.8.
`simpleperf` (cpu-clock, the whole run): leanPCS's encode (`run_layers_skipping`, `Stage::fill`, `Rebuild`) 25% on
the S25, 41% on the A56; the trees' SHAKE256 24% and 14%; `quotient::ntt`'s transforms 16% and 13%; π2's numerators
(`quotient_on_extension`, `Compiled::eval`, `h_on_v`) 8% and 7%; `memmove` 2.5% and 4%.

## Changes

1. **`quotient::ntt`'s NEON reduction by a lookup** (`lanes::reduce_u_tbl`): leanPCS's encode's `reduce_pair_tbl`
   ([`encode.md`](encode.md)) in the transforms and the `K` products; an `E` product's three limbs keep the shift
   fold (`reduce_u_shift`), its six lane products already loading the PMULL pipes. Four columns of `2^22`, 8 threads:
   S25 38 → 32 ms (−16%), A56 122 → 112 ms (−8%); a `Kx8` product −13% (S25), −6% (A56); an `Ex8` product by the
   lookup +10% on both (14.8 → 16.3 ns, 41.8 → 45.6 ns), hence the shift fold there. `QNTT_RED=shift` at build time
   restores the fold everywhere.
2. **The SHA3 Keccak with χ in `BCAX`** (`keccak256`, `Sha3Lane = Pair<Neon<true, 0>, u64>`, was `Neon<true, 4>`'s
   four plain χ lanes): batched SHAKE256 on 8 threads, S25 19.3 → 21.5 Mperm/s, A56 (noisy, its little cores) 3.3 →
   4.3 Mperm/s on 80-byte nodes. Of the other backends measured on the S25 (two NEON states alone, a second scalar
   state, four NEON states, the scalar code, the non-SHA3 hybrid) none was faster; two NEON states alone with `BCAX`
   was as fast in one round of two. The S21 (no SHA3) is unchanged.

Kept as they are, measured on the S25: leanPCS's encode's `NTT_RED=tbl` (`shift` 5% slower, `pmull4` and `mixed`
1-4%). Tried and dropped: a row's own three layers eight rows at a time transposed on NEON (`own_transposed`, AVX-512
only), half the products of `lanes_with`'s on every lane: the same time on the S25 and the A56 (four columns of
`2^22`: 43 against 43 ms, 109 against 110 ms).

## Numbers

The pipeline's total, the base (`1fcbc258`'s builds) and this change interleaved in one job (base, new, base, new),
two warm passes a run (the new builds also took `own_transposed`, dropped since as neutral):

| Phone | base | with the changes |
|---|---|---|
| Galaxy A56 (`leanvm_sha3`) | 15.64, 15.81, 15.79, 15.61 s | 15.44, 15.16, 15.40, 15.16 s (**−2.7%**) |
| Galaxy S21 (`leanvm_base`, no SHA3: the reduction only) | 15.47, 15.56, 16.15, 15.84 s | 15.09, 15.34, 15.72, 15.43 s (**−2.3%**) |
| Galaxy S25 (`leanvm_sha3`) | 5.55, 6.28, 8.75, 8.59 s | 7.94, 7.98, 7.16, 6.38 s (throttled: no result) |

On the A56, `q` on the extension coset 3.13 → 2.94 s, `Q`'s table and commitment 5.56 → 5.43 s, π2's proof 9.9 →
9.6 s; on the S21, `q` on the extension coset 3.21 → 2.83 s. The S25 ran that job at about 60% of its clock of an
hour before (a `Kx8` product 4.5 ns against 2.6), its passes drifting from 5.5 to 8.7 s: its 5.3 s of the profile
above was measured cool, the changes' effect there not.
