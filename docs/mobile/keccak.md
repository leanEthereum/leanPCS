# The trees' SHAKE256 on the Galaxy S21 (no SHA3 instructions)

What: the batched Keccak-f\[1600\] of `crates/upstream/keccak256` (`lanes.rs`), which hashes leanPCS's Merkle trees
(`lean_pcs_prover::ShakeTree`: about 44M permutations of 512-byte leaves, 4 each, and 12M of 80-byte nodes per
membership proof; a third of the S21 profile's samples, 2026-12-20).

## Result

- On AArch64 without SHA3 (the S21's Cortex-X1, A78, A55) the backend is `Pair<Neon<false>, u64>`: two states in
  NEON, a third in the integer registers, one round per loop iteration. It was the `kv_nosha3p1` experiment of
  8bf39430 (S21 prover 19.7 → 17.7 s); it is now the default, and the `kv_*` switches and the `exp` module are gone.
  With SHA3 the default is `Pair<Neon<true, 4>, u64>` (8bf39430's `kv_mix4p1`, measured then on a sha3 phone).
- A batch's remainder (fewer inputs than the backend's width) is hashed as one zero-extended group instead of one
  state at a time with the scalar code: with three states a group, the tree levels of 128, 64, 32 and 16 nodes each
  leave one or two. No change measurable on the S21 (within its ±1.5 s noise).
- S21 prover, 8 threads, interleaved in one job: this default 17.99 / 18.68 / 19.19 / 19.04 s against 8bf39430 built
  with `--cfg kv_nosha3p1` 18.35 / 19.07 / 18.78 / 19.15 s (means 18.73 and 18.84): the same within noise.
- Nothing else measured beat the hybrid, on the big or the little cores, so the backend is the same on every core
  (no per-core dispatch). Proofs unchanged (digest `85e92d224768f48d`).

## What was measured (Device Farm, S21, Mperm/s of `shake256_hash_many` on 256 inputs of 512 bytes)

| backend | A78, 1 thread | A55, 1 thread | 8 threads |
|---|---|---|---|
| scalar `u64` | 2.74 | 0.70 | 12.0–13.8 |
| NEON (2 states) | 1.99 | 0.72 | 11.5–12.3 |
| **NEON + scalar (3)** | **2.89–2.95** | **0.74–0.76** | **14.6–16.5** |
| NEON + 2 scalar (4) | ≈2.5 | 0.56 | 12.0 |
| scalar, rotations deferred into shifted operands, 4 rounds unrolled | 2.79 | 0.72 | 14.0 |
| NEON + that scalar | 2.69 | 0.66 | 13.3 |
| NEON + scalar, 4 / 24 rounds unrolled | 2.77 / 2.07 | 0.71 / 0.53 | 15.3 / 11.1 |

Why: the A78 runs the hybrid's loop at about 4 instructions a cycle, bound by its two vector pipes (only one shifts),
with the scalar state riding on the idle integer pipes. Deferring the scalar rotations into `EOR`/`BIC`'s shifted
operand (AArch64's "lazy rotation") cuts its instructions by 40%, but needs the rounds unrolled for the rotations to
be constants, and shifted logical ops go to two of the four integer pipes: no gain alone, a loss in the hybrid.
Unrolling removes the loop's register moves but the code (30 KB a permutation) no longer fits the front end: 30%
slower, and +3 s on the prover (u24 20.2–21.4 s, u12 20.5–21.4 s against 17.8–18.6 s, interleaved). A second scalar
state spills. On the in-order A55 every backend is within 10%, the hybrid first, so a per-core choice would gain
nothing. Changing the round's dataflow (parities after χ, x86's row-at-a-time into a second state) did not help either.
