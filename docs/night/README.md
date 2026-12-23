<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The night of 2026-12-19 and after: design records

One note a run, each with its measurements, its soundness (for membership, zero-knowledge) argument as `Q/ε`, and
its dead ends. They record what was done at the time. The current figures are in
[`../../AGENTS.md`](../../AGENTS.md), "Numbers", and superseded ones in [`../HISTORY.md`](../HISTORY.md). The night
ran on branch `night-opt`, from `zk-with-basic-WHIR` `4689893f`.

## The night's results

Measured on 2026-12-19, in the frame-of-claims model of the time: medians of 5 runs interleaved with the baseline
on idle hosts ([`final-bench.md`](final-bench.md)), gas from the gas reports. The model and the WHIR prover changed
after the night (below), so today's figures differ.

| | baseline `4689893f` | `night-opt` |
|---|---|---|
| **Membership** gas (floor) | 37,312 | **35,776** (−4.1%) |
| calldata | 337 B | 313 B |
| prover, Core Ultra 7 265 (8 P-cores, AVX2 + GFNI + VPCLMULQDQ) | 2.313 s | **2.071 s** (−10.5%) |
| prover, EPYC 9355P (8 cores, AVX-512) | 1.041 s | 1.066 s (+2.4%) |
| peak memory | 4.34 GiB | **2.39 GiB** (−45%) |
| **Recursion** gas (floor, 128 and 400 signatures) | 67,936 | **50,552** (−25.6%) |
| calldata / claims | 593 B / 7 | 377 B / 6 |
| pipeline, Core Ultra, low-memory default / fast | 4.879 s | **4.081 s** (−16%) / 3.683 s (−25%) |
| pipeline, EPYC, default / fast | 2.289 s | 2.183 s (−5%) / 1.956 s (−15%) |
| resident peak, default / fast | 15.8 GB | **4.04 GB** / 9.7 GB |

Every protocol change was reviewed adversarially by an agent that did not write it; the attack tests are committed.

## The notes

**Current.** The designs deployed today:
- [`eipfaithful.md`](eipfaithful.md): the EIP draft's proof-frame model, membership v5d (386 B, 29,704 gas) and the
  recursion π2v10 (570 B, 41,480 gas), `pcs_statement` of at most 16 claims.
- [`mgas.md`](mgas.md): **v5c**, the membership protocol v5d runs: the copy slot shifted, three revealed row values
  bound by one claim on a conic; why the family has little more to give.
- [`mmask.md`](mmask.md): **the pruned masks** (`W` 42 of 64 lanes, `T` 35), Lemmas 3' and 6' by triangular
  separation.
- [`rd8t.md`](rd8t.md): **D8t**, π2's Keccak-f in rows of 8 (8 fold values instead of 16).
- [`rlcvp.md`](rlcvp.md): **π2v7**, the linear copy argument with virtual pushes (no `P`, one claim on `Q`).
- [`rgas2.md`](rgas2.md): **π2v8**, a constant-free circuit, the setup committing `σ` alone; the inventory and dead
  ends.
- [`s32gas.md`](s32gas.md): **S32**, π2's circuit in rows of 32 (`2^23`), an option (`PI2_ROWS=32`, benchmark 2.b):
  1,146 B and 78,344 gas for the recursion's prover −41% (−45% on a Galaxy S25).
- [`pi1fs.md`](pi1fs.md) (2026-12-23): **π1-rec5**, an option (`PI1_FS=rec5`): the values at `t` carried in the
  room of Flock's Keccak-256 calls, 14 Keccak-f fewer in π1's transcript at 8 signatures (99 → 85), the same stream,
  claims and soundness; π2 stays at `2^24` (D8t) and `2^23` (S32), and why no Fiat–Shamir shape gets there (a
  negative result for the targets); D8t then hashes π1's three claims up to 1,000 signatures.
- [`nowhir.md`](nowhir.md): one WHIR prover: every commitment and opening by leanVM's `lean_pcs_prover`,
  `crates/whir` removed (membership +3.4% on AVX2).

**Provers** (records; the same proofs):
- [`mprov.md`](mprov.md) (membership on AVX2), [`mmem2.md`](mmem2.md) (`crates/prover_alloc`, the membership
  prover's memory), [`mtsplit.md`](mtsplit.md) (why `T` stays `2^28`; the `b` correction on `q`'s values);
- [`rprov.md`](rprov.md) (the recursion on AVX2, the low-memory mode), [`rtime.md`](rtime.md) (π1's and π2's AVX2
  kernels), [`rmem2.md`](rmem2.md) (the pipeline's resident memory), [`pi1speed.md`](pi1speed.md) (copied Keccak-f
  blocks skipped in π1's zerocheck, −13%);
- [`final-bench.md`](final-bench.md): the night's baseline against `night-opt`.
- [`ppipe.md`](ppipe.md) (2026-12-22): the recursion's pipeline at 8 signatures on phones: thermal state, threads on
  big.LITTLE (a big-core default rejected), overlap (rejected), the fast provers on Android with 6 GiB available.

**Superseded or rejected:**
- [`s16.md`](s16.md) (2026-12-23): **S16**, π2's circuit in rows of 16, kept as an option (`PI2_ROWS=16`): 762 B,
  53,768 gas, but `2^24` at 8 signatures, so D8t's prover (dominated until π1's Keccak-f count falls to 79); split
  openings and fewer values at `t` for S32, rejected.
- [`fscan.md`](fscan.md): a frame scan without the index byte, reverted the same night (one proof a transaction, an
  unchecked frame length); the frame of PCS claims itself was then replaced by the proof frame.
- [`listhash.md`](listhash.md): one `K320` payload of the claims' list a frame, π2v9 (377 B, 34,376 gas); replaced by
  the proof frame.
- [`mxor.md`](mxor.md): XOR nets in the copy argument do not fit `2^21` rows (a negative result).
- π2v6 (one claim on `Q` at `2^29` words: −5.1K gas for +20% prover time) is on branch `night-pi2v6`, not merged;
  rows of 4 (−6K gas, about 2× π2's prover) were left as a decision.

**Research** (estimates): [`ideas.md`](ideas.md) and [`fable-ideas.md`](fable-ideas.md), first-principles redesigns
and their cost model ([`ideas/gas_model.py`](ideas/gas_model.py), the gas model of the time); what was not built:
membership on π2's machine (about 2× faster prover for +12–16% gas), a third proof layer.

## The Lean

The night's Lean is on the previous PCS's model, as the rest of `formal/`: AGENTS.md, "What is proved and tested", and
[`../../formal/README.md`](../../formal/README.md). It does not cover the pruned masks (it keeps v5z's full masks),
and its π2v8 end theorem is conditional on facts about the compiled circuit.
