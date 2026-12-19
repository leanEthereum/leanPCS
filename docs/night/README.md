<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The night of 2026-12-19: both benchmarks, cheaper and faster

Branch `night-opt` (local), from `zk-with-basic-WHIR` `4689893f`. Every figure below is measured: medians of 5 runs
interleaved with the baseline on idle hosts ([`final-bench.md`](final-bench.md)), gas from the gas reports.

## Results

| | baseline `4689893f` | `night-opt` |
|---|---|---|
| **Membership** gas (floor) | 37,312 | **35,776** (−4.1%) |
| calldata | 337 B | 313 B |
| prover, h2 (8 P-cores, AVX2 + GFNI + VPCLMULQDQ) | 2.313 s | **2.071 s** (−10.5%) |
| prover, h3 (8 cores, AVX-512) | 1.041 s | 1.066 s (+2.4%) |
| peak memory | 4.34 GiB | **2.39 GiB** (−45%) |
| **Recursion** gas (floor, 128 and 400 signatures) | 67,936 | **50,552** (−25.6%) |
| calldata / claims | 593 B / 7 | 377 B / 6 |
| pipeline, h2, low-memory default / fast | 4.879 s | **4.081 s** (−16%) / 3.683 s (−25%) |
| pipeline, h3, default / fast | 2.289 s | 2.183 s (−5%) / 1.956 s (−15%) |
| resident peak, default / fast | 15.8 GB | **4.04 GB** / 9.7 GB |

Soundness: membership about 126 bits as `Q/ε` (as v5z), zero knowledge at v5z's bound; π2 148.20 bits, the recursion
139.61 (π1-rec4 the limit). leanPCS and the EIP layer are unchanged (single-point claims, 40-byte payloads).

## What changed, and where it is written

**Membership.**
- **v5c** ([`mgas.md`](mgas.md)): the copy slot shifted (`ũ(y)` paired with `ṽ(y+1)`), so the gate reads `Y` and `V`
  through their sum; three revealed values instead of four, bound by one claim on `W` at a conic point. −1,536 gas. The
  family's floor: two prover commitments, three claims (the index claim stays: σ is not succinct, [`mgas.md`](mgas.md),
  [`ideas.md`](ideas.md)).
- **Pruned masks** ([`mmask.md`](mmask.md)): masks only where the zero-knowledge constructions need them (`W` 42 of 64
  lanes, `T` 35), −5 to −7% on AVX2, same format; `T`'s Merkle hiding argued from the second sponge block.
- **Prover** ([`mprov.md`](mprov.md), [`mtsplit.md`](mtsplit.md), [`mmem2.md`](mmem2.md)): AVX2 lane collapse and
  transposes, the index without `E_0..E_2`, trimmed Merkle trees, `T` committed in two parts, `crates/prover_alloc`.
- Dead ends: `T` at 2^27 ([`mtsplit.md`](mtsplit.md)), XOR nets in the copy argument at 2^21 rows
  ([`mxor.md`](mxor.md)).

- **The EIP draft's proof frame** ([`eipfaithful.md`](eipfaithful.md)): v5d, v5c as the PIOP contract of a leanPCS
  proof frame (input the resolved claim and the transcript, `pcs_statement` returned, pure context): 28,936 gas
  (374 B of frame data).

**Recursion (π1 unchanged).**
- **D8t** ([`rd8t.md`](rd8t.md)): π2's Keccak-f in rows of 8 (Θ rows = θ columns, Χ rows = χ rows), 8 fold values
  instead of 16, same 2^24 positions: −12.3K gas.
- **π2v7, LC-VP** ([`rlcvp.md`](rlcvp.md)): the linear copy argument with virtual pushes; no `P`, one claim on `Q`:
  −3.6K gas and −0.5 to −1 s of prover.
- **π2v8** ([`rgas2.md`](rgas2.md)): a constant-free circuit, no setup constant `κ`: −1.5K gas.
- **Prover** ([`rprov.md`](rprov.md), [`rtime.md`](rtime.md), [`rmem2.md`](rmem2.md)): Flock on AVX2 + GFNI, Flock's
  `A z`, `B z` derived, a low-memory mode (trimmed trees, `Q` in parts, sub-cosets, the arena).
- Not taken: π2v6 (one claim on `Q` at 2^29 words: −5.1K gas for +20% prover, [`rgas.md`](rgas.md)); rows of 4
  (−6K gas, about 2× π2's prover: the user's call).

**Contracts.** The frame scan (−64 gas) was tried and **reverted** ([`fscan.md`](fscan.md)): it allowed only one proof
a transaction. The frame-index byte is back, and both contracts now check the frame's exact length (open since before
the night).

**The list hash** (after the night, the user's change; [`listhash.md`](listhash.md); the EIP draft not yet updated):
a frame of PCS claims carries one payload, `K320` of its claims' encodings concatenated, and the PCS gas is a flat
5,000 a transaction. Membership 35,776 → **27,656** gas (one 41-byte frame); the recursion 50,552 → **34,376** at 128
and 400 signatures (π2v9: π1's three claims hashed in π2's circuit as one list, read from frame `i`; π2's three
checked as the list of frame `i + 1`); the pipeline's time unchanged (h2, 3.883 s against 3.889 s).

**Reviews.** Every protocol change was reviewed adversarially by an agent that did not write it (v5c, the masks, D8t,
π2v7, π2v8, the contracts, the provers' unsafe code and SIMD, the trimmed trees' concurrency); their attack tests are
committed; no critical finding remained.

**One WHIR prover** (after the night, the user's decision; [`nowhir.md`](nowhir.md)): every commitment and opening by
leanVM's `lean_pcs_prover` (leanVM `10a632c8`), `crates/whir` removed (net −10,944 lines of Rust); the same proofs.
Membership +3.4% on h2 (2.148 s), +1.1% on h3, 2.42 GiB; the pipeline +0.7% on h2, −1.5% on h3, 3.98 GB.

## The Lean

On the previous PCS's model, as the rest of `formal/` (the leanPCS port is a separate job); details in AGENTS.md,
"What is proved", and [`../../formal/README.md`](../../formal/README.md). Sorry-free, standard axioms only.

- **Membership v5c, end to end**: knowledge soundness (`V5z.End.knowledgeSoundness`, the conic claim, the pole
  condition on v5c's circuit), completeness (`2^-143`, the honest cells' equality with the circuit's not proved),
  zero knowledge (`(X, C, S)` uniform in one stage), contract = verifier (`Evm5`). **Not covered: the pruned masks**
  (the Lean keeps v5z's full masks). To have the deployed prover covered, either prove the restricted Theorems 1', 5'
  and `T`'s second-block Merkle hybrid ([`mmask.md`](mmask.md)), or go back to the full masks (about +5–7% on AVX2).
- **π2v8**: D8t's Keccak-f gadget and sponge proved from the compiled gates (byte-equal to the Rust's sponge
  circuit), the compiler generic in the row width; π2v8's PIOP and the recursion's end theorem at rows of 8
  (`recKnowledgeSoundnessReduction_end_fs83'`, `≤ 2^-64` at `2^64` queries), **conditional on the compiled circuit's
  facts and tables**: discharging them needs the Lean compiler's fused bit+XOR units and five-limb `K320` ports.

## Ideas notes

[`ideas.md`](ideas.md) and [`fable-ideas.md`](fable-ideas.md): the first-principles redesigns and their cost model
([`ideas/gas_model.py`](ideas/gas_model.py)), including what was not built (membership on π2's machine: about 2× faster
prover for +12–16% gas; a third proof layer).
