<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The provers' allocator, and the membership prover's memory (night run `mmem2`, 2026-12-19)

Two goals: the big-buffer arena of `rmem2` (`rmem2.md` §1.4) made a part of both provers rather than of the
pipeline's test allocator, and the membership (v5z) prover's memory toward 2 GiB. Every change is a prover change:
**the proofs are the same byte for byte** (the membership bench's digest `f3b7ec87d4b5…` on every run below,
`proofs_are_pinned`, the full-size `completeness_on_membership`; the pipeline's pins `6d1721f5 / dd9036d2 / aa63bde2 /
62302112` and π1's stream the committed `keccak128_rec4.txt`), so calldata, gas and every soundness and
zero-knowledge argument are untouched; no Lean change.

After the night's final review the knobs below became constants at their defaults (`T_PARTS` = 2, `W_PARTS` = 1,
the arena mapped late), `prover_alloc` reads no `PROVER_ARENA` (the membership bench reads it itself and calls
`set_arena`), and the bench pins its proof.

**Status (2026-12-21).** A record. The trees' trimming (`whir::merkle::set_trim_levels`, `MEMB_TRIM`,
`MEMB_LIGERO_MB`) and `whir`'s encode in parts were `crates/whir`'s, removed the same night (`nowhir.md`): commitments
in parts are now `lean_pcs::Options`, and `lean_pcs_prover` decides what it keeps. `crates/prover_alloc` stays. The
membership peak after that change: 2.42 GiB (`nowhir.md`).

Base: `night-opt` `81d73a79`.

**Result.** (1) The arena is now `crates/prover_alloc` (`ProverAlloc`, jemalloc + the arena on Linux), the global
allocator of the recursion pipeline and of the membership bench and examples: the pipeline's time and resident peak
unchanged on the Core Ultra 7 265 (4.08 s, 4.04 GB). (2) The membership prover's peak **3.10 → 2.82 GiB** (Core Ultra and EPYC 9355P) by trimmed
Merkle trees, for **+0.9% on AVX2** (Core Ultra: 1.962 → 1.980 s) and +3.4% on AVX-512 (EPYC: 1.019 → 1.053 s). The arena
itself does not lower the membership prover's peak and costs +2.5–3%, so that prover runs `ProverAlloc` with it off
(§2.2). Second pass (§4, §5): the working arena mapped for `W`'s buffer alone, **2.82 → 2.65 GiB at no time**
(Core Ultra 1.986 s, EPYC 1.045 s); `T`'s commitment in two parts reaches **2.47 GiB** for +4% on AVX2 (`V5Z_T_PARTS=2`, off);
jemalloc's `retain:false,narenas:1` moved into `prover_alloc` and back (+2% on the membership prover on AVX-512,
no gain; the pipeline keeps it). Third pass (§4.1): `T` in two parts by default, **2.39 GiB for +2.8% on AVX2**
(+2.3% on AVX-512); with `W` in two parts too (`V5Z_W_PARTS=2`), **2.27 GiB** for +4.1% (+3.2%). 2 GiB was not reached: the
index, the quotient's buffers and `T`'s data at once (§4).

## 1. `crates/prover_alloc` (`310742d0`)

`prover_alloc::ProverAlloc`, the global allocator of the provers' binaries: leanVM's jemalloc (`allocator`, freed
pages kept), and on Linux the allocations of at least `PROVER_ARENA` MiB (default 2; `0` for none; or
`prover_alloc::set_arena`) from one reserved range of address space: first fit from its lowest address, 4 KiB
granules with a cache-line offset in the first page, freed ranges coalesced and kept with their pages (`rmem2.md`
§1.4, the split and best-fit variants dropped: they measured worse). `prover_alloc::release()` returns jemalloc's
freed pages and the arena's free ranges to the system (the membership prover calls it after `W`'s and `T`'s
commitments, where it called `allocator::release()`). The reservation and `MADV_HUGEPAGE` are behind
`cfg(target_os = "linux")`: elsewhere (macOS, any aarch64 non-Linux) there is no arena and jemalloc serves everything,
so the workspace builds there. The arena reads its threshold with `getenv` at the first big allocation (no
allocation inside the allocator); unit test `prover_alloc::tests::big_buffers_round_trip`.

Users: the recursion pipeline (`tests/pipeline.rs`: its `memprof::Counting` now counts on top of `ProverAlloc`; its
own arena and the `PIPELINE_MMAP_BIG` mapping path removed; `PIPELINE_ARENA` still overrides, `PIPELINE_FAST` turns
the arena off), and the membership bench and examples (`benches/membership.rs`, `examples/v5z_bench.rs`,
`examples/v5z_memory.rs`).

## 2. The membership prover: trees trimmed, the arena off (`310742d0`)

`quotient::v5z::prover::set_memory_defaults()` (called by the bench and the examples, before proving): the Merkle
trees' levels below 4 not stored (`whir::merkle::set_trim_levels(4)`, `rmem2.md` §1.1: `W`'s and `T`'s commitments,
built without leaves, keep their levels `4 ..` alone, and the openings climb the blocks they open from the rows they
encode again), and the arena off unless `PROVER_ARENA` is set.

### 2.1 Core Ultra 7 265 (AVX2, 8 P-cores, `taskset -c 0-7`), five interleaved runs

Binaries built with `-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+aes`.

| | prover (runs) | median | reduction / openings | peak (`VmHWM`) |
|---|---|---:|---:|---:|
| base `81d73a79` | 1.979 / 1.958 / 1.953 / 1.962 / 1.971 s | 1.962 s | 1.119 / 0.828 | 3.10 GiB |
| **`310742d0`** (trees trimmed, arena off) | 1.981 / 1.981 / 1.980 / 1.974 / 1.979 s | **1.980 s (+0.9%)** | 1.118 / 0.847 | **2.82–2.83 GiB** |

The cost is the openings' (+19 ms: the opened blocks' rows encoded and hashed again); the reduction is unchanged.

### 2.2 The arena on the membership prover: no gain (measured, Core Ultra, interleaved with the base)

| variant | prover | peak |
|---|---:|---:|
| arena ≥ 2 MiB (the crate's default) | +2.5–3% (reduction +40–60 ms) | 3.11 GiB (base 3.10) |
| arena ≥ 2 MiB, trees trimmed | +2.5–3% | 3.01 GiB (jemalloc with the trees trimmed: 2.82) |
| arena ≥ 64 MiB / ≥ 512 MiB | +3% / +3.5% | 3.10 / 3.29 GiB |
| arena, its free ranges not purged by `release()` | +2% | 3.79 GiB |
| arena, buffers ≥ 8 or 64 MiB on huge-page boundaries (no offset) | +3–5% | 3.10 GiB |
| arena, zeroed allocations left to jemalloc | about +2% (Core Ultra noisy then) | 3.14 GiB |

Why: the membership prover's resident peak is its live set (at `T`'s commitment: the index and circuit 0.8 GiB, the
working buffer `ARENA = 15n'` 0.94 GiB as `T`'s encoding buffer, `T`'s tree in `W`'s freed words, `T`'s own mapping
`FreshWords`), already shaped by hand (one working buffer reused by `W`'s encoding, the quotient and `T`'s encoding;
`release()` after each commitment), so there is no fragmentation for an arena to remove, and first fit places the
buffers worse than jemalloc's size classes (3.01 against 2.82 GiB with the trees trimmed). The time: the reduction's
buffers are all 2 MiB-plus, and every variant tried (threshold, alignment, purge, zeroing) costs 40–60 ms; not found.
So the membership prover runs `ProverAlloc` with the arena off by default; the recursion pipeline keeps it on (its
big buffers come in other sizes each phase, and the arena takes its resident peak from 5.3–6.2 GB to 4.1 GB, `rmem2.md`).

### 2.3 EPYC 9355P (AVX-512, `taskset -c 0-7`), three interleaved runs

Binaries built with `AGENTS.md`'s AVX-512 flags.

| | prover (runs) | reduction / openings | peak |
|---|---|---:|---:|
| base | 1.016 / 1.021 / 1.019 s | 0.583 / 0.425 | 3.10 GiB |
| **`310742d0`** | 1.053 / 1.052 / 1.054 s (**+3.4%**) | 0.578 / 0.464 | **2.82 GiB** |
| `310742d0` with `PROVER_ARENA=2` | 1.080 / 1.085 / 1.078 s (+6%) | 0.605 / 0.464 | 3.01 GiB |

On AVX-512 the openings' blocks encoded again cost relatively more (+40 ms against +19 on AVX2): the trimming is a
time-for-memory knob (`MEMB_TRIM=0` restores the base's time and 3.10 GiB).

### 2.4 Other knobs (Core Ultra, two interleaved runs)

| | prover | peak |
|---|---:|---:|
| trees trimmed at 4 (the default) | 2.011 / 2.020 s | 2.82 GiB |
| trimmed at 6 | 2.062 / 2.071 s | 2.82 GiB (the stored levels are already small at 4) |
| trimmed at 8 | refused: `MerkleBuilder::absorb` asserts that a block holds a stored level's subtree (`2^8` leaves), and some encode absorbs smaller blocks: a clean panic, never a wrong proof | |
| at 4, the openings' codewords from 256 MiB on encoded again (`MEMB_LIGERO_MB=256`) | 2.094 / 2.097 s | 2.82 GiB (the peak is not at the openings) |
| not trimmed (`MEMB_TRIM=0`) | 2.008 / 2.009 s | 3.10 GiB |

(The Core Ultra was busier during these runs than during §2.1: compare within the table.)

## 3. The recursion pipeline on the shared allocator (Core Ultra)

The pipeline (its default low-memory mode, `PIPELINE_REPEAT=3`), base (`rmem2`'s
test-harness arena) against `310742d0` (`prover_alloc`'s), three interleaved runs, medians of the warm passes:

| | total (runs) | resident peak (`VmHWM`, the first pass and its checks) |
|---|---|---:|
| base `81d73a79` | 4.068 / 4.081 / 4.106 s | 4.04–4.05 GB |
| **`310742d0`** | 4.076 / 4.085 / 4.091 s | **4.04–4.05 GB** |

The same time and memory: the arena moved, unchanged in what it does (EPYC, AVX2 build, two passes: warm `VmHWM`
4.07 GB, the arena's written extent 3.82 GB, the pins equal).

## 4. Second pass: the working arena mapped late, `T` in parts (`3019dc9f`)

Profile (`examples/v5z_memory`, EPYC, after §2): the peak 2.82 GiB was at `W`'s commitment and at the end of the
quotient (`b`, `T`'s data written) and `T`'s masks, each about the index (0.64 GiB live, 1.34 resident with the
setup's freed pages), the working arena (`15n'`, 0.94 GiB) and `W`'s or `T`'s words.

- **The arena mapped for `W`'s buffer alone.** `pcs_claim::mapped_words` touched all `15n'` words before `W`'s
  commitment, which uses `8n'` of them; now `mapped_words_reserving(8n', 15n')`, the other `7n'` first touched by the
  quotient after `W`'s words are returned. **2.82 → 2.65 GiB, no time** (Core Ultra: 1.984 → 1.986 s medians of four; EPYC:
  1.049 → 1.045 s, three). On by default (`V5Z_ARENA_EARLY=1` for the old mapping).
- **`T`'s commitment in parts** (`V5Z_T_PARTS=2`, off by default): `whir`'s
  `AdditiveNttF64::encode_two_sweep_compact_in_parts` keeps `T`'s compact (partner) lanes whole and its 28 whole
  lanes' first sweep a `parts`-th of the tiles at a time (layers run toward them, `run_layers_toward`), so the
  encoding buffer is `7n'` + the compact lanes instead of `14n'`; the prover then returns the arena before `T`'s
  masks (it is done with after the quotient's data). The peak moves to the quotient's data (`b`): **2.47 GiB**, for
  **+4% on AVX2** (Core Ultra: 2.064 s, the whole lanes' first sweep twice a replica: +70 ms, above `mprov.md`'s estimate of
  25–35) and +2.6% on AVX-512 (EPYC: 1.075 s). Four parts: +8%, the same peak. A Pareto point, not the default (the
  budget was +3%). Same commitment (test `commitments_in_parts_are_the_commitment` with compact lanes; the bench's
  digest with 1, 2 and 4 parts).

| Core Ultra (AVX2), medians of four | prover | peak |
|---|---:|---:|
| `night-opt` `c8a89d18` (§2) | 1.984 s | 2.82 GiB |
| **`3019dc9f`, the default** | **1.986 s** | **2.65 GiB** |
| `3019dc9f`, `V5Z_T_PARTS=2` | 2.064 s (+4.0%) | 2.47 GiB |
| `3019dc9f`, `V5Z_T_PARTS=4` | 2.13 s (+7.5%) | 2.47 GiB |

With parts the remaining peak is the quotient's data (`b`): the index (0.64 live), the arena (`h`'s and `q`'s
coefficients and a half's values, 0.94 GiB) and `T`'s data words (0.56 GiB) at once. Next: free `q`'s and `h`'s
buffers as `quotient_data` consumes them (it reads them by column), and the index's retained setup pages (0.7 GiB
resident above the live index: `release()` after `Index::new` helps only if the later phases do not refill them).

### 4.1 Third pass: `T` in two parts by default, `W` in parts as an option

- **The arena's dead words discarded rather than the arena dropped** (`prover_alloc::discard`, `MADV_DONTNEED` on the
  whole pages of a slice; Linux): before the quotient's data, the temps `quotient_data` does not read (`5n'`); after
  it, all but the first `8n'`, which then serve `T`'s encoding buffer in place, their pages kept (dropping the arena
  and mapping a fresh buffer faulted `7n'` again). With `T` in two parts the peak at `b` is 2.22 GiB, at `T`'s
  commitment 2.27, and `W`'s commitment (2.39) is the peak.
- **`W` in parts** (`V5Z_W_PARTS=2`, `pcs_claim::lean_pcs::commit_in_parts`; the arena mapped for `8n'/parts`): **2.27
  GiB** with `T` in two parts.
- **`T` in two parts is the default** (`V5Z_T_PARTS`, default 2; `1` for the previous behaviour).

| Core Ultra (AVX2), four interleaved | prover (runs) | median | peak |
|---|---|---:|---:|
| `3019dc9f` (the arena mapped late, `T` whole) | 1.986 / 2.009 / 2.019 / 2.008 s | 2.008 s | 2.65 GiB |
| `T` whole (`V5Z_T_PARTS=1`) | 1.991 / 2.008 / 2.011 / 2.013 s | 2.010 s | 2.65 GiB |
| `W` in two parts alone | 2.017 / 2.023 / 2.028 / 2.041 s | 2.026 s (+0.9%) | 2.65 GiB |
| **`T` in two parts (the default)** | 2.059 / 2.071 / 2.076 / 2.054 s | **2.065 s (+2.8%)** | **2.39 GiB** |
| `T` and `W` in two parts | 2.082 / 2.090 / 2.093 / 2.090 s | 2.090 s (+4.1%) | **2.27 GiB** |

(The Core Ultra was busier in this session than in §2.1's: `3019dc9f` 2.008 s here against 1.986 s there; the percentages are
against `3019dc9f` in the same session.)

| EPYC (AVX-512), three interleaved | median | peak |
|---|---:|---:|
| `3019dc9f` | 1.046 s | 2.65 GiB |
| `T` whole | 1.050 s | 2.64 GiB |
| **`T` in two parts (the default)** | **1.070 s (+2.3%)** | **2.38 GiB** |
| `T` and `W` in two parts | 1.079 s (+3.2%) | 2.26 GiB |

The parts' cost is the whole lanes' first sweep once more a replica (a read of `T`'s 28 dense lanes, 0.9 GiB, and the
top layer's butterflies again). Proofs unchanged: the bench's digest `f3b7ec87d4b5…` in every run,
`proofs_are_pinned`, `completeness_on_membership`, `commitments_in_parts_are_the_commitment`.

What remains at 2.27 GiB: the index (0.64 GiB live, 1.34 resident: the setup's freed pages are refilled by the
prover's, a `release()` after `Index::new` measured no lower peak), and at `T`'s commitment `T`'s words (0.78 GiB
resident) with its `7n'` buffer. Toward 2 GiB: σ on the coset per proof (−256 MiB live in the index, +32 ms measured
by `mtsplit.md`), or `T` in four parts (−0.22 GiB at `T`'s commitment, but `b` and `W` then bound it, +8%).

The recursion pipeline after these changes (`whir`'s `commit_tree_skipping_into_parts` now tries compact lanes in
parts first, which π2's `Q` reaches in `Memory::Low`): Core Ultra, three interleaved runs against `night-opt` `c8a89d18`:
4.070 / 4.082 / 4.098 s against 4.062 / 4.082 / 4.090 s, resident 4.04 GB both; its pins and π1's committed vector
checked on the EPYC.

## 5. jemalloc's `retain:false,narenas:1` in `prover_alloc`: tried, kept in the pipeline only

Moved into `prover_alloc` (`bb436ce5`; Linux, `#[used]` and referenced from `ProverAlloc::alloc` so that its object
is linked: `nm` shows it defined in both binaries) so that both provers ran it, then moved back (the next commit):

| | without (`3019dc9f`) | with it in `prover_alloc` |
|---|---:|---:|
| membership, Core Ultra (AVX2), four interleaved | 1.993 / 2.009 / 2.010 / 2.008 s, 2.64–2.65 GiB | 2.001 / 2.006 / 2.013 / 2.019 s, 2.63 GiB |
| membership, EPYC (AVX-512), three interleaved | 1.043 / 1.049 / 1.049 s, 2.64 GiB | **1.069 / 1.067 / 1.076 s (+2%)**, 2.63 GiB |
| recursion pipeline, Core Ultra, three interleaved | 4.081 / 4.104 / 4.073 s, 4.04 GB | 4.090 / 4.037 / 4.039 s, 4.04–4.05 GB |

On the membership prover one jemalloc arena for all threads costs 2% on AVX-512 (its small allocations contend) and
saves nothing (its big buffers are few and reused by hand); the pipeline needs it (π2's thread reusing π1's freed
memory, `rprov.md`) and is neutral to where it lives. So it stays in the pipeline's binary
(`tests/pipeline.rs`, `MALLOC_CONF_LAST`), and `prover_alloc` keeps leanVM's configuration.

## 6. What was not done, and what would go further

- **`T`'s first sweep in halves** (`mprov.md` option 3), **`σ` on the coset per proof** (measured +32 ms for
  −256 MiB, `mtsplit.md` §4, rejected), **a compact index**: not attempted in this run's time. With the trees trimmed
  the peak (2.82 GiB) is still at `T`'s commitment: the index and circuit (0.8 GiB live), the working buffer (0.94 GiB,
  14n' of it `T`'s encoding buffer) and `T`'s words. `T`'s first sweep in halves would take the encoding buffer to 7n'
  (−0.44 GiB, an estimated +25–35 ms on the Core Ultra's bandwidth): about 2.4 GiB. Below that, the index's `sigma_on` (256 MiB)
  and the wiring table's tree, then `T`'s opening (its level-0 rows' tiles, 0.29 GiB) become the peak.
- **The arena's time on the membership prover** (§2.2): a profile (`perf` on the reduction's spans, jemalloc against
  the arena) would say which buffers are slower from the arena; not done.

## 7. iOS (2026-12-22)

The iPhone 13's limit (2.05 GiB of physical footprint) killed the prover: Apple's kernels map a fresh page for a read
of an untouched one, so the sweeps of `T`'s zero lanes counted 0.9 GiB more than Linux's resident set, and more on
top. The fixes, every proof the same (digests `85e92d224768f48d`, `5e58f481638722bd`): the openings' sweeps skip what
the lanes' shapes say is zero (all targets; `crates/upstream/README.md`), `discard` on Apple targets, iOS's own
`L2_WORDS`, `T` in four parts and big buffers as their own mappings on iOS, and the index's tables in file mappings
(`Index::map_tables`, the iOS benchmark only). The iPhone 13 then proves (11.2 s, peak footprint 1.91 GiB); phase by
phase: [`mobile/ios/README.md`](../../mobile/ios/README.md).

