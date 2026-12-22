<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Night run `mprov`: the membership (v5z) prover on 8 cores of AVX2

Goal: the ZK Merkle membership prover (`crates/membership/quotient`, v5z on leanPCS) faster on 8 cores of AVX2
(an Intel Core Ultra 7 265, Arrow Lake, 8 P-cores, AVX2 + GFNI + 256-bit VPCLMULQDQ, no AVX-512) and in less
memory, AVX-512 (an AMD EPYC 9355P) second. **No protocol change**: every commit keeps the proofs byte for byte (the bench's
`proof digest (with openings)` stays `278e7618f11b…`), so the calldata (337 B), the gas (37,312) and the
soundness and zero-knowledge arguments are untouched; nothing here needs a Lean change.

**Status (2026-12-21).** A record. The commits marked `whir` below were in `crates/whir`, removed the same night
(`nowhir.md`): every commitment and opening is now `lean_pcs_prover`'s, and today's figures are in `AGENTS.md`
"Numbers". `allocator::release` is now `prover_alloc::release`; σ on the coset and `E_0..E_2` were later settled by
`mtsplit.md` §4.

## Result

Medians of five runs interleaved with the base (`night-opt`, `4689893f`), `cargo bench -p quotient --bench
membership`, `LEANVM_NUM_THREADS=8`, `taskset -c 0-7`, 2026-12-19:

| | base | now | |
|---|---:|---:|---:|
| Core Ultra (AVX2, 8 P-cores): prover | 2.319 s | **2.139 s** | **−7.8%** |
| Core Ultra: reduction / openings | 1.218 / 1.086 s | 1.169 / 0.955 s | |
| EPYC (AVX-512, `taskset -c 0-7`): prover | 1.042 s | 1.046 s | +0.4% (noise level) |
| peak memory (both) | 4.34 GiB | **3.89 GiB** | **−10.4%**, below 4 GiB |

The Core Ultra's base varies between sessions (2.28–2.32 s, other builds on the host); the interleaved differences are
stable: −0.12 to −0.18 s.

## Commits

| commit | what | Core Ultra (AVX2) | EPYC (AVX-512) | memory |
|---|---|---|---|---|
| `f0bec6af` | `whir`: the lane collapse (`collapse_lanes`, the first WHIR round's fold of the 64 lanes) vectored on AVX2 + VPCLMULQDQ (`collapse_avx2`, the AVX-512 kernel at half width); its zero-chunk filter on every target | 2.328 → 2.223 s | = | = |
| `86cce683` | `whir`: an owned opening (W's, T's) keeps codewords below 512 MiB only, and the deeper levels take the opening's threshold (they used the global 1 GiB one): T's level-2 codeword (768 MiB) is encoded again at its queries | = (mapping it cost what re-encoding costs) | +5 ms | **4.34 → 4.02 GiB** |
| `eba17861` | `pcs_claim::zero_lanes`: each lane's first 2^16-word run first; only lanes that one leaves open are read further (it read all of T's ~1.1 GiB of zero runs) | −10 ms | = | = |
| `d4c16700` | `quotient`: `Z'/Z_{P'}` (the pins' weight) made per 1024-point block in q's pass (the pins' product, four runs side by side, one inversion a block: `invert_lanes_scaled`) instead of kept in the index (2^24 words) | +11..17 ms | +4 ms | **4.02 → 3.89 GiB** |
| `280dccce` | `whir`: the encodes' tile transpose 4×4 in AVX2 registers (`transpose_4x4`; AVX-512 had `transpose_8x8`, AVX2 stored word by word) | about −25 ms | = | = |
| `203f4110` | `whir::dense_lane_sums`: a task reads one lane's run of 2^16 words in order rather than one 2048-word chunk of all 64 lanes (64 streams a worker) | −10 ms (T's first sumcheck 71.6 → 66.0 ms) | = | = |

Tests: `cargo test --release --workspace` passes with the AVX2 flags (`-C target-cpu=x86-64-v3 -C
target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+aes`) and the AVX-512 flags of `AGENTS.md` (AMD EPYC 9575F, Zen 5); the membership proof
digest is unchanged at full size on both. The `whir` changes reach the recursion prover too: on AVX-512 its paths
are unchanged (the deeper levels' threshold is `min(opening's, 1 GiB)`, which is 1 GiB for every non-owned
opening), on AVX2 it gets the vectored collapse, the transpose and the lane runs.

## Where the time goes on AVX2 (Core Ultra, after the commits)

Span tree, one run (`BENCH_TRACING=1`), Core Ultra vs EPYC:

| phase | Core Ultra (AVX2) | EPYC (AVX-512) | ratio |
|---|---:|---:|---:|
| W (layout, commit `2^26`) | 242 ms | 130 ms | 1.9 |
| h, q, b (the quotient) | 41 + 176 + 47 ms | 17 + 76 + 25 ms | 2.3 |
| T (masks, commit `2^28`) | 637 ms | 289 ms | 2.2 |
| open T | 703 ms | 348 ms | 2.0 |
| — first sumcheck (lane products, collapse) | 66 ms | 17 ms | 3.9 |
| — level-1 commit (2^22 rows × 16, rate 1/16) | 238 ms | 107 ms | 2.2 |
| — level-0 rows encoded again (289 rows) | 136 ms | 84 ms | 1.6 |
| open index, open W | 57 + 190 ms | | |

What bounds it:

- **Keccak-f[1600], ~0.8 s of 2.14 s.** About 96 M permutations a proof (T's codeword 4 GiB at level 0: 42 M,
  its deeper levels 33 M; W 18 M; the index's openings 2 M; grinds about 1 M), fixed by leanPCS (64-word rows,
  SHAKE256-320, the rates). leanVM's AVX2 backend (4 states a YMM register) runs **65.6 ns a permutation a core**
  on the Core Ultra's P-cores (measured on 512-, 384- and 80-byte inputs alike), about 40 cycles a round for four states: at
  the vector ALUs' issue rate. No room left there (below).
- **The additive NTT, ~0.4 s.** The AVX2 butterfly through L1 (`butterfly_lanes_avx2`, one layer a sweep) runs
  0.79 cycles a butterfly on the Core Ultra, as fast as anything tried (below).
- **Memory bandwidth.** The Core Ultra is dual-channel DDR5: the passes over T's 0.9 GiB of dense lanes (the first sweep once
  a replica, the commitment's out-of-domain products, the opening's lane products and collapse, the level-0 rows'
  first sweep: about seven) cost about 18 ms each; the first sumcheck (two passes) is 3.9× the EPYC's for that reason.

## Rejected (measured)

- **A hybrid Keccak, four states in YMM + one in general-purpose registers** (the integer ports are separate from
  the vector ones on Lion Cove): in leanVM's own lane code (`Lane` for `(Avx2, u64)`, WIDTH 5), 74 ns a
  permutation against 65.6 (the scalar state's spills and the second state's loads and stores outweigh the free
  ports); a straight-line microbenchmark gave +7% at best. Two YMM states interleaved: slower too.
- **Register-resident radix-8 butterflies on AVX2** (the AVX-512 `slabs_avx512` shape, 1 or 2 columns): 0.96–1.36
  cycles a butterfly against 0.79 for the existing one-layer sweeps through L1 (the three dependent layers in
  registers are latency-bound with 16 YMM registers); a GFNI reduction (`gf2p8affineqb` byte maps) instead of
  shifts: the same 0.79.
- **The quotient crate's transposed row layers (`own_transposed`) on AVX2**: no gain (2.212 vs 2.215 s).
- **Prefetching the next lane's chunk** in the lane products: −7 ms, superseded by reading lanes in runs.
- **Encoding T's sparse partner lanes' queried rows directly** (a dot product of their `4 · 2^12` nonzero
  coefficients with the novel basis at the row): the re-encode already runs the compact lanes' first sweep on
  their nonzero rows alone, and for the 28 dense lanes the split "`g` whole layers, then the wanted blocks" is at
  its optimum (`g ≈ 8–9` by `g · 2^28 + 18,496 · 2^{23−g}` butterflies); nothing to take.

## Memory: where 3.89 GiB is, and how to go lower

RSS at span boundaries (`MEMTRACE`-style layer in a local copy of the bench, EPYC 9575F, AVX2 build): after the index
1.37 GiB (the circuit and the index: `sigma_on` 256 MiB, `E_0..E_2` 384 MiB, the wiring table 128 MiB and its
tree, the circuit's rows and wirings); W's words +0.5 GiB; the working arena (`ARENA = 15 n'`, 0.94 GiB: W's
encoding buffer, then the quotient's buffers, then T's encoding buffer) +0.94; T's data +0.56, masks +0.17; T's
commitment +0.15 (its tree, in W's freed words): **3.89 GiB at T's commitment**, the peak; T's opening reaches
3.85 (its level-0 rows' first sweep, before T's words are freed). jemalloc runs with `dirty_decay_ms:-1`: freed
memory stays resident and serves later allocations, so the peak is the largest live set plus what it displaced.

Options, measured or estimated (not done tonight):

1. **`sigma_on` per proof** (σ on the coset's halves, 256 MiB in the index): two more columns in q's forward
   transforms (+2n' of temps, so the arena grows by n'): about −190 MiB net for about +20 ms (estimate).
2. **`E_0..E_2` gone** (384 MiB): the `b` correction applied in q's value domain before the inverse transform
   (`b` from `q_{n'} = ⟨λ, q values⟩`, `λ` the inverse transform's row `n'`, 128 MiB in the index; `D_u D_v`
   recomputed in a second pass): about −256 MiB, time about neutral (it drops `quotient_data`'s five-term sums),
   but `λ` needs the transposed transform or a closed form (`L_y(0) ∝ 1/y` on an affine subspace helps for
   coefficient 0 of the top half), and the `2n'` coefficient's fold into coefficient 0 must be kept exact.
3. **T's first sweep in halves** (split at the top layer: each half's layer 0 reads both halves, layers 1..g on
   its own), so T's encoding buffer is 7n' + its compact lanes instead of 14n'; with the quotient's temps (5n')
   released (`MADV_DONTNEED`) once q is made and the arena released before T's masks: the peaks at the quotient
   (~3.3 GiB) and at T's commitment (~3.3 GiB), for one more read of T's dense lanes a replica (about +25–35 ms on
   the Core Ultra's bandwidth, estimate).
4. **Towards 2 GiB**: 1 + 2 + 3, T's encode in place in T's own words (forward first sweep, second sweep and
   hashing, then the inverse first sweep to restore them: no encoding buffer at all, +1 inverse first sweep a
   replica, ~35 ms), and W's words never materialized whole (its masks are ChaCha12 keyed per proof: its rows
   could be streamed into W's encode, as its opening already makes them again). Each piece is local to the prover.

## Protocol-level ideas looked at (not pursued tonight)

- **T at `2^27` instead of `2^28`.** The `a` bit doubles T for its partner lanes (ZK, `ZK_PLAIN_WHIR.md` §5, §9),
  and T's codeword is three quarters of all hashing: halving T would save about 0.4 s on the Core Ultra (~19%) and about 1 GiB.
  Its data (A_0, A_1, B_0: 9 K-columns of `2^23`) does not fit in the 8 slots of `a = 0` at `2^26`, and a third
  fixed claim coordinate would have to be the digit, whose weight `ζ(s)/(1+ζ(s))` depends on `s` (§9.1's "three
  generic constants" instance needs `q`'s digits read apart: one more revealed value that no claim binds). It needs
  a new quotient split or claim structure: a research item (`mtsplit.md`, `mmask.md` §5).
- **W inside T's unused slots** (limb `(1,1)`, `B_1`'s limbs: 7 slots of `2^23` at `a = 0`): one claim and one
  commitment fewer (−3,560 gas, about −0.4 s on the Core Ultra), but `X, C, Y, V` enter the verifier's `rest(s)` non-linearly
  and are bound today by W's own claim at the rank-one points `(c_0, c_23)`; a single claim on T reads `ũ` at `s`
  only (its bit-0 coordinate is `s`'s), so `ũ(s+1)` is unbound and soundness breaks. Not viable as is.

## How it was measured

- Core Ultra: `RUSTFLAGS="-C target-cpu=native"`; bench binaries A/B'ed in interleaved runs, `LEANVM_NUM_THREADS=8 taskset
  -c 0-7` (the P-cores: CPUs 0–7, their own L2, 3.7–3.8 GHz).
- EPYC 9355P: binaries built with `AGENTS.md`'s AVX-512 flags.
- Profiles: `perf record -F 4000..20000` and `perf report --time a%-b%` slices; RSS at span entry and exit by a
  tracing layer in a local, uncommitted copy of the bench.
- Microbenchmarks (scratch, not committed): Keccak lane backends, the AVX2 butterfly variants, `vpclmulqdq`
  throughput (0.40 cycles a YMM product at 3.7 GHz nominal on the Core Ultra).

## Second pass: memory (on v5c, `night-opt` `e928d58e`)

Base: the merged `night-opt` (membership v5c, 313 B; proof digest `131bcb9b…`), 3.89 GiB. RSS at span boundaries
(EPYC 9575F, AVX2 build) located the peaks: T's commitment (index and circuit 1.36 GiB, W's dead words 0.5 GiB kept by the
allocator, the arena 0.94 GiB as T's encoding buffer, T's words 0.73 GiB, T's tree), and T's opening (its level-0
rows' first-sweep tiles, 0.29 GiB, on top of fragmented retained pages).

**Kept** (`4ac156ab`):

- **Trees without their leaf digests** (`whir::merkle::without_leaves`, used by `pcs_claim::lean_pcs::commit_in` and
  `commit_fresh`, whose `release_leaves` drops the leaves right after): each block's leaf digests hashed in scratch
  and climbed from there; the leaf level (T's: 320 MiB) never touched. Same trees above level 0, same proofs.
- **Freed memory returned** (`allocator::release()`, jemalloc runs with `dirty_decay_ms:-1`) after W's commitment
  (W's words) and after T's (the arena): the openings then fault the pages they need rather than land on fragmented
  retained ones.

Peak **3.89 → 3.56 GiB** on both hosts (−8.5%); time Core Ultra (AVX2, 8 P-cores) 2.130 → 2.155 s (+1.2%, medians of four
interleaved runs), EPYC (AVX-512) 1.048 → 1.058 s (+1.0%, three).
Peaks now: T's commitment 3.49 GiB, T's opening 3.38, W's commitment 3.01, the quotient's last phase 2.98.

**Rejected (measured):**

- **T (and W) encoded in place** (`encode_two_sweep_in_place`: the whole lanes' first sweep in the message's own
  words, replica 1's from replica 0's by inverse layers, the message restored by a last inverse sweep; tested
  byte-equal and restoring, patch kept in the night's scratch): T's commitment 614 → 741 ms on the Core Ultra (+127 ms; the
  two inverse sweeps, the extra pass over T's dense lanes, page faults), and the peak only moves to T's opening
  (3.87–3.96 GiB without the purges, 3.49 with them) since T's opening needs about as much as T's commitment
  without its buffer. Not worth +6%.
- **Smaller tiles for the openings' rows encoded again** (a quarter of the encode's): their compact lanes are no
  longer compact at those tiles, and the opening's first sweep took 1 GiB more.
- **One replica a read in the owned openings' lean levels** (`LEAN_BATCH` 1): +25 ms, no lower peak (the peak is not
  at level 1's commitment).
- An mmap-backed arena returned at its drop: the same effect as `allocator::release`, with page faults moved.

**What would go further** (each estimated, not done): σ on the coset per proof (−190 MiB) and `E_0..E_2` gone
(−256 MiB) take the index from 1.36 GiB down, which lowers every peak at once (the quotient's code: `mtsplit.md` §4);
T's first sweep in halves (−0.45 GiB at T's commitment, +1 read of T's dense lanes)
then pays, T's opening (3.38 GiB) becoming the peak; below that, T's opening's tiles and level-1 tree.
