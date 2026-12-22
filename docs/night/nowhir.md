<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `crates/whir` removed: every commitment and opening by `lean_pcs_prover` (`nowhir`, 2026-12-19)

Decision: a membership prover about 5% slower on AVX2 is acceptable for one WHIR prover, leanVM's. So every
commitment and opening of both lines is `lean_pcs_prover`'s (leanVM `lean-pcs-zk-for-free` `10a632c8`), and this
repository's WHIR prover, `crates/whir` (derived from leanVM `c445e3d5`'s `pcs`, 10,710 lines), is deleted. A prover
change only: every proof byte, the calldata and the gas are unchanged.

**Status (2026-12-21).** Current. Since 2026-12-20 leanVM `10a632c8` is vendored in `crates/upstream` (git
dependencies here), and leanPCS has its own WHIR shape (proofs and gas unchanged, openings 11.8% larger, membership
prover 1.068 → 0.936 s on an AMD EPYC 9575F): the figures below predate it.

## What was done

Three commits on `zk-with-basic-WHIR` `7fe83b94` (the main line: membership v5d and π2v10 on proof frames returning
`pcs_statement`, the 32-byte key):

1. **leanVM at `10a632c8`** (from `5544ac75`): `233d9d4b`, a row-major encode that keeps only its message holds at most
   four cosets (L18 of [`../MINIMAL.md`](../MINIMAL.md) §0), and `10a632c8`, the split reads its rows by blocks. No API
   change we meet.
2. **`pcs_claim` on `lean_pcs_prover`**: the port of the local branch `lean-pcs-prover-port2` (`a7af925d`, `71bd52a9`,
   made on `main-speed`), re-applied with the main line's protocol code kept where they met (`pcs_statement`,
   `block_proves`, `PcsClaim::hash`, the list payloads). `lean_pcs::Options` (the lanes' shapes: zero, dense or runs of
   rows; the codeword kept or not; a commitment in parts), `commit_leading_with`, `commit_leading_in_parts`,
   `commit_fresh`, `open` (`open_claim`, borrowed), `open_owned`, `open_parts` (`Committed::into_parts`: `W`'s words
   dropped through the reduction and made again for its opening); `T`'s freed memory returned before `W`'s words are
   made again (`prover_alloc::release`). The trim and codeword knobs of `crates/whir` (`PIPELINE_TRIM`,
   `PIPELINE_LIGERO_MB`, `MEMB_TRIM`, `MEMB_LIGERO_MB`, `TEST_TRIM`) are gone: `lean_pcs_prover` decides.
3. **`crates/whir` removed** (the prepared `lvmsync2-nowhir` `d05dede7`, re-applied): Flock's bit packing
   (`pack.rs`) moved into `crates/leanvm/flock` unchanged; `pcs_claim`'s masked-layout tests read rows and openings
   from leanVM's `pcs` (a dev-dependency, `src/test_whir.rs`); docs.

**Lines**: the three commits change 70 files, +1,181 / −12,190 lines; in `crates/**/*.rs`, +1,085 / −12,029 (net
−10,944).

**Nothing could not be ported.** `crates/prover_alloc` stays: it is the provers' allocator (jemalloc and the
big-buffer arena of the recursion's pipeline; `release()` between `T`'s and `W`'s openings), not `crates/whir`'s.

## The same proofs

Checked on an AVX-512 build. The main line's pins were stale before this change (left from before v5d and π2v10:
`7fe83b94` itself fails them), so they were re-taken from `7fe83b94` and checked equal after the port:

| pin | value |
|---|---|
| membership bench, stream / with openings | `85e92d224768f48d` / `de670f35…` |
| `completeness_on_membership` (the real `2^22` proof) | index root `bed6d5a7…` (unchanged), proof `cee74a85…` |
| `proofs_are_pinned` (toy circuit) | unchanged, passes |
| the pipeline's four prints, low-memory and fast modes | `6d1721f5` / `dd9036d2` / `14de9120` / `4d2e6758` (π1's stream the committed vector `keccak128_rec4`'s) |
| `pi2_real` at 128 signatures (stream, roots, openings, bytecode, gas) | unchanged, passes (41,480 gas); at 400 signatures, passes |
| π1's committed vectors (`evm_vectors`) | pass |

`pcs_claim`'s tests with the ignored ones (the real-coins Lemma 3 and 6 checks, `MASK_COINS_T` / `MASK_COINS_W`), and
`cargo test --release --workspace`, pass.

## Measurements

Binaries built from `git archive` copies of `7fe83b94` (`crates/whir`; its stale pin constants replaced by the
values above, nothing else) and of this branch, the same flags: AVX2 `-C target-cpu=x86-64-v3 -C
target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+aes` (Intel Core Ultra 7 265, its 8 P-cores), AVX-512 the AGENTS.md
flags (8 cores of an AMD EPYC 9355P). `LEANVM_NUM_THREADS=8`, `taskset -c 0-7`, idle,
**5 runs of each, interleaved** (base, new, base, new, …), medians. The membership figure is the bench's "prover
total" (witness .. openings, the index excluded); the pipeline's is its total over 3 warm passes
(`PIPELINE_REPEAT=3`), the run's median; memory is `/usr/bin/time -v`'s max RSS (and the bench's own peak for
membership, which agrees). (The pipeline's check against the committed vector after the timing fails on the
benchmark hosts, where the vector's build path does not exist; the prints were checked separately.)

| | Core Ultra, AVX2: `crates/whir` → `lean_pcs_prover` | EPYC, AVX-512: `crates/whir` → `lean_pcs_prover` |
|---|---|---|
| membership prover | 2.078 → **2.148 s (+3.4%)** (reduction 1.190 → 1.242, openings 0.872 → 0.889) | 1.073 → 1.085 s (+1.1%) (0.597 → 0.628, 0.462 → 0.445) |
| membership peak | 2.39 → **2.42 GiB** | 2.38 → 2.43 GiB |
| pipeline, low memory (default) | 3.888 → 3.915 s (+0.7%) (π1 1.305 → 1.325, its openings 0.496 → 0.496, π2 1.338 → 1.367, π2's openings 0.747 → 0.724) | 2.037 → **2.007 s (−1.5%)** (0.725 → 0.735, 0.268 → 0.246, 0.639 → 0.656, 0.403 → 0.366) |
| its max RSS | 4.10 → **3.98 GB** | 4.10 → **3.97 GB** |
| pipeline, fast (`PIPELINE_FAST=1`) | 3.423 → 3.438 s (+0.4%) | 1.815 → 1.790 s (−1.4%) |
| its max RSS | 11.07 → **9.76 GB** (runs 7.9 to 10.6) | 11.46 → **10.57 GB** (7.9 to 10.6) |

As expected from the port's measurements on `main-speed` (+5.0% and 2.42 GiB on the Core Ultra with L18): membership +3.4% on
AVX2, +1.1% on AVX-512, 0.03 GiB more. The recursion: less memory in both modes (−0.12 GB default, −0.9 to −1.3 GB
fast) and faster on AVX-512 (−1.5%); on AVX2 within 1% (+0.7% default, +0.4% fast: π2's proof 0.03 s slower, its
openings 0.02 s faster), as the port measured on `main-speed` (+1.1% default, −1.1% fast on the Core Ultra; −3.0% and −2.9% on
the EPYC).

Where the membership's AVX2 time goes, as the port measured it ([`../MINIMAL.md`](../MINIMAL.md) §0): about 0.07 s
is the 13 lanes that are zero but a run of `2^12` rows in each period (`T`'s 7 short-masked lanes, `W`'s 6 short
partner lanes), which `lean_pcs_prover` encodes densely (its `Split` takes runs of at most 64 rows), where
`crates/whir`'s compact lanes cost about nothing: **L19** (run-shaped lanes encoded compactly, about 150 lines in
leanVM's encode) would close it.

## Soundness and zero knowledge

Unchanged: the proofs are the same bytes (the pins above), so every soundness and zero-knowledge argument applies as
before. The masked commitments (`W`, `T`) are still opened once each (`Tables` opaque, `open_parts` and `open_owned`
consume the commitment).
