# The openings' recomputation on the S21 (agent `opn`, 2026-12-20)

What `pcs::ntt::openings::Rebuild::run` does in the membership prover (`v5z_bench`), what it costs on the Galaxy
S21, and what was changed. The proofs are the same: `proof digest 85e92d224768f48d`, and the three openings' bytes
too (`v5z_bench` now prints `openings digest de670f35e52f4ddd`, the Keccak-256 of the stream and the openings,
`v5z::verifier::digest`: the proof digest alone does not cover the openings).

## What is rebuilt, and why

Every commitment keeps no codeword (`keep_codewords()` off: `T`'s would be 2.5 GiB, `W`'s 768 MiB, the index's
256 MiB, before their deep layers). Level 0 of each opening then needs the codeword rows of the queried leaf groups
(289 queries, 16 rows a group: the Merkle tree is cut 4 levels up), and `AdditiveNttF64::rows` encodes again the deep
sub-blocks that hold them: `Rebuild::run` re-runs the encode's one gathered pass (every residue of the message, the
group transform pruned to the queried sub-blocks' rows), then `finished_rows` runs the deep layers on those rows only.

| | sub-blocks queried | gathered layers | S21, level-0 open |
|---|---|---|---|
| `T` (`2^28` words, 35 lanes in 40 words) | 281 of 4096 | 11 of 22 | 0.88 to 1.17 s |
| `W` (`2^26`, 42 lanes in 48 words) | 243 of 1024 | 9 of 20 | 0.25 to 0.34 s |
| index (`2^24`, 64 lanes) | 173 of 256 | 7 of 18 | 0.10 to 0.15 s |

(x86, an AMD EPYC 9575F: `T` 44 ms, of which the rebuild 40 ms; `W` 20 ms; the index 17 ms.) The levels past 0 keep the folded
message (`Codeword::Message`, over 64 MiB) and rebuild too: `T`'s level 1 0.2 s on the S21, the rest small.

- **Most of `Rebuild::run` is not the openings**: in the S21 profile about two thirds of its samples are `T`'s
  commitment, which encodes each coset in two parts (`T_PARTS = 2`, `encode_in_parts`) through `Rebuild` (each part
  reads the whole message again and runs the group's first sweep in full). The openings' level-0 rebuilds are about
  1.3 s of 18 to 22 s (6 to 7%).
- **The rebuild is near the minimum of an encode from the message alone**: computing 145 rows of a coset of `2^22`
  rows needs every butterfly of its top 8 layers (a block of more than 145 rows holds a queried row); the rebuild runs
  about 9.2 layer-equivalents of 22, the bound about 9. Only memory removes it (keep the codewords).
- **Memory** (x86 timeline, `MEMLOG` marks): 2.23 GiB at `W`'s commitment, 2.31 at `T`'s, 2.42 during `T`'s
  opening (its level-1 commitment), 1.83 during `W`'s. Keeping `W`'s codeword (768 MiB) would be alive at both peaks:
  3.2 GiB, over the 3.0 GiB budget. Keeping the index's (256 MiB, built once): measured below.

## Tried on the S21 (each against the baseline in the same Device Farm job)

| variant | result |
|---|---|
| depth-first layers (a sweep, then each block of 128 KiB through its later layers) in the rebuild, and in every gathered and deep pass | no change (the group transform is compute bound on the S21, not cache bound) |
| `MADV_HUGEPAGE` on every allocation of 4 MiB or more (Android: no `madvise` in the code, which is Linux-only) | no change: THP is `[always]` on the S21 |
| the index's codeword kept (before its deep layers) | index level-0 open 105 to 30 ms, peak 2.5 to 2.8 GiB: not worth its memory |
| **the padding lanes not transformed** (kept) | below |

## The change: no transform of the padding lanes

A codeword row is padded to whole octets with zero lanes in front (`T`: 35 lanes in 40 words, `W`: 42 in 48), and
the rebuild transformed them: one octet in five (`T`) or six (`W`) had 5 or 6 zero lanes. The octet where the padding
ends is now filled narrow (`Stage::fill_narrow`, only its lanes, `8 w` words a row) and transformed at that width; the
padding's zeros are written to the rebuilt rows. A whole octet of padding would be skipped. 12.5% fewer products in
every `Rebuild::run`: `T`'s and `W`'s openings and `T`'s commitment in parts.

S21 (job `opn5`: base and new four runs each, in the order b n n b b n n b; medians, the runs in parentheses):

| span | base | new |
|---|---|---|
| `T` commit (its two parts through `Rebuild`) | 6.79 s (6.97, 6.78, 6.72, 6.79) | 6.59 s (6.25, 6.49, 6.69, 6.83) |
| `T` level-0 open | 0.97 s (0.93 to 1.03) | 0.86 s (0.85 to 0.97); its `Rebuild` 0.85 to 0.95 s, `Finish` 22 to 27 ms |
| `W` level-0 open | 285 ms (256 to 312) | 257 ms (246 to 312) |
| prover | 18.96 s (18.84 to 19.50) | 18.99 s (17.73 to 19.46) |

About 0.34 s of spans (1.8% of the prover): 0.2 s off `T`'s commitment, 0.11 s off `T`'s opening, 0.03 s off `W`'s,
as the 12.5% predicts; the prover's total is inside its run-to-run noise (job `opn4`, three runs each, agrees).
x86 (the EPYC 9575F, 5 interleaved runs): 1.068 to 1.066 s. Peak memory unchanged (2.5 GiB on the S21, 2.4 on x86).

## What would remove the rest

- Memory: `W`'s codeword with a lower peak elsewhere (`T`'s level-1 commitment holds 4 cosets at once, 384 MiB:
  2 would halve it for a little more reading of its message), or the index's (256 MiB, 0.07 s).
- `T_PARTS = 2` costs `T`'s commitment a second full read of the message and a full first sweep a part (about 12%
  more products than one part); one part needs about 640 MiB more at `T`'s commitment (2.95 GiB on x86). A part could
  instead start from the coset's first layer folded in the fill (`u + t v`, half a layer), not from the whole group.
- `T`'s 7 run-shaped lanes (runs of 4096 rows, period `2^20`) stay in the dense encode (`MAX_SWEPT`); their input is
  8 nonzero rows of a group of 2048.

Files: `crates/upstream/prover/pcs/src/ntt/openings.rs` (`Rebuild::run`; spans `Rebuild`, `Finish`),
`ntt/stage.rs` (`Stage::pad`, `Stage::fill_narrow`), `whir.rs` (spans `Split rows`, `Merkle open`).

**Merged (2026-12-20):** `Stage::fill_narrow` was replaced, at the merge with the encode work, by the encode's
`run_layers_skipping`, which leaves the same padding words out (on aarch64; docs/mobile/encode.md).

## leanPCS's WHIR shape on the S21 (2026-12-22)

leanPCS's own shape (after level 0 the domain shrinks by 4 bits, later levels fold 5; `crates/upstream/README.md`)
against the shape before it, the same mobile code, interleaved in one Device Farm job (b n n b b n n b, 8 threads):

| | before (fold 4, reduction 3) | leanPCS's shape |
|---|---|---|
| prover | 20.29 s (19.72, 19.98, 20.60, 20.88) | **16.82 s** (16.45, 16.80, 16.83, 16.96) |
| openings | 8.32 s (7.86 to 8.80) | 5.06 s (4.86 to 5.40) |
| reduction | 11.97 s (11.67 to 12.27) | 11.68 s (11.56 to 11.76) |

-3.5 s (-17%), all of it the openings; peak memory 2.5 GiB both. The proof is the same (`85e92d224768f48d`) and the
openings are the x86 build's (`openings digest 5e58f481638722bd`), 11.8% larger. This S21 ran the baseline at about
20 s, like job j6's (docs/mobile/encode.md).
