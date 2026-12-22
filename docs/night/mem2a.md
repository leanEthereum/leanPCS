<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion at 8 signatures on 4 GB phones: π2's tables in files (2026-12-23)

Benchmark 2.a (`crates/leanvm/rec/tests/pipeline.rs`, π2 in D8t's rows of 8 at `2^24` positions, low memory) held
3.4 GB resident: a 4 GB Android (1.2–1.7 GB available) and an iPhone 13 (2.05 GiB an app) cannot run it. The live
peak was π2's proof (3.19 GB): `Q`'s stack (11 slots of `N = 2^24` words, 1.48 GB), `h`, `w`, `W`'s words, the
extension coset's columns, `σ`'s coefficients, the per-circuit setup.

**`Setup::map_files(dir)`** (the pipeline's `Options::files`, the test's `PIPELINE_FILES`; on by default in the iOS
benchmark's D8t run): the big tables in files' mappings, which iOS leaves out of an app's footprint and Android can
write back and drop under pressure (`pcs_claim::FileWords`, read-only; `pcs_claim::SharedWords`, shared and
writable, the file unlinked once mapped).

- Per circuit: `σ` on `V`, the setup's words (read-only files), `σ` on the extension coset made once (a shared file;
  `Memory::Low` made it again each proof).
- Per proof: `W`'s words, `h`'s three limbs and `Q`'s eleven held slots in shared files, kept for the next proof
  (pages written again, not faulted again: fresh files each proof cost 0.2–1.3 s on ext4). `Q`'s `G` slots are never
  written (holes) and told zero to the commitment (`LaneShape::Zero`). Committed from the mapping
  (`pcs_claim::lean_pcs::commit_leading_lent`, `lean_pcs_prover::commit_leading_lent`), opened with the words lent
  (`Oracle::open`).
- `Q` committed in four parts (two otherwise), the openings' deeper commitments one coset at a time
  (`pcs_claim::lean_pcs::hold_one_coset`, iOS's), the witness freed once `h` is made (`prove_owned`), `κ` not read
  when zero; the test returns the setup's freed pages (`prover_alloc::release`).

Every proof is the same: the pipeline's prints at 8 signatures (`42060b4b`, `6b89896b`, `1a98876d`, `170fc185`),
`pi2_real`'s pins, and `tests/pi2.rs`'s `low_memory_proves_the_same` (files, `κ` nonzero, a second proof in the files
the first handed back).

| Core Ultra 7 265, 8 threads, 3 warm passes, 3 runs interleaved | time a proof | resident peak (`VmHWM`) | anonymous peak (`RssAnon`, sampled) |
|---|---:|---:|---:|
| 2.a before | 1.970 / 1.972 / 1.976 s | 3.44–3.46 GB | = resident |
| 2.a, the default low memory after | 1.966 / 1.968 / 1.969 s | 3.44–3.46 GB | 3.43–3.45 GB |
| **2.a with files** (ext4) | **1.972 / 1.975 / 1.976 s** | 3.59 GB, of which 2.3 GB file pages | **1.30 GB** (live peak 3.19 → 1.21 GB) |
| 2.b (S32) before / after / with files | 1.167–1.171 / 1.167–1.171 / 1.153–1.156 s | 1.86 / 1.86 / 1.90 GB | — / 1.86 / 0.75 GB |

The anonymous peak is now π2's openings (`Q`'s: its fold and weights, the queries' basis, the level-1 encode) over
0.35 GB of per-circuit tables (the adapted circuit, the witness plan, π1's `F`).
