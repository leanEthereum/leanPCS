<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion at 8 signatures on 4 GB phones: π2's tables in files (2026-12-23)

Benchmark 2.a (`crates/leanvm/rec/tests/pipeline.rs`, π2 in D8t's rows of 8 at `2^24` positions, low memory) held
3.4 GB resident: a 4 GB Android (1.2–1.7 GB available) and an iPhone 13 (2.05 GiB an app) cannot run it. The live
peak was π2's proof (3.19 GB): `Q`'s stack (11 slots of `N = 2^24` words, 1.48 GB), `h`, `w`, `W`'s words, the
extension coset's columns, `σ`'s coefficients, the per-circuit setup.

**`Setup::map_files(dir)`** (the pipeline's `Options::files`, the test's `PIPELINE_FILES`; by default in the iOS
benchmark's D8t run and on Android below 3 GiB available): the big tables in files' mappings, which iOS leaves out of an app's footprint and Android can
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
- For a system short of memory (`70a40123`): the allocators' freed pages returned after π1's openings, before `Q`'s
  commitment and before π2's openings (the arena kept them: Android swapped them to zram, and `Q`'s commitment, eight
  sweeps of its 1.2 GB file, thrashed), `h`'s and `q`'s coefficient transforms one column at a time. In a cgroup of
  2.0 GB (file pages counted) on the Core Ultra: 53.9 → 10.1 s a proof (`Q`'s commitment 38 → 1.2 s); at 1.7 GB it
  thrashes again (48 s): `Q`'s commitment needs `Q` resident.

Every proof is the same: the pipeline's prints at 8 signatures (`42060b4b`, `6b89896b`, `1a98876d`, `170fc185`),
`pi2_real`'s pins, and `tests/pi2.rs`'s `low_memory_proves_the_same` (files, `κ` nonzero, a second proof in the files
the first handed back).

| Core Ultra 7 265, 8 threads, 3 warm passes, 3 runs interleaved | time a proof | resident peak (`VmHWM`) | anonymous peak (`RssAnon`, sampled) |
|---|---:|---:|---:|
| 2.a before | 1.970 / 1.972 / 1.976 s | 3.44–3.46 GB | = resident |
| 2.a, the default low memory after | 1.966 / 1.968 / 1.969 s | 3.44–3.46 GB | 3.43–3.45 GB |
| **2.a with files** (ext4, `ee0dc5f6`) | **1.972 / 1.975 / 1.976 s** | 3.59 GB, of which 2.3 GB file pages | **1.30 GB** (live peak 3.19 → 1.21 GB) |
| 2.a with files, `70a40123` | 2.025 / 2.027 s | 3.59 GB | 1.30 GB |
| 2.b (S32) before / after / with files | 1.167–1.171 / 1.167–1.171 / 1.153–1.156 s | 1.86 / 1.86 / 1.90 GB | — / 1.86 / 0.75 GB |

The anonymous peak is now π2's openings (`Q`'s: its fold and weights, the queries' basis, the level-1 encode) over
0.35 GB of per-circuit tables (the adapted circuit, the witness plan, π1's `F`).

Phones (Device Farm, 8 signatures, `ee0dc5f6`, the prints the same as x86's): **Galaxy A14 5G** (3.7 GB, 1.5 GB
available, 6 × A55 + 2 × A76), 8 threads: with files 78.9 s cold, 87.6 / 85.2 s warm (π2's proof 61–69 s), `VmHWM`
2.09 GB, the in-process anonymous peak 0.85 GB but up to 1.1–1.2 GB of it swapped to zram during π2's proof; without
files no proof within 3 minutes (the run killed). **Pixel 3a** (3.7 GB, 1.7 GB available): with files 109 s cold,
104 / 156 s warm, `VmHWM` 1.98 GB, swap up to 1.1 GB. **iPhone 13** (6 threads): D8t passes, footprint peak
**1.13 GiB** (the per-circuit setup; 1.04 GiB in a proof) of 2.05, 66.7 s cold, 62.2 s median warm, 67 s of a
proof in `q` on the extension coset (its file mapping's sweeps; S32 in the same run: 6.6 s, 1.46 GiB); with
`70a40123`: 62.0 s cold, 61.8 / 58.2 / 44.1 s warm (`q` 30 s), the same footprint.

Left: the phones prove 2.a but spill (the file pages swept by `q`'s transforms and `Q`'s commitment are more than
they keep). On iOS the footprint has room for `q`'s 6N words on the heap (0.8 GB, the file written once after), which
would likely remove most of the 30–67 s; on the 4 GB Androids, a smaller working set (`Q`'s commitment sweeping its
file eight times in four parts, `h` dropped rather than kept) or fewer sweeps.
