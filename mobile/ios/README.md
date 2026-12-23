# The membership prover on an iPhone

The membership prover's benchmark (`quotient`'s `examples/v5z_bench.rs`, as the C function of
`crates/membership/ios_bench`) run by a hosted XCTest on an iOS device, e.g. on AWS Device Farm.

- `App/`: an empty host app; `Tests/LPQBenchTests.m`: one test that runs three proofs and logs each line of the
  report behind the marker `LPQ-RESULT:` (`NSLog` and stdout). `project.yml` is the XcodeGen spec.
- `ios-bench.yml`: the build, for a macOS GitHub Actions runner. To reproduce: push a copy of this repository to a
  private repository with this file at `.github/workflows/ios-bench.yml`; the run builds
  `cargo rustc --release -p ios_bench --target aarch64-apple-ios` (`-C target-cpu=apple-a15`), generates the project,
  runs `xcodebuild build-for-testing -sdk iphoneos -configuration Release CODE_SIGNING_ALLOWED=NO` and uploads the
  artifact `devicefarm`: `app.ipa` (`Payload/LPQBench.app`) and `tests.zip` (`LPQBenchTests.xctest`), ad-hoc
  signed variants (`-adhoc`), and the app ad-hoc signed with `com.apple.developer.kernel.increased-memory-limit`
  (`-mem`).
- Device Farm: upload `app.ipa` as `IOS_APP` and `tests.zip` as `XCTEST_TEST_PACKAGE`, schedule a run of type
  `XCTEST` on the device (Device Farm re-signs both for its public devices), and read `LPQ-RESULT:` in the job's
  logs.
- On the host, the same benchmark: `REPEAT=3 cargo run --release -p ios_bench --example run` (same digests as
  `v5z_bench`).
- The recursion (`testRecursionS32`, `testRecursionD8t`; skipped without a trace): `leanvm_rec::pipeline`, π2 in
  S32's rows of 32 or D8t's of 8, low memory, on an 8-signature Keccak VM trace
  (`crates/leanvm/univariate/src/prover/dump_keccak`) copied to `traces/xmss8/` (git-ignored; the test bundle carries
  it): one cold proof and three warm, each step's footprint. On the host: `PI2_ROWS=32 REPEAT=3 cargo run --release -p
  ios_bench --example recursion -- <trace dir>` (the prints of `tests/pipeline.rs`).
- The aggregation of the openings (`testAggregation`, first in the run; skipped without statement files):
  `mobile/aggregate`'s `run` in leanVM's low-memory mode on `membership.pcs`, `a.pcs` and `b.pcs`
  ([`mobile/aggregate`](../aggregate/README.md)) copied to `pcs/` (git-ignored), one cold proof and one warm each, the
  footprint after each. `project.yml` copies `traces/xmss8` and `pcs` into the test bundle: the build needs both
  folders (remove an entry to build without it).

**iPhone 13 (iOS 17.6.1, Device Farm, 2026-12-22), 6 threads.** The recursion at 8 signatures, S32: the same four
prints as x86 (`42060b4b`, `6b89896b`, `2b631fb4`, `ead37814`); a warm proof 6.16 and 6.69 s (medians of 3 in two
runs: 5.87, 6.18, 6.16 s; 6.72, 6.64, 6.69 s; the cold one 5.90 and 6.37 s; π2's proof 3.7–4.0 s of it, its
openings 1.3–1.4 s, π1 1.0–1.2 s), the per-circuit setup 2.1–2.4 s apart; **peak footprint 1.53 GiB** of 2.05, in
π2's proof (`Q`'s table and commitment). D8t (π2 at `2^24` positions) was killed during π2's proof: 0.72 GiB after π1,
and S32's proof adds 1.1 GiB at half the positions. Membership in the same runs: 11.07 and 10.93 s, peak 1.91 GiB,
the digests unchanged. Since 2026-12-23 the D8t run keeps π2's big tables in files (`Setup::map_files`,
`docs/night/mem2a.md`): it proves, the prints x86's (`1a98876d`, `170fc185`), **peak footprint 1.13 GiB** (the
per-circuit setup; 0.37 GiB through a proof), but slowly: 58.2 s median warm (44.1–61.8 s), 62.0 s cold, most of it
`q` on the extension coset in its file mapping (30–67 s). Then `q` made and transformed on the heap, copied into its file once: **20.5 s** median warm (19.8–22.1 s), 19.5 s cold.

On iOS, `prover_alloc` is the global allocator: the system allocator for small allocations, each buffer of 8 MiB or
more a mapping of its own; the vendored crates' Apple-silicon tuning applies (`crates/upstream/README.md`).

Memory: iOS kills an app whose physical footprint passes its per-app limit (2.05 GiB on an iPhone 13: 4 GB, iOS
17.6.1). Before 2026-12-22 the prover was killed there during its first reduction (2,098 MB), and on an iPhone 16 Pro
(limit 3.30 GiB) during its openings (4.6 GB). Why the footprint was larger than the resident peak on Linux (2.4 GiB),
measured phase by phase on a GitHub macOS arm64 runner (`examples/v5z_memory`, which reads the footprint on Apple
targets) and on the iPhone 13 (the benchmark logs each phase's footprint and peak):

- Apple's kernels have no shared zero page: a read of an untouched page maps a fresh one, counted. The commitment's
  and the openings' sweeps read all of `T`'s 2 GiB (29 of its 64 lanes zero): now they skip what the lanes' shapes
  say is zero (`pcs`, `crates/upstream/README.md`). `T`'s commitment 2.58 to 2.30 GiB, its opening 4.57 to 3.66.
- `prover_alloc::discard` was Linux-only (the quotient's dead buffers, 0.32 GiB): on Apple targets it maps fresh
  pages over them.
- macOS's `L2_WORDS` (`2^21`-word deep sub-blocks) made the opening's rebuild of `T`'s rows 1.7 GiB: iOS takes x86's
  `2^17` (`T`'s opening 3.66 to 2.25 GiB, and faster).
- `T`'s commitment in four parts on iOS (2.30 to 1.98 GiB, +8% on the reduction).
- The index's tables (the wiring table and its values on the coset, 384 MiB) in read-only file mappings
  (`Index::map_tables`, in the app's temporary directory): clean pages, not counted. The benchmark also drops the
  circuit's wiring after the index and each proof's cells before its openings.
- iOS's allocator kept freed big buffers counted (0.4 GiB after `W`'s commitment on the iPhone, not on macOS): the big
  buffers are now mappings of their own (`prover_alloc`).

- The level-1 commitment in `T`'s opening holds one coset at a time on iOS, not four (0.29 GiB).

The macOS runner undercounts against the phone (by 0.3–0.4 GiB: its allocator recycles freed pages uncounted), so the
phone settles it. **iPhone 13 (iOS 17.6.1, Device Farm, 2026-12-22): three proofs, the same digests as Linux
(`85e92d22…`/`5e58f481…` for the first), prover 11.21 s (median of 3: 11.35, 11.17, 11.46 s), peak footprint
1.91 GiB of the 2.05 GiB limit**, at the level-1 commitment of `T`'s opening (`T`'s commitment 1.80 GiB, `W`'s 1.36).
The entitlement `com.apple.developer.kernel.increased-memory-limit` (the `-mem` app) did not survive Device Farm's
re-signing (same limit).
