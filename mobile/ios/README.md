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

**iPhone 13 (iOS 17.6.1, Device Farm), 6 threads; 2026-12-22 and 23, before the SHAKE256 transcripts.** The recursion at
8 signatures, S32: the same prints as x86; a warm proof about 6.2–6.7 s, the per-circuit setup 2.1–2.4 s apart; **peak
footprint 1.53 GiB** of the 2.05 GiB limit, in π2's proof (`Q`'s table and commitment). D8t keeps π2's big tables in
files (`Setup::map_files`, [`docs/prover.md`](../../docs/prover.md)): **peak footprint 1.13 GiB**, about 20.5 s a warm
proof. Membership: three proofs with the same digests as Linux, prover 11.21 s (median of 3), **peak footprint 1.91
GiB** of the 2.05 GiB limit, at the level-1 commitment of `T`'s opening. The current figures, all phones:
[`docs/mobile/PHONES.md`](../../docs/mobile/PHONES.md).

On iOS, `prover_alloc` is the global allocator: the system allocator for small allocations, each buffer of 8 MiB or
more a mapping of its own; the vendored crates' Apple-silicon tuning applies (`crates/upstream/README.md`).

Memory: iOS kills an app whose physical footprint passes its per-app limit (2.05 GiB on an iPhone 13, 3.30 GiB on an
iPhone 18 Pro). The footprint counts more than Linux's resident set, so the membership prover keeps it down by:

- Apple's kernels have no shared zero page (a read of an untouched page maps a fresh one, counted): the commitment's
  and the openings' sweeps skip what the lanes' shapes say is zero (`pcs`, `crates/upstream/README.md`).
- `prover_alloc::discard` maps fresh pages over the quotient's dead buffers on Apple targets.
- iOS takes x86's `2^17`-word deep sub-blocks (`L2_WORDS`) for the opening's rebuild of `T`'s rows.
- `T`'s commitment in four parts on iOS; the level-1 commitment in `T`'s opening holds one coset at a time.
- The index's tables (the wiring table and its values on the coset, 384 MiB) in read-only file mappings
  (`Index::map_tables`, in the app's temporary directory): clean pages, not counted. The benchmark also drops the
  circuit's wiring after the index and each proof's cells before its openings.
- The big buffers are mappings of their own (`prover_alloc`), so that freed ones are not kept counted.

The entitlement `com.apple.developer.kernel.increased-memory-limit` (the `-mem` app) does not survive Device Farm's
re-signing (same limit).
