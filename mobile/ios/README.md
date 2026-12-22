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

On iOS, `prover_alloc` uses the system allocator (jemalloc is not built), and the vendored crates' Apple-silicon
tuning applies (`crates/upstream/README.md`).

Memory: iOS kills an app whose physical footprint passes its per-app limit, and the prover's footprint on iOS is
larger than its resident peak on Linux (2.4 GiB): on Device Farm (2026-12-22) it was killed at 2,098 MB on an
iPhone 13 (4 GB, iOS 17.6.1) and at 3,072 MB on an iPhone 13 Pro Max (6 GB) during the first reduction, and on an
iPhone 16 Pro (8 GB, iOS 18.3.1, limit 3.30 GiB) during the first openings, after a reduction of 4.56 s at 2.99 GiB.
The entitlement `com.apple.developer.kernel.increased-memory-limit` (the `-mem` app) did not survive Device Farm's
re-signing (same limit).
