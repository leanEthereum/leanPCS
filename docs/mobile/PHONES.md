# The provers on phones

Time to make what a benchmark needs on chain, on the phone: **its proof plus the aggregation of its leanPCS openings
into one leanVM proof** (leanVM's aggregation; `mobile/aggregate`, one
node). AWS Device Farm; every proof byte-identical to x86's, every opening accepted and every statement equal to
leanVM's. Medians of 2 rounds (the 4 GB phones: one; an iPhone round is the median of 3 warm proofs), the best build
(SHA3 where the phone has it), 8 threads (the iPhones: 6). The Pixel 10 and the Pixel 8a measured on 2026-12-28, with
leanPCS's level 0 in the unique-decoding regime (the openings about 10% larger than before), and the iPhone 18 Pro;
the other phones on
2026-12-24 and 25, with level 0 at the Johnson radius and before the SHAKE256 protocol (`h40` and the transcripts as
SHAKE256): Device Farm no longer offers the Galaxys nor the Pixel 3a, and the iPhones' app is built on a macOS
runner ([`mobile/ios`](../../mobile/ios/README.md)). The aggregation in each figure below is that of the guest
vendored then (leanVM `6a633f64`'s). The second table below has the three Pixels that ran leanVM's guest at the pin in
`Cargo.toml`.

| Benchmark | What it proves | In the transaction (calldata) | Gas (the proof frame's; without the 21,000 base and the per-frame costs) |
|---|---|---|---|
| **Membership** | a value is a leaf of a SHAKE256-320 Merkle tree of depth 32, without revealing which | 314 B | 25,096 |
| **Recursion, Slow-Prover/Low-Gas** | 8 leanXMSS signatures verified by leanVM (recursion), π2 in D8t's rows of 8 | 522 B | 38,408 |
| **Recursion, Fast-Prover/High-Gas** | the same, π2 in S32's rows of 32 with the block fold | 786 B | 58,987 |

Fast-Prover/High-Gas is the block fold (`docs/recursion.md` §6: six claims, as Slow-Prover/Low-Gas).

What the transaction carries is the proof frame: the claim, the 40-byte statement and the PIOP's transcript. The
openings are not sent: the leanVM proof that aggregates them (340–355 KB) goes to the block.

| Phone | Released | RAM | Membership | Recursion, Slow-Prover/Low-Gas | Recursion, Fast-Prover/High-Gas |
|---|---|---|---|---|---|
| Galaxy S25 | 2025 | 12 GB | 5.6 s | 6.3 s | 4.5 s |
| iPhone 18 Pro | 2026 | 12 GB | 5.7 s | 7.2 s | 5.3 s |
| Pixel 10 | 2025 | 12 GB | 9.0 s | 10.0 s | 7.7 s |
| Pixel 8a | 2024 | 8 GB | 12.9 s | 17.3 s | 13.1 s |
| Galaxy A56 | 2025 | 8 GB | 16.8 s | 21.2 s | 14.1 s |
| Galaxy S21 | 2021 | 8 GB | 19.1 s | 22.5 s | 17.1 s |
| iPhone 13 | 2021 | 4 GB | 14.4 s | 30.0 s | 13.2 s |
| Pixel 3a | 2019 | 4 GB | 50.9 s | 88.3 s | 46.6 s |
| Galaxy A15 5G | 2023 | 4 GB | 62.0 s | 105.2 s | 46.3 s |

The aggregation (membership, Slow-Prover/Low-Gas and Fast-Prover/High-Gas: 3 / 6 / 6 openings, every figure below in
this order) runs in its `full` mode (the default) on the Androids of 8 GB or more (peak 2.2 / 4.2 / 4.2 GB): S25 1.0 /
2.1 / 2.1 s, Pixel 10 1.7 / 3.3 / 3.3 s, Pixel 8a 2.8 / 5.6 / 6.1 s, A56 2.9 / 5.5 / 5.5 s, S21 3.5 / 6.9 / 7.4 s. On
the iPhones (iOS's per-app limit: 3.30 GiB on the iPhone 18 Pro, 2.05 GiB on the iPhone 13) and the 4 GB Androids it
runs in the `low` mode (`--memory low`, [`mobile/aggregate`](../../mobile/aggregate/README.md); the same proof, peak
0.85 / 1.5 / 1.5 GB, 1.1 / 1.9 / 1.9 GB on the iPhone 18 Pro): iPhone 18 Pro 1.3 / 2.6 / 2.6 s, iPhone 13 3.3 / 6.3 /
6.5 s, the Androids 8–10 / 16–20 / 16–20 s (against 3.6 / 7.6–8.0 / 9.7 s and 8–11 / 17–24 / 18–25 s before the
aggregation's speedups and the block fold). The provers peak at 2.4 GiB (membership; 2.0–2.2 GiB on the 4 GB Androids,
the iPhones 1.91–1.98 GiB), 3.2–3.4 GB for Slow-Prover/Low-Gas on the 8 GB Androids (6.4 GB on the S25 and the Pixel 10,
whose 7 GB available take the fast provers; 1.9–2.4 GB on 4 GB phones, its buffers in files; the iPhones 1.49–1.62 GiB)
and 1.7–1.8 GB for Fast-Prover/High-Gas (3.3–3.4 GB on the S25 and the Pixel 10, 1.9–2.0 GB on 4 GB phones; the iPhones
1.46–1.62 GiB). A 4 GB phone runs one step at a time. The S21 ran slower than on 2026-12-23 (its membership proof,
unchanged, 15.5 s against 13.9 s), and the A15's Slow-Prover/Low-Gas took 88.8 s for the proof with 1.63 GB available
(2.05 GB at Fast-Prover/High-Gas's): Device Farm gives one phone of a model, not the same one, and a 4 GB phone's time
follows what it has free. A Galaxy A14 5G is not in the table: both its runs stalled (Device Farm's 15-minute job limit
ended each), at a load average of 28 with 1.4–1.5 GB available.

With leanVM's guest at the pin in `Cargo.toml` (2027-01-01, the mean of 2 rounds, each the median of 3 warm proofs, 8
threads):

| Phone | Released | RAM | Membership | Recursion, Slow-Prover/Low-Gas | Recursion, Fast-Prover/High-Gas |
|---|---|---|---|---|---|
| Pixel 11 | 2026 | 12 GB | 6.7 s | 6.7 s | 5.1 s |
| Pixel 8a | 2024 | 8 GB | 15.0 s | 17.0 s | 11.7 s |
| Pixel 6 Pro | 2021 | 12 GB | 16.0 s | 17.0 s | 13.5 s |

The Pixel 11 and the Pixel 6 Pro ran the fast provers, and the Pixel 8a ran the low-memory ones. The two rounds of
the Pixel 8a differ by up to 40% for one build (membership 12.5 s and 17.5 s), so its row is not a comparison with the
first table. In one job with both builds, the provers of the vendored build and of this build take the same time on
each of these phones, and the aggregation by leanVM's guest is faster and has a lower peak.

leanVM's own guest at the pinned revision aggregates membership's 3 openings (a proof of 342,048 B) in 0.94 s on a
Pixel 11, 2.45 s on a Pixel 6 Pro and 2.1 to 3.1 s on a Pixel 8a (peak 1.85 GB, against 2.33 GB for the guest
vendored then). The 6 openings of a recursion take 1.72 s on a Pixel 11 and 4.9 s on a Pixel 6 Pro (354,584 B and
354,232 B, peak 3.49 GB against 4.44 GB). On an iPhone 14 in the `low` mode, with upstream `main` at `4747573c`, it
takes 2.515 s for membership and 5.499 s and 5.159 s for the recursions (peak footprint 0.73 and 1.24 GiB).

**What bounds the phones.** At 8 signatures π2 is most of the recursion's time (its circuit is `2^24` positions in
D8t, `2^23` in S32, whatever π1's size): `Q`'s commitment and opening lead, then `q` on the extension coset. The
encode and the trees' SHAKE256 dominate the profiles (NEON reductions by table lookup, a NEON + scalar Keccak hybrid
without SHA3, SHA3's `BCAX` with it). The phones throttle within one configuration (the S21 from 37 °C to 66 °C in
80 s): compare interleaved runs only. On Android the pipeline runs the fast provers when 6 GiB are available, the
low-memory ones otherwise, and puts π2's tables in files below 3 GiB available (`PIPELINE_FILES`;
[`../prover.md`](../prover.md)).

## Reproduce

Android, on a Linux x86-64 host with the Rust target `aarch64-linux-android` and the Android NDK r27c:

```sh
NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh                    # -> v5z_base
CPU=cortex-a78 OUT=v5z_a78 NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh
CPU=cortex-a78 FEAT=+sha3 OUT=v5z_sha3 NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh   # SHA3 phones
# a phone over USB:
adb push v5z_base mobile/android/phone_job.sh /data/local/tmp/
adb shell 'cd /data/local/tmp && chmod +x v5z_base && sh phone_job.sh'
# or AWS Device Farm (free trial minutes; the script refuses below 100 left):
APP=any.apk sh mobile/android/devicefarm.sh DEVICE_ARN out/a15 v5z_base
BINS="v5z_base v5z_a78 v5z_a78 v5z_base" APP=any.apk sh mobile/android/devicefarm.sh DEVICE_ARN out/s21 v5z_base v5z_a78
```

leanVM by recursion: the trace (leanVM `9d50c92a3`, patched as `bench.sh` does), the pipeline, a run:

```sh
git init -q lv && git -C lv fetch -q --depth 1 https://github.com/leanEthereum/leanVM \
  9d50c92a34aabb4df6b0c4502f056e1f07b26bab
mkdir lvt && git -C lv archive FETCH_HEAD | tar -x -C lvt
sh crates/leanvm/univariate/src/prover/dump_keccak/apply.sh lvt
T=$PWD/xmss8; (cd lvt && LEANVM_TRACE_DUMP=$T cargo leanvm aggregate --xmss 8 --log-inv-rate 1)   # 39 MB
BENCH=leanvm CPU=cortex-a78 FEAT=+sha3 OUT=leanvm_sha3 NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh
BENCH=leanvm NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh                             # -> leanvm_base
adb push leanvm_sha3 xmss8/* mobile/android/leanvm_job.sh /data/local/tmp/
adb shell 'cd /data/local/tmp && chmod +x leanvm_sha3 &&
  BIN=leanvm_sha3 CONFIGS="PI2_ROWS=8 PI2_ROWS=32" sh leanvm_job.sh'    # Slow-Prover/Low-Gas, Fast-Prover/High-Gas
APP=any.apk JOB=mobile/android/leanvm_job.sh BIN=leanvm_sha3 CONFIGS="PI2_ROWS=8 PI2_ROWS=32" \
  bash mobile/android/devicefarm.sh DEVICE_ARN out/s25 \
  leanvm_sha3 xmss8/*
# x86, Slow-Prover/Low-Gas; PI2_ROWS=32: Fast-Prover/High-Gas
LEANVM_TRACE=$T LEANVM_NUM_THREADS=8 RUSTFLAGS="-C target-cpu=native" taskset -c 0-7 \
  cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture
```

The openings aggregated by leanVM (one proof that every opening of the benchmarks' statements is valid):
[`mobile/aggregate`](../../mobile/aggregate/README.md) writes each benchmark's statement with its openings, then proves
them in one leanVM node. On a phone: `BENCH=aggregate NDK=... sh mobile/android/build.sh`, then `./aggregate_base
--threads 8 --repeat 1 membership.pcs` (likewise `a.pcs`, `b.pcs`; `--memory low` on 4 GB phones); on the iPhone,
`testAggregation` ([`mobile/ios`](../../mobile/ios/README.md)) with the files in `mobile/ios/pcs/`.

The figures above are warm proofs, with π2's per-circuit setup and the aggregation's setup apart. A
process that proves once pays both (each mostly one thread's work); `mobile/e2e` runs the pipeline and the
aggregation in one process and overlaps them ([`../prover.md`](../prover.md)): `BENCH=e2e NDK=... sh
mobile/android/build.sh`, then `LEANVM_TRACE=. ./e2e_base --once` (`--memory low` on 4 GB phones). Not yet run on a
phone.

The devices (us-west-2): Galaxy S21 `BD033A4151EB4C06BB755BBB0715C3C9`, Pixel 3a `F1C3B0D61013491A8EE2FA19FAA80306`,
Galaxy A15 `9B74AD95597D4BF39827A4EAD83B9F6D`, Galaxy S25 (Android 15)
`69977E819F314BD481F194580E8EFC16`, Galaxy A56 `095A27676116466584F0071460D04960`, Pixel 10 (Android 17)
`B581CB032FB243778741BAE3FFA901D1`, Pixel 8a (Android 17) `A571183F1FF74A798C9C5DA2AEC820D8`; iPhone 13 (iOS 17.6.1)
`8CEAE5F634954F51BBE746628DBE576E`, iPhone 18 Pro (iOS 27.0) `4BB1315200B34E73B4CC6A438BE31D15` (each
`arn:aws:devicefarm:us-west-2::device:` and the id). iOS: [`mobile/ios/README.md`](../../mobile/ios/README.md).
