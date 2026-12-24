# The provers on phones

Time to make what a benchmark needs on chain, on the phone: **its proof plus the aggregation of its leanPCS openings
into one leanVM proof** (leanVM `6a633f64`'s aggregation, vendored in `crates/upstream`; `mobile/aggregate`, one
node). AWS Device Farm; every proof byte-identical to x86's, every opening accepted and every statement equal to
leanVM's. Medians of 2 rounds (the 4 GB phones: one), the best build (SHA3 where the phone has it), 8 threads (the
iPhone: 6).

| Benchmark | What it proves | In the transaction (calldata) | Gas |
|---|---|---|---|
| **Membership** | a value is a leaf of a Keccak-256 Merkle tree of depth 32, without revealing which | 386 B | 29,704 |
| **leanVM 2.a** | 8 leanXMSS signatures verified by leanVM (recursion), gas-optimized | 570 B | 41,480 |
| **leanVM 2.b** | the same, prover-optimized | 834 B | 58,376 |

2.b's frame and gas are the block fold's (2026-12-24, `docs/recursion.md` §6: six claims, as 2.a); its phone times below
are the previous 2.b's (the sumcheck fold, 906 B, seven openings to aggregate): re-measuring.

What the transaction carries is the proof frame: the claim, the 40-byte statement and the PIOP's transcript. The
openings are not sent: the leanVM proof that aggregates them (314–332 KB) goes to the block.

| Phone | Released | RAM | Membership | leanVM 2.a | leanVM 2.b |
|---|---|---|---|---|---|
| Galaxy S25 | 2025 | 12 GB | 5.6 s | 6.3 s | **4.8 s** |
| Galaxy A56 | 2025 | 8 GB | 17.0 s | 21.2 s | **14.6 s** |
| Galaxy S21 | 2021 | 8 GB | 17.5 s | 20.7 s | **14.4 s** |
| iPhone 13 | 2021 | 4 GB | 14.5 s | 28.1 s | **16.3 s** |
| Pixel 3a | 2019 | 4 GB | 55.4 s | 89.6 s | **54.2 s** |
| Galaxy A15 5G | 2023 | 4 GB | 59.3 s | 76.7 s | **46.7 s** |
| Galaxy A14 5G | 2023 | 4 GB | 56.8 s | 89.5 s | — |

The aggregation (membership / 2.a / 2.b: 3 / 6 / 7 openings) runs in leanVM's default mode on the phones of 8 GB or
more (peak 2.2 / 4.1 / 4.4 GB): S25 1.0 / 2.1 / 2.2 s, A56 3.1 / 5.5 / 5.9 s, S21 3.6 / 6.0 / 6.4 s. On the 4 GB phones it
runs in this repository's low-memory mode (`--low-memory`, `crates/upstream/README.md`; the same proof, peak 0.85 / 1.5
/ 1.6 GB): iPhone 13 3.6 / 7.6–8.0 / 9.7 s, the Androids 8–11 / 17–24 / 18–25 s. The provers peak at 2.5 GB
(membership; the iPhone 1.91 GiB), 3.4 GB for 2.a (2.0–2.4 GB on 4 GB phones, its buffers in files) and 1.7–1.8 GB for
2.b (the iPhone 1.47 GiB). A 4 GB phone runs one step at a time. The Galaxy A14 5G was not available on Device Farm
for 2.b's run.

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
git init -q lv && git -C lv fetch -q --depth 1 https://github.com/leanEthereum/leanVM 9d50c92a34aabb4df6b0c4502f056e1f07b26bab
mkdir lvt && git -C lv archive FETCH_HEAD | tar -x -C lvt && sh crates/leanvm/univariate/src/prover/dump_keccak/apply.sh lvt
T=$PWD/xmss8; (cd lvt && LEANVM_TRACE_DUMP=$T cargo leanvm aggregate --xmss 8 --log-inv-rate 1)   # 39 MB
BENCH=leanvm CPU=cortex-a78 FEAT=+sha3 OUT=leanvm_sha3 NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh
BENCH=leanvm NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh                             # -> leanvm_base
adb push leanvm_sha3 xmss8/* mobile/android/leanvm_job.sh /data/local/tmp/
adb shell 'cd /data/local/tmp && chmod +x leanvm_sha3 && BIN=leanvm_sha3 CONFIGS="PI2_ROWS=8 PI2_ROWS=32" sh leanvm_job.sh'   # 2.a, 2.b
APP=any.apk JOB=mobile/android/leanvm_job.sh BIN=leanvm_sha3 CONFIGS="PI2_ROWS=8 PI2_ROWS=32" \
  bash mobile/android/devicefarm.sh DEVICE_ARN out/s25 \
  leanvm_sha3 xmss8/*
LEANVM_TRACE=$T LEANVM_NUM_THREADS=8 RUSTFLAGS="-C target-cpu=native" taskset -c 0-7 \
  cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture       # x86, 2.a; PI2_ROWS=32: 2.b
```

The openings aggregated by leanVM (one proof that every opening of the benchmarks' statements is valid):
[`mobile/aggregate`](../../mobile/aggregate/README.md) writes each benchmark's statement with its openings, then proves
them in one leanVM node. On a phone: `BENCH=aggregate NDK=... sh mobile/android/build.sh`, then
`./aggregate_base --threads 8 --repeat 1 membership.pcs` (likewise `a.pcs`, `b.pcs`; `--low-memory` on 4 GB phones); on the iPhone,
`testAggregation` ([`mobile/ios`](../../mobile/ios/README.md)) with the files in `mobile/ios/pcs/`.

The figures above are warm proofs, with π2's per-circuit setup and the aggregation guest's compilation apart. A
process that proves once pays both (each mostly one thread's work); `mobile/e2e` runs the pipeline and the
aggregation in one process and overlaps them ([`../prover.md`](../prover.md)): `BENCH=e2e NDK=... sh
mobile/android/build.sh`, then `LEANVM_TRACE=. ./e2e_base --once` (`--memory low` on 4 GB phones). Not yet run on a
phone.

The devices (us-west-2): Galaxy S21 `BD033A4151EB4C06BB755BBB0715C3C9`, Pixel 3a `F1C3B0D61013491A8EE2FA19FAA80306`,
Galaxy A14 5G `79F9A58D576F4D2AB1A8AAF683201ADB`, Galaxy A15 `9B74AD95597D4BF39827A4EAD83B9F6D`,
Galaxy S25 (Android 15) `69977E819F314BD481F194580E8EFC16`, Galaxy A56
`095A27676116466584F0071460D04960` (each `arn:aws:devicefarm:us-west-2::device:` and the id). iOS:
[`mobile/ios/README.md`](../../mobile/ios/README.md).
