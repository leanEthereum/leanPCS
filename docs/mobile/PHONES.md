# The provers on phones

## Membership

Time of one membership proof (v5d, 8 threads), AWS Device Farm, 2026-12-22, commit `4219dc9d` (the iPhone:
`23a63880`, 6 threads). Median of 3 runs, best build. x86 reference: 0.94 s (AMD EPYC 9575F).

| Phone | Released | RAM | Prover |
|---|---|---|---|
| Galaxy S25 | 2025 | 12 GB | **5.0 s** |
| iPhone 13 | 2021 | 4 GB | **11.2 s** |
| Galaxy A56 | 2025 | 8 GB | **14.1 s** |
| Galaxy S21 | 2021 | 8 GB | **15.7 s** |
| Pixel 3a | 2019 | 4 GB | **39.6 s** |
| Galaxy A14 5G | 2023 | 4 GB | **41.6 s** |
| Galaxy A15 5G | 2023 | 4 GB | **57.6 s** |

The prover peaks at 2.5 GiB on Android, 1.91 GiB on the iPhone 13 (iOS allows an app 2.05 GiB; `mobile/ios`). The
4 GB Androids run one proof (the A14 stalls on a second in a row).

## leanVM by recursion (8 signatures)

Time of one proof from leanVM's execution trace of 8 leanXMSS signatures to π2's proof and openings (π1-rec4 and its
openings, π2 and its openings: `crates/leanvm/rec/tests/pipeline.rs`, low memory, 8 threads), AWS Device Farm,
2026-12-22, commit `dc0a1200`. Median of 3 passes. x86 reference: 2.59 s (Intel Xeon 6787P). Every phone's
proofs are byte-equal to x86's.

| Phone | Prover |
|---|---|
| Galaxy S25 | **5.4 s** |
| Galaxy A56 | **15.9 s** |
| Galaxy S21 | **16.2 s** |

The pipeline peaks at 3.5 GB on the phones as on x86 (π2's proof: 3.2 GB live); the A56 and S21 swap about 1 GB of
it. Builds: `leanvm_sha3` on the S25 and A56, `leanvm_base` on the S21 (no SHA3).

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
adb shell 'cd /data/local/tmp && chmod +x leanvm_sha3 && BIN=leanvm_sha3 sh leanvm_job.sh'
APP=any.apk JOB=mobile/android/leanvm_job.sh BIN=leanvm_sha3 bash mobile/android/devicefarm.sh DEVICE_ARN out/s25 \
  leanvm_sha3 xmss8/*
LEANVM_TRACE=$T LEANVM_NUM_THREADS=8 RUSTFLAGS="-C target-cpu=native" taskset -c 0-7 \
  cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture                     # x86
```

The devices (us-west-2): Galaxy S21 `BD033A4151EB4C06BB755BBB0715C3C9`, Pixel 3a `F1C3B0D61013491A8EE2FA19FAA80306`,
Galaxy A14 5G `79F9A58D576F4D2AB1A8AAF683201ADB`, Galaxy A15 `9B74AD95597D4BF39827A4EAD83B9F6D`,
Galaxy S25 (Android 15) `69977E819F314BD481F194580E8EFC16`, Galaxy A56
`095A27676116466584F0071460D04960` (each `arn:aws:devicefarm:us-west-2::device:` and the id). iOS:
[`mobile/ios/README.md`](../../mobile/ios/README.md).
