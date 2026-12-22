# The membership prover on phones

One membership proof (v5d, `crates/membership/quotient/examples/v5z_bench.rs`: the prover after the index, which is
built once per circuit) on phones of AWS Device Farm, 2026-12-22. Every run that finished gave the same proof
(`proof digest 85e92d224768f48d`, `openings digest 5e58f481638722bd`) as x86, where the prover takes 0.936 s (an AMD
EPYC 9575F, 8 threads). Times are seconds, the median of the runs listed; "memory" is the prover's peak resident
memory as it reports it (Android: RSS; a phone can keep part of it in its compressed swap).

| Phone (released, OS) | Chip, cores | RAM (available at start) | Commit, build | Prover: runs → median | Reduction / openings | Memory | Result |
|---|---|---|---|---|---|---|---|
| Galaxy S25 (2025, Android 15) | Snapdragon 8 Elite: 8 Oryon | 11.4 GB (6.4) | `4219dc9d`, baseline | 5.07, 5.53, 5.57 → **5.53** | 3.83 / 1.71 | 2.5 GiB | ok |
| Galaxy S25 (2025, Android 15) | same phone, same job | | `4219dc9d`, sha3 | 5.02, 5.02, 5.68 → **5.02** | 3.48 / 1.57 | 2.5 GiB | ok |
| Galaxy A56 (2025, Android 15) | Exynos 1580: 4 A720, 4 A520 | 7.6 GB (3.9) | `4219dc9d`, baseline | 16.49, 16.07, 15.79 → **16.07** | 10.87 / 5.23 | 2.5 GiB | ok |
| Galaxy A56 (2025, Android 15) | same phone, same job | | `4219dc9d`, sha3 | 14.10, 14.04, 14.11 → **14.10** | 9.33 / 4.76 | 2.5 GiB | ok |
| Galaxy S21 (2021, Android 12) | Snapdragon 888: 1 X1, 3 A78, 4 A55 | 7.5 GB (3.8) | `4219dc9d`, baseline | 15.69, 17.37, 16.87 → **16.87** | 11.80 / 4.99 | 2.5 GiB | ok |
| Galaxy S21 (2021, Android 12) | same phone, same job | | `4219dc9d`, `cortex-a78` | 15.17, 15.73, 16.75 → **15.73** | 10.88 / 4.85 | 2.5 GiB | ok |
| Pixel 3a (2019, Android 10) | Snapdragon 670: 2 A75, 6 A55 | 3.7 GB (1.6) | `4219dc9d`, baseline | 48.18, 39.63, 39.28 → **39.63** | 27.36 / 12.39 | 2.2–2.5 GiB | ok |
| Galaxy A14 5G (2023, Android 13) | Dimensity 700: 2 A76, 6 A55 | 3.7 GB (1.4–1.6) | `4219dc9d`, baseline | 41.44, 41.56, 44.61 → **41.56** | 30.43 / 11.14 | 2.2 GiB | one proof a job: a second proof right after stalls (13 min, 30 MB available, swapping) |
| Galaxy A15 5G (2023, Android 14) | Dimensity 6100+: 2 A76, 6 A55 | 3.7 GB (1.2) | `4219dc9d`, baseline | 57.64, 60.50, 54.28 → **57.64** | 39.90 / 17.74 | 1.5–1.7 GiB | ok (the rest in swap) |
| LG Stylo 5 (2019, Android 9) | Snapdragon 450: 8 A53 | 2.9 GB (1.2) | `4219dc9d`, baseline | none | | 1.8 GB when it died | the phone reboots about 30 s into the first proof (138 MB available, swap 0.5 of 1.4 GB left); three jobs |
| iPhone 13 (2021, iOS 17.6.1) | A15 Bionic: 2 P, 4 E (6 threads) | 4 GB; iOS allows an app 2.05 GiB | `78d40248` (`mobile/ios`) | none | | | killed by iOS 2 s into the reduction (`EXC_RESOURCE`, footprint over 2,098 MB) |

- Android runs use 8 threads; "baseline" is `-C target-feature=+aes` (any ARMv8-A phone with the crypto
  extension), `cortex-a78` the tuned build, "sha3" `cortex-a78` with `+sha3` (the trees' Keccak in the SHA3
  instructions: -9% on the S25, -12% on the A56). The A14 and A15 runs are each the first proof of a job, the others
  consecutive in one job.
- The iPhone's footprint limit is below what the prover needs on Apple targets (over 3 GiB there against 2.4 GiB on
  Linux): an iPhone 13 Pro Max (limit 3.0 GiB) is killed in the reduction too, and an iPhone 16 Pro (3.3 GiB)
  finishes the reduction in 4.56 s and is killed in the openings. Fitting 2.05 GiB is in progress.
- On the 3–4 GB phones the bound is memory: the slower ones (A15, Stylo) have the least available.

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

The devices (us-west-2): Galaxy S21 `BD033A4151EB4C06BB755BBB0715C3C9`, Pixel 3a `F1C3B0D61013491A8EE2FA19FAA80306`,
Galaxy A14 5G `79F9A58D576F4D2AB1A8AAF683201ADB`, Galaxy A15 `9B74AD95597D4BF39827A4EAD83B9F6D`, LG Stylo 5
`2EFF1E0D1C734B68A8F584C6CF9D617A`, Galaxy S25 (Android 15) `69977E819F314BD481F194580E8EFC16`, Galaxy A56
`095A27676116466584F0071460D04960` (each `arn:aws:devicefarm:us-west-2::device:` and the id). iOS:
[`mobile/ios/README.md`](../../mobile/ios/README.md).
