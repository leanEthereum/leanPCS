# The membership prover on phones

Time of one membership proof (v5d, 8 threads), AWS Device Farm, 2026-12-22, commit `4219dc9d` (the iPhone:
`78d40248`). Median of 3 runs, best build. x86 reference: 0.94 s (AMD EPYC 9575F).

| Phone | Released | RAM | Prover |
|---|---|---|---|
| Galaxy S25 | 2025 | 12 GB | **5.0 s** |
| Galaxy A56 | 2025 | 8 GB | **14.1 s** |
| Galaxy S21 | 2021 | 8 GB | **15.7 s** |
| Pixel 3a | 2019 | 4 GB | **39.6 s** |
| Galaxy A14 5G | 2023 | 4 GB | **41.6 s** |
| Galaxy A15 5G | 2023 | 4 GB | **57.6 s** |
| LG Stylo 5 | 2019 | 3 GB | out of memory (the phone reboots) |
| iPhone 13 | 2021 | 4 GB | out of memory (iOS allows an app 2.05 GiB) |

The prover peaks at 2.5 GiB. The 4 GB Androids run one proof (the A14 stalls on a second in a row).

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
