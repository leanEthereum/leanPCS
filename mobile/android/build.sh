#!/bin/sh
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
# Cross-build the membership benchmark (`crates/membership/quotient/examples/v5z_bench.rs`) for Android arm64 on a
# Linux x86-64 host. Needs the Rust target (`rustup target add aarch64-linux-android`) and Android NDK r27c
# (https://dl.google.com/android/repository/android-ndk-r27c-linux.zip), unpacked at $NDK.
#   NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh          # -> v5z_base (any ARMv8-A phone with crypto)
#   CPU=cortex-a78 OUT=v5z_a78 NDK=... sh mobile/android/build.sh     # tuned for a newer core
#   CPU=cortex-a78 FEAT=+sha3 OUT=v5z_sha3 NDK=... sh mobile/android/build.sh   # and the SHA3 instructions
set -eu
: "${NDK:?set NDK to the unpacked android-ndk-r27c}"
OUT=${OUT:-v5z_base}
B=$NDK/toolchains/llvm/prebuilt/linux-x86_64/bin
# The NDK has no libgcc; Rust's std links -lgcc: point it at libunwind.
SHIM=$(mktemp -d); echo "INPUT(-lunwind)" > "$SHIM/libgcc.a"
if [ -n "${CPU:-}" ]; then FLAGS="-C target-cpu=$CPU"; else FLAGS="-C target-feature=+aes"; fi
[ -n "${FEAT:-}" ] && FLAGS="$FLAGS -C target-feature=$FEAT"
export CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER=$B/aarch64-linux-android26-clang
export CC_aarch64_linux_android=$B/aarch64-linux-android26-clang AR_aarch64_linux_android=$B/llvm-ar
RUSTFLAGS="$FLAGS -L $SHIM" CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-target/android-$OUT} \
  cargo build --release --target aarch64-linux-android -p quotient --example v5z_bench
"$B/llvm-strip" -o "$OUT" "${CARGO_TARGET_DIR:-target/android-$OUT}/aarch64-linux-android/release/examples/v5z_bench"
rm -r "$SHIM"
echo "built $OUT ($FLAGS)"
