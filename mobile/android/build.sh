#!/bin/sh
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
# Cross-build a benchmark for Android arm64 on a Linux x86-64 host: the membership prover
# (`crates/membership/quotient/examples/v5z_bench.rs`, the default), with BENCH=leanvm the recursion's pipeline
# (`crates/leanvm/rec_2/tests/pipeline.rs`, run on the phone with `--ignored --nocapture` and LEANVM_GUEST), or with
# BENCH=aggregate the aggregation of the openings (`mobile/aggregate`), or with BENCH=e2e the pipeline and the
# aggregation in one process (`mobile/e2e`, run with LEANVM_GUEST). Needs the
# Rust target (`rustup target add aarch64-linux-android`) and Android NDK r27c
# (https://dl.google.com/android/repository/android-ndk-r27c-linux.zip), unpacked at $NDK.
#   NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh          # -> v5z_base (any ARMv8-A phone with crypto)
#   CPU=cortex-a78 OUT=v5z_a78 NDK=... sh mobile/android/build.sh     # tuned for a newer core
#   CPU=cortex-a78 FEAT=+sha3 OUT=v5z_sha3 NDK=... sh mobile/android/build.sh   # and the SHA3 instructions
#   BENCH=leanvm NDK=... sh mobile/android/build.sh                   # -> leanvm_base
#   BENCH=aggregate NDK=... sh mobile/android/build.sh                # -> aggregate_base
#   BENCH=e2e NDK=... sh mobile/android/build.sh                      # -> e2e_base
set -eu
: "${NDK:?set NDK to the unpacked android-ndk-r27c}"
BENCH=${BENCH:-membership}
OUT=${OUT:-$(case $BENCH in leanvm) echo leanvm_base ;; aggregate) echo aggregate_base ;; e2e) echo e2e_base ;;
  *) echo v5z_base ;; esac)}
B=$NDK/toolchains/llvm/prebuilt/linux-x86_64/bin
# The NDK has no libgcc; Rust's std links -lgcc: point it at libunwind.
SHIM=$(mktemp -d); echo "INPUT(-lunwind)" > "$SHIM/libgcc.a"
if [ -n "${CPU:-}" ]; then FLAGS="-C target-cpu=$CPU"; else FLAGS="-C target-feature=+aes"; fi
[ -n "${FEAT:-}" ] && FLAGS="$FLAGS -C target-feature=$FEAT"
export CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER=$B/aarch64-linux-android26-clang
export CC_aarch64_linux_android=$B/aarch64-linux-android26-clang AR_aarch64_linux_android=$B/llvm-ar
export RUSTFLAGS="$FLAGS -L $SHIM" CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-target/android-$OUT}
if [ "$BENCH" = leanvm ]; then
  BIN=$(cargo test --release --locked --target aarch64-linux-android -p leanvm_rec_2 --test pipeline --no-run \
    --message-format=json | sed -n 's/.*"executable":"\([^"]*\)".*/\1/p' | tail -1)
elif [ "$BENCH" = aggregate ]; then
  cargo build --release --locked --target aarch64-linux-android -p aggregate
  BIN=$CARGO_TARGET_DIR/aarch64-linux-android/release/aggregate
elif [ "$BENCH" = e2e ]; then
  cargo build --release --locked --target aarch64-linux-android -p e2e
  BIN=$CARGO_TARGET_DIR/aarch64-linux-android/release/e2e
else
  cargo build --release --locked --target aarch64-linux-android -p quotient --example v5z_bench
  BIN=$CARGO_TARGET_DIR/aarch64-linux-android/release/examples/v5z_bench
fi
"$B/llvm-strip" -o "$OUT" "$BIN"
rm -r "$SHIM"
echo "built $OUT ($FLAGS)"
