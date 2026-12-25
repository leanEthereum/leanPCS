#!/bin/sh
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
# Reproduces the EIP draft's two benchmarks (eip-draft_leanPCS.md, "Benchmarks"): `sh bench.sh`.
#
# 1. Zero-knowledge Keccak-256 Merkle membership (v5d, docs/membership.md): the prover's time, then the
#    contract's gas.
# 2. leanVM by recursion, at XMSS leanXMSS signatures (default 8): the prover's time from leanVM's execution trace to
#    the recursive proof and its openings, then the contract's gas, in two variants of π2's circuit: recursion
#    Slow-Prover/Low-Gas in D8t's rows of 8 and recursion Fast-Prover/High-Gas in S32's rows of 32 with the block
#    fold (docs/recursion.md).
#    The trace is written once, by leanVM at commit 9d50c92a3 (the Keccak VM) patched by
#    crates/leanvm/univariate/src/prover/dump_keccak/apply.sh, and kept in $BENCH_DIR. The gas is measured on the
#    committed π1 proof at XMSS signatures (crates/leanvm/univariate/tests/vectors/keccak<XMSS>_rec4.txt).
#
# It ends with the figures of the EIP draft's table: the prover column (the measured prover time plus 0.1 s a PCS
# claim), the provers' peak memory, the calldata (the proof frame's transcript), the PIOP column (the PIOP contract's
# execution gas in the pure context), the claims and the total.
#
# It prints only the measured times and that table; every command's output goes to $BENCH_DIR/logs.
#
# BENCH_DIR (default target/bench) keeps leanVM's tree, the trace and the runs' logs; LEANVM_REPO is where leanVM is
# fetched from; RUSTFLAGS defaults to -C target-cpu=native. REPEAT (default 1) runs the three provers that many times,
# interleaved (membership, recursion Slow-Prover/Low-Gas, recursion Fast-Prover/High-Gas, membership, ...), and
# reports their medians; each recursion run is itself the median of 5 warm passes. BENCH_PIN prefixes the timed
# commands only (the builds run first, unpinned).
#
# The EIP draft's figures are medians of five interleaved runs on 8 physical cores of an idle AMD EPYC 9355P, with
# RUSTFLAGS as AGENTS.md ("Build and test") gives them for Zen 5:
#   LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0-7" REPEAT=5 sh bench.sh
set -eu

root=$(cd "$(dirname "$0")" && pwd)
work=${BENCH_DIR:-$root/target/bench}
repo=${LEANVM_REPO:-https://github.com/leanEthereum/leanMultisig}
commit=9d50c92a34aabb4df6b0c4502f056e1f07b26bab
repeat=${REPEAT:-1}
xmss=${XMSS:-8}
vector=keccak${xmss}_rec4
pin=${BENCH_PIN:-}
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
cd "$root"
logs=$work/logs
mkdir -p "$logs"
# Runs a command with its output in a log file (`quiet <log> <command>`); on failure, says where to look.
quiet() { log=$1; shift; "$@" > "$log" 2>&1 || { echo "bench.sh: failed; see $log" >&2; exit 1; }; }
rm -f "$logs"/membership.* "$logs"/pipeline-*
[ -f "$root/crates/leanvm/univariate/tests/vectors/$vector.txt" ] || {
    echo "bench.sh: no committed π1 proof at $xmss signatures ($vector.txt) for the gas" >&2
    exit 1
}

echo "== leanVM: execution trace of $xmss signatures"
trace=$work/traces/xmss$xmss
if [ ! -f "$trace/meta.txt" ]; then
    tree=$work/leanvm-9d50c92a3
    if [ ! -d "$tree" ]; then
        git init -q "$work/leanvm.git"
        git -C "$work/leanvm.git" fetch -q --depth 1 "$repo" "$commit"
        mkdir -p "$tree"
        git -C "$work/leanvm.git" archive "$commit" | tar -x -C "$tree"
        quiet "$logs/apply" sh "$root/crates/leanvm/univariate/src/prover/dump_keccak/apply.sh" "$tree"
    fi
    (cd "$tree" && quiet "$logs/trace" env LEANVM_TRACE_DUMP="$trace" cargo leanvm aggregate --xmss "$xmss" \
        --log-inv-rate 1)
fi

echo "== Building"
quiet "$logs/build-membership" cargo bench -p quotient --bench membership --no-run
quiet "$logs/build-leanvm" cargo test --release -p leanvm_rec --test pipeline --no-run

# The name of the recursion variant with π2 in rows of PI2_ROWS (`variant <PI2_ROWS>`): D8t's 8 or S32's 32.
variant() { if [ "$1" = 8 ]; then echo Slow-Prover/Low-Gas; else echo Fast-Prover/High-Gas; fi; }

run=1
while [ "$run" -le "$repeat" ]; do
    echo "== Provers (run $run of $repeat)"
    quiet "$logs/membership.$run" $pin cargo bench -p quotient --bench membership
    awk -F: '/^prover total/ { printf "membership %.3f s\n", $2 }' "$logs/membership.$run"
    for rows in 8 32; do
        quiet "$logs/pipeline-$rows.$run" env LEANVM_TRACE="$trace" PI2_ROWS=$rows PIPELINE_REPEAT=5 $pin \
            cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture
        awk -v l="$(variant $rows)" '$2 == "s" && $3 == "total" { printf "recursion %s  %.3f s\n", l, $1 }' \
            "$logs/pipeline-$rows.$run"
    done
    run=$((run + 1))
done

echo "== Gas"
quiet "$logs/membership-gas" cargo test --release -p evm -- --ignored --nocapture --exact v5z::tests::gas_report
for rows in 8 32; do
    quiet "$logs/leanvm-gas-$rows" env PI2_ROWS=$rows PI2_VECTOR=$vector cargo test --release -p leanvm_rec \
        --test pi2_real -- --ignored --nocapture --test-threads 1 --exact real_end_to_end
done

# The median of the numbers on standard input, one a line.
median() { sort -g | awk '{ v[NR] = $1 } END { if (NR % 2) print v[(NR + 1) / 2]; else print (v[NR / 2] + v[NR / 2 + 1]) / 2 }'; }

# A value of the gas tests' `BENCH <name> key=value ...` lines (`bench <log> <name> <key>`), or a loud failure.
bench() {
    v=$(awk -v name="$2" -v key="$3" '$1 == "BENCH" && $2 == name {
        for (i = 3; i <= NF; i++) if (index($i, key "=") == 1) print substr($i, length(key) + 2) }' "$1" | head -n 1)
    [ -n "$v" ] || { echo "bench.sh: no BENCH $2 $3= in $1" >&2; exit 1; }
    echo "$v"
}
# A number with a comma every three digits.
grouped() { awk -v n="$1" 'BEGIN { s = ""; while (length(n) > 3) { s = "," substr(n, length(n) - 2) s; n = substr(n, 1, length(n) - 3) } print n s }'; }
# A line of the EIP draft's table (`row <label> <prover> <memory> <gas log> <BENCH name>`).
row() {
    c=$(bench "$4" "$5" claims)
    awk -v l="$1" -v p="$2" -v m="$3" -v c="$c" -v d="$(bench "$4" "$5" calldata)" \
        -v g="$(grouped "$(bench "$4" "$5" piop)")" -v t="$(grouped "$(bench "$4" "$5" total)")" 'BEGIN {
        printf "%-31s prover %.2f s (measured %.3f s, peak %s), calldata %s bytes, PIOP %s gas, %s claims, total %s",
            l, p + 0.1 * c, p, m, d, g, c, t; print " gas" }'
}

m_prover=$(cat "$logs"/membership.* | awk -F: '/^prover total/ { print $2 + 0 }' | median)
m_memory=$(cat "$logs"/membership.* | awk -F: '/^peak after index/ { split($2, p, "/"); printf "%.2f\n", p[3] }' |
    sort -g | tail -n 1)
echo
echo "== The EIP draft's table ($repeat run(s); prover = median + 0.1 s a claim; leanVM at $xmss signatures)"
row "membership:" "$m_prover" "$m_memory GiB" "$logs/membership-gas" membership
for rows in 8 32; do
    prover=$(cat "$logs"/pipeline-$rows.* | awk '$2 == "s" && $3 == "total" { print $1 }' | median)
    memory=$(cat "$logs"/pipeline-$rows.* | awk '/^peak RSS/ { print $3 }' | sort -g | tail -n 1)
    row "recursion $(variant $rows):" "$prover" "$memory GB" "$logs/leanvm-gas-$rows" leanvm
done
