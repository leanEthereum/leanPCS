#!/bin/sh
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
# Reproduces the EIP draft's benchmarks (eip-draft_leanPCS.md, "Benchmarks"), 1 and 2, and ML-DSA-87, 3: `sh bench.sh`.
#
# 1. Zero-knowledge SHAKE256-320 Merkle membership (v5g, docs/membership.md): the prover's time, then the
#    contract's gas.
# 2. leanVM by recursion, at XMSS leanXMSS signatures (default 8): the prover's time from leanVM's execution trace to
#    the recursive proof and its openings, then the contract's gas, in two variants of π2's circuit: recursion
#    Slow-Prover/Low-Gas in D8t's rows of 8 and recursion Fast-Prover/High-Gas in S32's rows of 32 with the block
#    fold (docs/recursion.md).
#    The trace is written once, by leanVM at commit 9d50c92a3 (the Keccak VM) patched by
#    crates/leanvm/univariate/src/prover/dump_keccak/apply.sh, and kept in $BENCH_DIR. The gas is measured on the
#    committed π1 proof at XMSS signatures (crates/leanvm/univariate/tests/vectors/keccak<XMSS>_rec4.txt).
# 3. ML-DSA-87 signature verification (FIPS 204) as a circuit proven by v5p, membership's protocol without zero
#    knowledge (docs/mldsa.md): the prover's time on OpenSSL's signature, then the contract's gas.
#
# Then each benchmark's leanPCS statement is exported with the openings of its claims (mobile/aggregate's
# statement files: membership's and ML-DSA-87's from proofs of their own, the recursion's from the same trace) and
# every opening of a statement is proven in one leanVM proof (`aggregate`, leanVM's aggregation, its default memory
# mode).
#
# It ends with the figures of the EIP draft's table, and ML-DSA-87's: the prover column, the proof plus the
# aggregation of its openings; the proof's and the aggregation's times and peak memory; the calldata (the proof
# frame's transcript), the PIOP column (the PIOP contract's execution gas in the pure context), the claims and the
# total.
#
# It prints only the measured times and that table; every command's output goes to $BENCH_DIR/logs.
#
# BENCH_DIR (default target/bench) keeps leanVM's tree, the trace and the runs' logs; LEANVM_REPO is where leanVM is
# fetched from; RUSTFLAGS defaults to -C target-cpu=native. REPEAT (default 1) runs the four provers that many times,
# interleaved (membership, recursion Slow-Prover/Low-Gas, recursion Fast-Prover/High-Gas, ML-DSA-87, membership, ...),
# then the four aggregations, interleaved the same way, and reports their medians; each recursion run is itself the
# median of 5 warm passes, each ML-DSA-87 run the median of 3 proofs, each aggregation run the median of 5 warm
# proofs after a cold one, on LEANVM_NUM_THREADS threads (default 8). BENCH_PIN prefixes the timed commands only (the
# builds and the exports run unpinned).
#
# AGENTS.md's EPYC figures ("Numbers") are medians of three interleaved runs on 8 cores of an idle AMD EPYC 9355P,
# with RUSTFLAGS as AGENTS.md ("Build and test") gives them for Zen 5:
#   LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0-7" REPEAT=3 sh bench.sh
# The EIP draft's prover table is the Apple M4 Max's (three interleaved runs, 8 threads) and the phones'
# (docs/mobile/PHONES.md).
set -eu

root=$(cd "$(dirname "$0")" && pwd)
work=${BENCH_DIR:-$root/target/bench}
repo=${LEANVM_REPO:-https://github.com/leanEthereum/leanVM}
commit=9d50c92a34aabb4df6b0c4502f056e1f07b26bab
repeat=${REPEAT:-1}
xmss=${XMSS:-8}
vector=keccak${xmss}_rec4
pin=${BENCH_PIN:-}
threads=${LEANVM_NUM_THREADS:-8}
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
cd "$root"
target=${CARGO_TARGET_DIR:-$root/target}
logs=$work/logs
statements=$work/statements
mkdir -p "$logs" "$statements"
# Runs a command with its output in a log file (`quiet <log> <command>`); on failure, says where to look.
quiet() { log=$1; shift; "$@" > "$log" 2>&1 || { echo "bench.sh: failed; see $log" >&2; exit 1; }; }
rm -f "$logs"/membership.* "$logs"/pipeline-* "$logs"/mldsa.* "$logs"/aggregate-*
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
quiet "$logs/build-membership" cargo bench --locked -p quotient --bench membership --no-run
quiet "$logs/build-leanvm" cargo test --release --locked -p leanvm_rec --test pipeline --no-run
quiet "$logs/build-statements" cargo build --release --locked -p evm --example membership_statement
quiet "$logs/build-statements-leanvm" cargo build --release --locked -p leanvm_rec --example recursion_statement
quiet "$logs/build-mldsa" cargo bench --locked -p mldsa_circuit --bench mldsa --no-run
quiet "$logs/build-statements-mldsa" cargo build --release --locked -p mldsa_circuit --example mldsa_statement
quiet "$logs/build-aggregate" cargo build --release --locked -p aggregate

# The name of the recursion variant with π2 in rows of PI2_ROWS (`variant <PI2_ROWS>`): D8t's 8 or S32's 32.
variant() { if [ "$1" = 8 ]; then echo Slow-Prover/Low-Gas; else echo Fast-Prover/High-Gas; fi; }

run=1
while [ "$run" -le "$repeat" ]; do
    echo "== Provers (run $run of $repeat)"
    quiet "$logs/membership.$run" $pin cargo bench --locked -p quotient --bench membership
    awk -F: '/^prover total/ { printf "membership %.3f s\n", $2 }' "$logs/membership.$run"
    for rows in 8 32; do
        quiet "$logs/pipeline-$rows.$run" env LEANVM_TRACE="$trace" PI2_ROWS=$rows PIPELINE_REPEAT=5 $pin \
            cargo test --release --locked -p leanvm_rec --test pipeline -- --ignored --nocapture
        awk -v l="$(variant $rows)" '$2 == "s" && $3 == "total" { printf "recursion %s  %.3f s\n", l, $1 }' \
            "$logs/pipeline-$rows.$run"
    done
    quiet "$logs/mldsa.$run" env REPEAT=3 $pin cargo bench --locked -p mldsa_circuit --bench mldsa
    awk -F: '/^prover total/ { printf "ML-DSA-87 %.3f s\n", $2 }' "$logs/mldsa.$run"
    run=$((run + 1))
done

echo "== Statements and their openings"
quiet "$logs/statement-membership" "$target/release/examples/membership_statement" "$statements/membership.pcs"
for rows in 8 32; do
    quiet "$logs/statement-$rows" env LEANVM_TRACE="$trace" PI2_ROWS=$rows \
        "$target/release/examples/recursion_statement" "$statements/recursion-$rows.pcs"
done
quiet "$logs/statement-mldsa" "$target/release/examples/mldsa_statement" "$statements/mldsa.pcs"

# The name of a statement file's benchmark (`label <membership|8|32|mldsa>`) and the file's name (`file <...>`).
label() {
    case $1 in membership) echo membership ;; mldsa) echo ML-DSA-87 ;; *) echo "recursion $(variant "$1")" ;; esac
}
file() { case $1 in membership | mldsa) echo "$1" ;; *) echo "recursion-$1" ;; esac; }

run=1
while [ "$run" -le "$repeat" ]; do
    echo "== Aggregation of the openings (run $run of $repeat)"
    for b in membership 8 32 mldsa; do
        quiet "$logs/aggregate-$b.$run" $pin "$target/release/aggregate" --threads "$threads" --repeat 5 \
            "$statements/$(file $b).pcs"
        awk -v l="$(label $b)" '/^aggregated/ { for (i = 1; i <= NF; i++) if ($i == "median") t = $(i + 3)
            printf "%-31s %.3f s (proof %s B, Keccak-256 %s..., peak %s GB)\n", l, t, $7, substr($10, 1, 8), $(NF - 1)
        }' "$logs/aggregate-$b.$run"
    done
    run=$((run + 1))
done

echo "== Gas"
quiet "$logs/membership-gas" cargo test --release --locked -p evm -- --ignored --nocapture --exact \
    v5z::tests::gas_report
for rows in 8 32; do
    quiet "$logs/leanvm-gas-$rows" env PI2_ROWS=$rows PI2_VECTOR=$vector cargo test --release --locked -p leanvm_rec \
        --test pi2_real -- --ignored --nocapture --test-threads 1 --exact real_end_to_end
done
quiet "$logs/mldsa-gas" cargo test --release --locked -p mldsa_circuit --test gas -- --ignored --nocapture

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
# A benchmark's aggregation runs: their median time, their peak memory (`aggregation_time <membership|8|32|mldsa>`,
# `aggregation_memory ...`).
aggregation_time() { cat "$logs"/aggregate-$1.* | awk '/^aggregated/ { for (i = 1; i <= NF; i++) if ($i == "median")
    print $(i + 3) }' | median; }
aggregation_memory() { cat "$logs"/aggregate-$1.* | awk '/^aggregated/ { print $(NF - 1) }' | sort -g | tail -n 1; }
# A line of the table (`row <label> <proof s> <proof memory> <aggregation s> <aggregation memory> <gas log>
# <BENCH name>`).
row() {
    awk -v l="$1" -v p="$2" -v m="$3" -v a="$4" -v am="$5 GB" -v c="$(bench "$6" "$7" claims)" \
        -v d="$(bench "$6" "$7" calldata) B" -v g="$(grouped "$(bench "$6" "$7" piop)")" \
        -v t="$(grouped "$(bench "$6" "$7" total)")" 'BEGIN {
        printf "%-31s %6.2f s %7.3f s %7.3f s %10s %10s %8s %8s %6s %9s\n", l, p + a, p, a, m, am, d, g, c, t }'
}

# The median of a prover benchmark's `prover total` lines (`prover_total <membership|mldsa>`).
prover_total() { cat "$logs"/$1.* | awk -F: '/^prover total/ { print $2 + 0 }' | median; }
m_prover=$(prover_total membership)
m_memory=$(cat "$logs"/membership.* | awk -F: '/^peak after index/ { split($2, p, "/"); printf "%.2f\n", p[3] }' |
    sort -g | tail -n 1)
echo
echo "== The benchmarks' table: the EIP draft's and ML-DSA-87 ($repeat run(s), medians; leanVM at $xmss signatures)"
echo "   prover = proof + aggregation (every opening of the statement proven in one leanVM proof); peak resident memory"
echo "   total gas = what the proof frame adds to its transaction (the larger of its calldata floor and its calldata"
echo "   and execution gas, plus PCS_GAS); without the 21,000 base, EIP-8141's per-transaction and per-frame costs, and"
echo "   the transaction's other frames"
printf "%-31s %8s %9s %9s %10s %10s %8s %8s %6s %9s\n" "" prover proof aggreg. "proof peak" "aggr. peak" calldata \
    "PIOP gas" claims "total gas"
row membership "$m_prover" "$m_memory GiB" "$(aggregation_time membership)" "$(aggregation_memory membership)" \
    "$logs/membership-gas" membership
for rows in 8 32; do
    prover=$(cat "$logs"/pipeline-$rows.* | awk '$2 == "s" && $3 == "total" { print $1 }' | median)
    memory=$(cat "$logs"/pipeline-$rows.* | awk '/^peak RSS/ { print $3 }' | sort -g | tail -n 1)
    row "recursion $(variant $rows)" "$prover" "$memory GB" "$(aggregation_time $rows)" "$(aggregation_memory $rows)" \
        "$logs/leanvm-gas-$rows" leanvm
done
d_prover=$(prover_total mldsa)
d_memory=$(cat "$logs"/mldsa.* | awk -F: '/^peak memory/ { printf "%.2f\n", $2 }' | sort -g | tail -n 1)
row ML-DSA-87 "$d_prover" "$d_memory GiB" "$(aggregation_time mldsa)" "$(aggregation_memory mldsa)" \
    "$logs/mldsa-gas" mldsa
