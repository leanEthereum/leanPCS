#!/bin/sh
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
# The recursion's prover-time / gas frontier (docs/pareto.md): every design at 8 signatures, measured in one session,
# interleaved. `LEANVM_TRACE=<trace> BENCH_PIN="taskset -c 0-7" REPEAT=3 sh docs/pareto.sh` (from the repository's
# root; the trace as bench.sh writes it). For each design: its proofs from the trace (the pipeline's warm median of 5
# passes, `PIPELINE_REPEAT=5`), then the aggregation of its statement's openings (`aggregate --repeat 5`), REPEAT
# interleaved runs each, medians; then its gas (a `BENCH` line of its end-to-end test). Writes $OUT/pareto.csv.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
trace=${LEANVM_TRACE:?LEANVM_TRACE: the trace at 8 signatures}
repeat=${REPEAT:-3}
pin=${BENCH_PIN:-}
threads=${LEANVM_NUM_THREADS:-8}
export LEANVM_NUM_THREADS=$threads
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
target=${CARGO_TARGET_DIR:-$root/target}
out=${OUT:-$root/target/pareto}
mkdir -p "$out"
quiet() { log=$1; shift; "$@" > "$log" 2>&1 || { echo "pareto.sh: failed; see $log" >&2; exit 1; }; }

# The designs: name, the environment of the recursion pipeline (`direct` for p1, which has no π2), and the gas test
# (`environment|cargo arguments`).
designs="2a 2b p1 p2 p3 p4 p5 p6"
envs() {
    case $1 in
        2a) echo PI2_ROWS=8 ;;
        2b) echo PI2_ROWS=32 ;;
        p1) echo direct ;;
        p2) echo PI2_ROWS=32 PI2_CUT=22 ;;
        p3) echo PI2_ROWS=32 PI2_SETUP=one ;;
        p4) echo PI2_ROWS=32 PI2_PIOP=sumcheck ;;
        p5) echo PI2_ROWS=32 PI2_CUT=21 ;;
        p6) echo PI2_ROWS=32 PI2_PIOP=sumcheck PI2_SETUP=one ;;
    esac
}
gas() {
    v="PI2_VECTOR=keccak8_rec4 LEANVM_TRACE=$trace"
    case $1 in
        2a) echo "$v PI2_ROWS=8|-p leanvm_rec --test pi2_real -- --ignored --nocapture --exact real_end_to_end" ;;
        2b) echo "$v PI2_ROWS=32|-p leanvm_rec --test pi2_real -- --ignored --nocapture --exact real_end_to_end" ;;
        p1) echo "$v|-p leanvm_univariate --test direct -- --nocapture direct_vector" ;;
        p2) echo "$v PI2_CUT=22|-p leanvm_rec --test hybrid -- --ignored --nocapture hybrid_end_to_end" ;;
        p3) echo "$v PI2_ROWS=32|-p leanvm_rec --test one_setup -- --ignored --nocapture" ;;
        p4) echo "$v PI2_ROWS=32|-p leanvm_rec --test pi2z_real -- --ignored --nocapture" ;;
        p5) echo "$v PI2_CUT=21|-p leanvm_rec --test hybrid -- --ignored --nocapture hybrid_end_to_end" ;;
        p6) echo "$v PI2_ROWS=32 PI2_PIOP=sumcheck|-p leanvm_rec --test pi2z_one_setup -- --ignored --nocapture" ;;
    esac
}

echo "== Building"
quiet "$out/build" sh -c "cargo test --release --locked -p leanvm_rec --test pipeline --test direct_pipeline --no-run &&
    cargo build --release --locked -p leanvm_rec --example recursion_statement --example direct_statement &&
    cargo build --release --locked -p aggregate"

echo "== Statements"
for d in $designs; do
    e=$(envs $d)
    if [ "$e" = direct ]; then
        quiet "$out/statement-$d" env LEANVM_TRACE="$trace" "$target/release/examples/direct_statement" "$out/$d.pcs"
    else
        quiet "$out/statement-$d" env LEANVM_TRACE="$trace" $e "$target/release/examples/recursion_statement" \
            "$out/$d.pcs"
    fi
done

run=1
while [ "$run" -le "$repeat" ]; do
    echo "== Proofs and aggregations (run $run of $repeat)"
    for d in $designs; do
        e=$(envs $d)
        if [ "$e" = direct ]; then
            quiet "$out/proof-$d.$run" env LEANVM_TRACE="$trace" PIPELINE_REPEAT=5 $pin cargo test --release --locked \
                -p leanvm_rec --test direct_pipeline -- --ignored --nocapture
        else
            quiet "$out/proof-$d.$run" env LEANVM_TRACE="$trace" PIPELINE_REPEAT=5 $e $pin cargo test --release \
                --locked -p leanvm_rec --test pipeline -- --ignored --nocapture
        fi
        quiet "$out/aggregate-$d.$run" $pin "$target/release/aggregate" --threads "$threads" --repeat 5 "$out/$d.pcs"
        p=$(awk '$2 == "s" && $3 == "total" { print $1 }' "$out/proof-$d.$run" | tail -n 1)
        a=$(awk '/^aggregated/ { for (i = 1; i <= NF; i++) if ($i == "median") print $(i + 3) }' "$out/aggregate-$d.$run")
        echo "$d proofs $p s, aggregation $a s"
    done
    run=$((run + 1))
done

echo "== Gas"
for d in $designs; do
    g=$(gas $d)
    quiet "$out/gas-$d" env ${g%%|*} cargo test --release --locked ${g#*|}
    grep -h '^BENCH' "$out/gas-$d" | head -n 1
done

median() { sort -g | awk '{ v[NR] = $1 } END { if (NR % 2) print v[(NR + 1) / 2]; else print (v[NR / 2] + v[NR / 2 + 1]) / 2 }'; }
echo "design,proofs,aggregation,prover,total_gas,frame,code" > "$out/pareto.csv"
echo
printf "%-4s %8s %8s %8s %9s %7s %7s\n" "" proofs aggreg. prover gas frame code
for d in $designs; do
    p=$(cat "$out"/proof-$d.* | awk '$2 == "s" && $3 == "total" { print $1 }' | median)
    a=$(cat "$out"/aggregate-$d.* | awk '/^aggregated/ { for (i = 1; i <= NF; i++) if ($i == "median") print $(i + 3) }' |
        median)
    b=$(grep -h '^BENCH' "$out/gas-$d" | head -n 1)
    field() { echo "$b" | tr ' ' '\n' | awk -F= -v k="$1" '$1 == k { print $2 }'; }
    t=$(awk -v p="$p" -v a="$a" 'BEGIN { printf "%.3f", p + a }')
    echo "$d,$p,$a,$t,$(field total),$(field frame),$(field code)" >> "$out/pareto.csv"
    printf "%-4s %8.3f %8.3f %8.3f %9s %7s %7s\n" "$d" "$p" "$a" "$t" "$(field total)" "$(field frame)" "$(field code)"
done
echo "$out/pareto.csv"
