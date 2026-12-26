# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
# Runs on the phone, in a directory holding the recursion's pipeline (`BENCH=leanvm sh build.sh`, BIN, default
# leanvm_base) and a trace's three files (bytecode.bin, columns.bin, meta.txt: bench.sh's trace, flat). Writes to out/:
# the pipeline's output (o_N.txt), the memory every 2 s (mem.txt: MemAvailable, SwapFree, the process's VmRSS,
# VmHWM, RssAnon and RssFile), a summary (runs.txt, also printed), then out/done. CONFIGS: one run per word, each word
# an environment assignment for the pipeline or `-` for none (default `-`: one run, low memory, 3 timed passes after
# an untimed one).
BIN=${BIN:-leanvm_base}
CONFIGS=${CONFIGS:--}
mkdir -p out trace
for f in bytecode.bin columns.bin meta.txt; do [ -f $f ] && mv -f $f trace/; done
echo "INFO model=$(getprop ro.product.model) board=$(getprop ro.board.platform) android=$(getprop ro.build.version.release) $(grep -E "MemTotal|MemAvailable|SwapTotal" /proc/meminfo | tr -s " " | tr "\n" " ")" | tee out/runs.txt
(while true; do p=$(pidof $BIN | cut -d" " -f1); echo "$(date +%T) $(grep -E "MemAvailable|SwapFree" /proc/meminfo | tr -s " " | tr "\n" " ") $([ -n "$p" ] && grep -E "VmRSS|VmHWM|RssAnon|RssFile" /proc/$p/status | tr -s " " | tr "\n" " ")"; sleep 2; done) > out/mem.txt 2>&1 &
M=$!
i=0
for c in $CONFIGS; do i=$((i+1)); [ "$c" = - ] && c=
  echo "== run $i $c start $(date +%T)" | tee -a out/runs.txt
  env $c LEANVM_TRACE=$PWD/trace PIPELINE_REPEAT=${PIPELINE_REPEAT:-3} LEANVM_NUM_THREADS=${LEANVM_NUM_THREADS:-8} \
    ./$BIN --ignored --nocapture > out/o_$i.txt 2>&1; rc=$?
  { grep -E "loaded and placed| s  total|keccak|peak RSS" out/o_$i.txt; echo "exit=$rc end $(date +%T)"
    [ $rc -ne 0 ] && tail -5 out/o_$i.txt; } | tee -a out/runs.txt
  sync; sleep 5
done
kill $M
awk '{ for (i = 1; i < NF; i++) { if ($i == "VmRSS:" && $(i + 1) > r) r = $(i + 1)
  if ($i == "MemAvailable:" && (a == "" || $(i + 1) < a)) a = $(i + 1) } }
  END { print "max VmRSS " r " kB, min MemAvailable " a " kB" }' out/mem.txt | tee -a out/runs.txt
touch out/done
