# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
# Runs on the phone, in a directory holding the benchmark binaries (`adb shell`, or Device Farm through
# devicefarm.sh). Prints the hardware, then each run's summary and exit code (137 or a signal: killed, e.g. by the
# low-memory killer). BINS: the binaries to run, in order (default three runs of v5z_base).
BINS=${BINS:-"v5z_base v5z_base v5z_base"}
echo "INFO model=$(getprop ro.product.model) soc=$(getprop ro.soc.manufacturer) $(getprop ro.soc.model) board=$(getprop ro.board.platform) hw=$(getprop ro.hardware) android=$(getprop ro.build.version.release)"
echo "INFO $(grep -E "MemTotal|MemAvailable" /proc/meminfo | tr -s " " | tr "\n" " ")"
echo "INFO cores=$(grep -c ^processor /proc/cpuinfo) parts: $(grep "CPU part" /proc/cpuinfo | awk "{print \$NF}" | sort | uniq -c | tr -s " " | tr "\n" " ")"
export LEANVM_NUM_THREADS=${LEANVM_NUM_THREADS:-8} REPEAT=1
for b in $BINS; do
  printf "== %s " "$b"; ./"$b" > o.txt 2>&1; rc=$?
  grep -E "digest|median" o.txt | tr "\n" " " | cut -c1-320; echo " exit=$rc"
  [ $rc -ne 0 ] && tail -4 o.txt
done
