#!/bin/sh
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
#
# The v5z build gate (`docs/membership/V5Z.md`, `docs/LEAN_V5Z_PLAN.md`): builds every v5z library of
# `formal/EndToEnd/lakefile.toml` by name, the v5z executables (built, not run: their inputs are the Rust's vectors,
# `formal/README.md`, "v5z"), and the aggregate `V5z` (the end theorems and their axiom checks). A target the
# lakefile does not declare yet is reported and skipped. Run it on a build host (never a laptop), from anywhere:
#
#   sh formal/v5z-build.sh            # or V5Z_JOBS=8 V5Z_MEM=48G sh formal/v5z-build.sh
#
# It uses `systemd-run --scope -p MemoryMax=$V5Z_MEM` when systemd-run exists. Exit status: lake's.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
cd "$here/EndToEnd"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${V5Z_JOBS:-${LEAN_NUM_THREADS:-8}}"

libs="V5zCore ZkAlg PlainView WhirView MerkleHide Coupling MaskBad MaskHA MaskKer N2Claims PlainZkTable Zk5Reveal \
Zk5FS Kc5 Kc5Cantor Kc5Circuit PcsQuotient5 ComposePcs5 PcsBridge5 SoundPcs5 Soundness5 Completeness5 ZK5End Evm5 \
V5z"
exes="membership-v5z-differential membership-p5z-check membership-v5z-wiring-check membership-sigma-agree \
kc5-dump-circuit"

targets=""
skipped=""
for t in $libs $exes; do
  if grep -q "^name = \"$t\"" lakefile.toml; then targets="$targets $t"; else skipped="$skipped $t"; fi
done
if [ -n "$skipped" ]; then echo "v5z-build: not declared in the lakefile, skipped:$skipped"; fi
echo "v5z-build: lake build$targets"

if command -v systemd-run >/dev/null 2>&1; then
  exec systemd-run --scope -q -p MemoryMax="${V5Z_MEM:-48G}" lake build $targets
else
  exec lake build $targets
fi
