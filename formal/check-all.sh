#!/usr/bin/env bash
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
#
# Builds and checks the statement, `Spec` and `Security`, and the proofs under `Proofs/` as
# .github/workflows/lean.yml does, then the Lean against this repository's Rust.
#
#   ./check-all.sh [statement] [proofs] [vectors]
#   (default: all three)
#
# `statement` runs `tools/lint.sh`, then builds `Spec` and `Security`, each in its own directory with its own manifest.
# `proofs` builds every package from `Proofs/all`.
# `vectors` writes the Rust's vectors with cargo, then runs the runners of README.md ("Differential runners") that
# need no trace.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

step() { printf '\n==> [%dm%02ds] %s\n' $((SECONDS / 60)) $((SECONDS % 60)) "$*"; }
fail() { echo "error: $*" >&2; exit 1; }

statement() {
  step "tools/lint.sh"
  tools/lint.sh
  step "Spec"
  (cd Spec && lake build)
  step "Security"
  (cd Security && lake build)
}

proofs() {
  step "Proofs/all"
  (cd Proofs/all && lake build Spec @leanpcs-security/Security Fast LeanPcs Base PcsUse KeccakVmProofs KeccakVmProofsTest Membership \
    Pi1 Pi2 Recursion EipFormal Plain Mldsa Test)
}

runner() {
  step "$*"
  lake exe "$@"
}

vectors() {
  step "the Rust's vectors"
  (
    cd ..
    cargo run --release --locked -p quotient --example v5z_statement_vectors -- "$tmp/membership.vec" --index
    cargo run --release --locked -p quotient --example v5z_statement_vectors -- "$tmp/plain.vec" --plain
    LEAN_EVM_GRAPH="$tmp/membership.evm" cargo test --release --locked -p evm -- --ignored write_lean_evm_graph
  )
  (
    cd Proofs/all
    runner eip-vectors
    runner evm-graph-diff "$tmp/membership.evm"
    runner membership-differential "$tmp/membership.vec" --prover --index --evm "$tmp/membership.evm"
    runner membership-data-check
    runner eip-check-wiring
    runner plain-differential "$tmp/plain.vec"
    runner mldsa-circuit-check
    runner mldsa-wire-check
    runner mldsa-fips204-diff
    runner mldsa-soundness-check
    runner pi2-differential Test/Pi2Vectors/*.txt
    runner pi2-contract-check
    runner pi2-setup-check
    runner pi2-prover-diff Test/Pi2ProverVectors/example.txt
  )
}

[ $# -gt 0 ] || set -- statement proofs vectors
for part in "$@"; do
  case $part in
    statement | proofs | vectors) "$part" ;;
    *) fail "$part is not one of statement, proofs, vectors" ;;
  esac
done
