#!/usr/bin/env bash
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
#
# Builds and checks the statement, `LeanPCS.Spec` and `LeanPCS.Security`, and the proofs under `Proofs/` as
# .github/workflows/lean.yml does, then the Lean against this repository's Rust.
#
#   ./check-all.sh [statement] [proofs] [vectors]
#   (default: all three)
#
# `statement` runs `tools/lint.sh`, then builds `LeanPCS.Spec` and `LeanPCS.Security`, each in its own directory with
# its own manifest.
# `proofs` builds every package from `Proofs/all`.
# `vectors` writes the Rust's vectors with cargo, then runs the runners of README.md ("Run") that need no trace. It reads
# the prepared guests `target/bench/guests/xmss{8,128,400}.guest` (bench.sh prepares them) for the deployment.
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
  (cd LeanPCS/Spec && lake build)
  step "Security"
  (cd LeanPCS/Security && lake build)
}

proofs() {
  step "Proofs/all"
  (cd Proofs/all && lake build LeanPCS.Spec LeanPCS.Security LeanPCS.Fast LeanPcs Base PcsUse KeccakVmProofs Membership Pi2 Chain Middle \
    VerifierCircuit Stock EipFormal Plain Mldsa Test)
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
    for n in 8 128 400; do
      guest="$PWD/target/bench/guests/xmss$n.guest"
      LEANVM_GUEST="$guest" LEAN_MIDDLE_OUT="$tmp/xmss$n" \
        cargo test --release --locked -p leanvm_rec --test lean_middle_data -- --ignored --exact class
      LEANVM_GUEST="$guest" LEAN_MIDDLE_OUT="$tmp/xmss$n" \
        cargo test --release --locked -p leanvm_rec --test lean_middle_data -- --ignored --exact middle_data
      LEANVM_GUEST="$guest" LEAN_RELEASE_OUT="$tmp/release$n" \
        cargo test --release --locked -p leanvm_rec --test lean_release_data -- --ignored
    done
    LEAN_SETUP_OUT="$tmp/sample" cargo test --release --locked -p leanvm_middle --test circuit -- --ignored --exact \
      lean_setup_vector
    LEAN_SETUP_TWO_TABLES_OUT="$tmp/sample2" cargo test --release --locked -p leanvm_middle --test circuit -- --ignored \
      --exact lean_setup_vector_of_two_tables
    LEAN_PROVER_OUT="$tmp/prover" cargo test --release --locked -p leanvm_middle --test circuit -- --ignored --exact \
      lean_prover_vector
  )
  step "the deployment's data is the present Rust's"
  for n in 8 128 400; do
    cmp LeanPCS/Spec/Inner/Data/Xmss.lean "$tmp/xmss$n/Xmss.lean"
    cmp LeanPCS/Spec/Inner/Release/Xmss.lean "$tmp/release$n/Xmss.lean"
  done
  for file in middle.graph middle.run middle_d8t.circuit middle_s32.circuit; do
    cmp "Proofs/all/Test/MiddleVectors/Xmss/$file" "$tmp/xmss8/$file"
  done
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
    runner middle-graph-diff Test/MiddleVectors/Xmss/middle.graph Test/MiddleVectors/Xmss/middle.run
    runner pi2-circuit-diff graph Test/MiddleVectors/Xmss/middle.graph Test/MiddleVectors/Xmss/middle_d8t.circuit \
      Test/MiddleVectors/Xmss/middle_s32.circuit
    runner pi2-prover-diff Test/Pi2ProverVectors/example.txt
    runner middle-witness-check xmss
    for n in 8 128 400; do
      runner evm-graph-diff "$tmp/release$n/d8t.evm"
      runner evm-graph-diff "$tmp/release$n/s32.evm"
      runner pi2-differential xmss "$tmp/release$n"
    done
  )
  step "the verifier circuit at a small class and at the capacity, the replay and the rejected cases at 8 signatures"
  python3 Proofs/verifier_circuit/tools/differential.py --capacity "$tmp/xmss8" 30 \
    --replay --guest "$tmp/xmss8" ../target/bench/guests/xmss8.guest
  (
    cd tools
    runner middle-setup-diff sample "$tmp/sample"
    runner middle-setup-diff sample "$tmp/sample2"
    runner middle-setup-diff capacity "$tmp/xmss8" "$tmp/xmss128" "$tmp/xmss400"
    runner middle-prover-diff "$tmp/prover"
    runner pi2-release-check
  )
}

[ $# -gt 0 ] || set -- statement proofs vectors
for part in "$@"; do
  case $part in
    statement | proofs | vectors) "$part" ;;
    *) fail "$part is not one of statement, proofs, vectors" ;;
  esac
done
