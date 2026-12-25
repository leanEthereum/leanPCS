#!/usr/bin/env bash
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
#
# The proofs' conventions, checked on the sources alone (no build; bash, grep, awk): run `formal/tools/lint.sh`.
# It checks this repository's Lean files, not the vendored ones (`formal/VENDORED.md`), and fails on
#   * `sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `debug.skipKernelTC`, an `axiom` declaration;
#   * a `maxHeartbeats` override (`set_option maxHeartbeats`, `synthInstance.maxHeartbeats`) outside the files
#     `tools/lint-allow.txt` lists;
#   * a leftover of interactive work: `exact?`, `apply?`, `rw?`, `simp?`, `simp_all?`, `aesop?`,
#     `show_term`, `#exit`, `dbg_trace`, `trace_state`, `set_option trace.…`, `set_option profiler`;
#   * `#print axioms` without `#guard_msgs in` before it.
# Comments and string literals are ignored. Non-terminal `simp` is the build's to reject: every proof package of this
# repository sets Mathlib's `linter.flexible`, and warnings are errors.
set -u
cd "$(dirname "$0")/.." || exit 2

vendored='^(Spec/(Field|Keccak|LeanIsa|LeanVm)\.lean|Spec/(Verifier|Prover|Schemes)/|Security/(Probability|LeanPcs|CostMachine|LeanVmSoundness|LeanVmCompleteness)\.lean|Proofs/(common|fast|lean_vm)/)'
files=$(find Spec Security Proofs -name '*.lean' -not -path '*/.lake/*' | sed 's|^\./||' | grep -Ev "$vendored" | sort)

# Each file without its comments and string literals (nested block comments, line comments), as `path:line:text`.
strip() {
  awk '
    FNR == 1 { depth = 0 }
    {
      out = ""; s = $0; i = 1; n = length(s); instr = 0
      while (i <= n) {
        c = substr(s, i, 1); c2 = substr(s, i, 2)
        if (depth > 0) {
          if (c2 == "/-") { depth++; i += 2; continue }
          if (c2 == "-/") { depth--; i += 2; continue }
          i++; continue
        }
        if (instr) {
          if (c == "\\") { i += 2; continue }
          if (c == "\"") instr = 0
          i++; continue
        }
        if (c2 == "/-") { depth = 1; i += 2; continue }
        if (c2 == "--") break
        if (c == "\"") { instr = 1; out = out "\"\""; i++; continue }
        if (c == "'"'"'" && substr(s, i + 2, 1) == "'"'"'") { i += 3; continue }
        out = out c; i++
      }
      print FILENAME ":" FNR ":" out
    }' "$@"
}

code=$(strip $files)
fail=0
check() {  # check NAME REGEX
  local hits
  hits=$(printf '%s\n' "$code" | grep -E "^[^:]+:[0-9]+:($2)")
  if [ -n "$hits" ]; then
    printf '%s\n' "== $1" "$hits"
    fail=1
  fi
}

check "sorry, admit, native_decide or the kernel bypassed" '(|.*[^A-Za-z0-9_.?])(sorry|admit|native_decide)([^A-Za-z0-9_?]|$)|.*(ofReduceBool|skipKernelTC)'
check "an axiom declared" ' *(@\[[^]]*\] *)?(private |protected |noncomputable |unsafe )*axiom '
allowed=$(grep -v '^#' tools/lint-allow.txt | cut -f1 | sed 's/[.]/[.]/g; s/^/^/; s/$/:/' | paste -sd'|' -)
hits=$(printf '%s\n' "$code" | grep -E '^[^:]+:[0-9]+:.*maxHeartbeats' | grep -Ev "${allowed:-^$}")
if [ -n "$hits" ]; then printf '%s\n' "== a heartbeat override" "$hits"; fail=1; fi
check "a leftover of interactive work" '(|.*[^A-Za-z0-9_])(exact\?|apply\?|rw\?|simp\?|simp_all\?|aesop\?|show_term|#exit|dbg_trace|trace_state)|.*set_option (trace\.|profiler)'
bare=$(printf '%s\n' "$code" | awk -F: '
  { t = $0; sub(/^[^:]+:[0-9]+:/, "", t) }
  t ~ /#print axioms/ && t !~ /#guard_msgs/ && prev !~ /#guard_msgs( |\(.*\))* *in *$/ { print $1 ":" $2 ": " t }
  { prev = t }')
if [ -n "$bare" ]; then printf '%s\n' "== #print axioms without #guard_msgs" "$bare"; fail=1; fi

if [ $fail -eq 0 ]; then echo "lint: $(echo "$files" | wc -l | tr -d ' ') files clean"; fi
exit $fail
