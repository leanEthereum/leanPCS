#!/usr/bin/env bash
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
#
# The proofs' conventions, checked on the sources alone (no build; bash, grep, awk): run `formal/tools/lint.sh`.
# It checks every Lean file of `Spec/`, `Security/` and `Proofs/`, and fails on
#   * `sorry`, `admit`, `native_decide`, `+native`, `bv_decide`, `unsafe`, `implemented_by`, `extern`,
#     `Lean.ofReduceBool`, `debug.skipKernelTC`, an `axiom` declaration;
#   * an option the allow-list `tools/lint-allow.txt` does not grant (lines `FILE<TAB>WHAT<TAB>REASON`, `FILE` a path
#     from `formal/`, `DIR/` for the files under a directory, or `*` for every file): `maxHeartbeats`
#     (`set_option maxHeartbeats`, `synthInstance.maxHeartbeats`) or `maxRecDepth`, scoped or not (`WHAT` the option);
#     a `set_option` for the whole file, not scoped by `in` (`WHAT` the option's name); `import all` (`WHAT`
#     `import all`); a line over 120 columns, in characters (`WHAT` `long lines`: generated data);
#   * a `set_option` without its reason: a `--` comment on its line or the line above (or above the `set_option` it
#     follows);
#   * a leftover of interactive work: `exact?`, `apply?`, `rw?`, `simp?`, `simp_all?`, `aesop?`,
#     `show_term`, `#exit`, `dbg_trace`, `trace_state`, `set_option trace.…`, `set_option profiler`;
#   * `#print axioms` without `#guard_msgs in` before it, or outside a package's `Axioms.lean`, `EipFormal.lean` and
#     the runners (`Test/`);
#   * a proof package without its axiom audit: `<Root>/Axioms.lean` running `#audit_axioms <Root>`, a root of the
#     library `<Root>` in the package's `lakefile.toml` (so that `lake build <Root>` runs it), and loading every
#     module of the package (`<Root>.lean` and `<Root>/…`): imported by it, or publicly by a module it loads (a
#     module reached only through a private import further down is not loaded, and the audit would not see it);
#   * two different `rev`s of leanVM in `Cargo.toml` and the lakefiles (Lake keeps one of them and gives no error).
# Comments and string literals are ignored. Non-terminal `simp` is the build's to reject: every proof package of this
# repository sets Mathlib's `linter.flexible`, and warnings are errors.
set -u
cd "$(dirname "$0")/.." || exit 2

files=$(find Spec Security Proofs -name '*.lean' -not -path '*/.lake/*') || exit 2
files=$(printf '%s\n' "$files" | sort)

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
# A regex grep rejects (status 2: BSD grep refuses an empty alternative, say) fails the lint, never skips the check.
check() {  # check NAME REGEX [EXCEPT: a regex of the `FILE:LINE:` prefixes left out]
  local hits
  hits=$(printf '%s\n' "$code" | grep -E "^[^:]+:[0-9]+:($2)")
  if [ $? -gt 1 ]; then echo "== $1: grep rejected the check's regex"; fail=1; return; fi
  if [ -n "${3:-}" ] && [ -n "$hits" ]; then
    hits=$(printf '%s\n' "$hits" | grep -Ev "^($3)")
    if [ $? -gt 1 ]; then echo "== $1: grep rejected the exception's regex"; fail=1; return; fi
  fi
  if [ -n "$hits" ]; then
    printf '%s\n' "== $1" "$hits"
    fail=1
  fi
}

check "sorry, admit, native code or the kernel bypassed" \
  '(.*[^A-Za-z0-9_.?])?(sorry|admit|native_decide|bv_decide|unsafe|implemented_by|extern)([^A-Za-z0-9_?]|$)|.*(ofReduceBool|skipKernelTC|\+native)'
check "an axiom declared" ' *(@\[[^]]*\] *)?(private |protected |noncomputable |unsafe )*axiom '
# The allow-list: `FILE<TAB>WHAT` pairs (`*` for every file).
allow=$(grep -v '^#' tools/lint-allow.txt | grep -v '^ *$' | awk -F'\t' 'NF < 3 || $3 == "" { print "lint-allow.txt: no reason: " $0 > "/dev/stderr" } { print $1 "\t" $2 }')
granted() {  # granted FILE WHAT: an entry for FILE, for a directory holding it (`DIR/`) or for every file (`*`)
  local d=$1
  printf '%s\n' "$allow" | grep -qxF -e "$1	$2" -e "*	$2" && return 0
  while [ "${d%/*}" != "$d" ]; do
    d=${d%/*}
    printf '%s\n' "$allow" | grep -qxF "$d/	$2" && return 0
  done
  return 1
}
# `deny` ends a pipeline, so runs in a subshell: it records a failure in a file, read at the end.
denied=$(mktemp) || exit 2
trap 'rm -f "$denied"' EXIT
deny() {  # deny TITLE < lines `FILE:LINE:WHAT:TEXT`: those the allow-list does not grant
  local out="" f l w t
  while IFS=: read -r f l w t; do
    granted "$f" "$w" || out="$out$f:$l: $t"$'\n'
  done
  if [ -n "$out" ]; then printf '%s\n' "== $1" "${out%$'\n'}"; echo "$1" >> "$denied"; fi
}
printf '%s\n' "$code" | awk -F: '{ t = $0; sub(/^[^:]+:[0-9]+:/, "", t) }
  t ~ /maxHeartbeats/ { print $1 ":" $2 ":maxHeartbeats:" t }' | deny "a heartbeat override"
printf '%s\n' "$code" | awk -F: '{ t = $0; sub(/^[^:]+:[0-9]+:/, "", t) }
  t ~ /maxRecDepth/ { print $1 ":" $2 ":maxRecDepth:" t }' | deny "a maxRecDepth override"
# A `set_option` for the whole file: at the start of a line, not followed by `in` (on its line or the next).
printf '%s\n' "$code" | awk -F: '
  function flush() { if (pend != "" && t !~ /^[ \t]*in([ \t]|$)/) print pend; pend = "" }
  { t = $0; sub(/^[^:]+:[0-9]+:/, "", t) }
  t ~ /^[ \t]*$/ { next }
  { flush() }
  t ~ /^set_option / && t !~ /[ \t]in[ \t]*$/ { split(t, w, /[ \t]+/); pend = $1 ":" $2 ":" w[2] ":" t }
  END { t = ""; flush() }' | grep -v 'maxHeartbeats\|maxRecDepth' | deny "a set_option for the whole file"
printf '%s\n' "$code" | awk -F: '{ t = $0; sub(/^[^:]+:[0-9]+:/, "", t) }
  t ~ /^[ \t]*(public[ \t]+)?(meta[ \t]+)?import[ \t]+all[ \t]/ { print $1 ":" $2 ":import all:" t }' | deny "import all"
# Every `set_option` has its reason: a comment on its line or above it.
noreason=$(awk '
  FNR == 1 { prev = "" }
  /^[ \t]*set_option / && $0 !~ /--/ && prev !~ /^[ \t]*(--|set_option )/ { print FILENAME ":" FNR ": " $0 }
  $0 !~ /^[ \t]*$/ { prev = $0 }' $files)
if [ -n "$noreason" ]; then printf '%s\n' "== a set_option without a reason (a -- comment on its line or above)" "$noreason"; fail=1; fi
# Lines over 120 columns, counted in characters (UTF-8 continuation bytes left out), comments and strings included:
# one report a file, with its first such line.
LC_ALL=C awk '
  { t = $0; gsub(/[\200-\277]/, "", t) }
  length(t) > 120 { n[FILENAME]++; if (!(FILENAME in first)) first[FILENAME] = FNR }
  END { for (f in n) print f ":" first[f] ":long lines:" n[f] " lines over 120 columns" }' $files | sort |
  deny "a line over 120 columns"
check "a leftover of interactive work" '(.*[^A-Za-z0-9_])?(exact\?|apply\?|rw\?|simp\?|simp_all\?|aesop\?|show_term|#exit|dbg_trace|trace_state)|.*set_option (trace\.|profiler)'
bare=$(printf '%s\n' "$code" | awk -F: '
  { t = $0; sub(/^[^:]+:[0-9]+:/, "", t) }
  t ~ /#print axioms/ && t !~ /#guard_msgs/ && prev !~ /#guard_msgs( |\(.*\))* *in *$/ { print $1 ":" $2 ": " t }
  { prev = t }')
if [ -n "$bare" ]; then printf '%s\n' "== #print axioms without #guard_msgs" "$bare"; fail=1; fi
check "#print axioms outside an Axioms.lean (one audit a package: #audit_axioms)" \
  '.*#print axioms' 'Proofs/[a-z0-9_]+/[A-Za-z0-9]+/Axioms[.]lean:|Proofs/all/EipFormal[.]lean:|Proofs/all/Test/'

# Each proof package's axiom audit: present, a root of its library, importing every module of the package.
for lake in Proofs/*/lakefile.toml; do
  dir=${lake%/lakefile.toml}
  root=$(awk -F'"' '/^\[\[lean_lib\]\]/ { getline; print $2; exit }' "$lake")
  audit="$dir/$root/Axioms.lean"
  if ! grep -qE "^#audit_axioms $root( |$)" "$audit" 2>/dev/null; then
    echo "== $dir: no axiom audit ($audit running #audit_axioms $root)"; fail=1; continue
  fi
  if ! grep -qxF "roots = [\"$root\", \"$root.Axioms\"]" "$lake"; then
    echo "== $lake: the library $root does not build its audit (roots = [\"$root\", \"$root.Axioms\"])"; fail=1
  fi
  unaudited=$(awk -v dir="$dir/" -v start="$root.Axioms" '
    FNR == 1 { m = substr(FILENAME, length(dir) + 1); sub(/[.]lean$/, "", m); gsub("/", ".", m); mods[m] = 1 }
    /^[ \t]*(public[ \t]+)?(meta[ \t]+)?import[ \t]/ {
      n = split($0, w, /[ \t]+/); edge[m] = edge[m] " " w[n]
      if ($0 ~ /^[ \t]*public[ \t]/) pub[m] = pub[m] " " w[n]
    }
    END {
      seen[start] = 1; n = split(edge[start], d, " "); for (i = 1; i <= n; i++) todo[d[i]] = 1
      k = 1
      while (k > 0) {
        k = 0
        for (x in todo) { delete todo[x]; if (x in seen) continue; seen[x] = 1; k = 1
          n = split(pub[x], d, " "); for (i = 1; i <= n; i++) if (!(d[i] in seen)) todo[d[i]] = 1 }
      }
      for (m in mods) if (!(m in seen)) print m
    }' $(find "$dir/$root" "$dir/$root.lean" -name '*.lean') | sort)
  if [ -n "$unaudited" ]; then printf '%s\n' "== $audit does not load (import them, or publicly through a module it loads)" "$unaudited"; fail=1; fi
done

# One revision of leanVM: each `rev` of a leanVM requirement in `Cargo.toml` and the lakefiles is the same.
revs=$( { grep 'git = "https://github.com/leanEthereum/leanVM"' ../Cargo.toml | grep -o 'rev = "[^"]*"'
  find . -name lakefile.toml -not -path '*/.lake/*' -not -path './.packages/*' -exec awk '
    FNR == 1 || /^\[/ { if (g) print r; g = 0; r = "" }
    /^git = "https:\/\/github.com\/leanEthereum\/leanVM"/ { g = 1 }
    /^rev = / { r = $0 }
    END { if (g) print r }' {} + ; } | sort -u)
if [ "$(printf '%s\n' "$revs" | grep -c .)" -ne 1 ]; then printf '%s\n' "== leanVM not at one rev (Cargo.toml, lakefile.toml)" "$revs"; fail=1; fi

if [ -s "$denied" ]; then fail=1; fi
if [ $fail -eq 0 ]; then echo "lint: $(echo "$files" | wc -l | tr -d ' ') files clean"; fi
exit $fail
