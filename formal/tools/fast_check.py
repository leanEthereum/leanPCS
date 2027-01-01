# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
#
# `python3 -I formal/tools/fast_check.py FORMAL RUNNER.c…`, after a build: whether each runner's compiled code, from its
# `main`, reaches one of the statement's slow definitions (`K`'s bit-by-bit product, `E`'s product and inverses through
# it, the Keccak round as loops, `mleA` and `multilinearEval` as the statement compiles them) or `Fast.Field`'s
# `K.mulFast` (leanVM's package `fast`), which `Test/Fast/Field.lean` replaces: the calls are read off the C the
# build wrote (`.lake/build/ir` of `FORMAL/Proofs/all` and of its packages, the modules that have a source), and a
# path to each such leaf is printed. The runners' C files are `formal/Proofs/all/.lake/build/ir/Test/*.c`.
import json, os, re, sys
formal = sys.argv[1]
slow = re.compile(r'^(lp_spec_LeanVM_Parameters_K_clmul|lp_spec_LeanVM_Parameters_K_mul|lp_fast_LeanVM_Fast_Field_K_mulFast|lp_fast_LeanVM_Fast_Field_K_mulNibbles|lp_spec_LeanVM_Semantics_Keccak_round|lp_spec_LeanVM_Semantics_Keccak_linear|lp_spec_LeanVM_Semantics_keccakF1600|lp_spec_LeanVM_Parameters_E_mul|lp_spec_LeanVM_Parameters_K_inv|lp_spec_LeanVM_Parameters_E_inv|lp_spec_LeanVM_Prover_mleA|lp_spec_LeanVM_Protocol_Verifier_multilinearEval)(_|$)')
fn_re = re.compile(r'^(?:LEAN_EXPORT |static )?[a-z_ \*0-9]+?\b((?:lp|l)_[A-Za-z0-9_]+|_lean_main)\(([^;]*)\)\s*\{\s*$')
sym_re = re.compile(r'\b((?:lp|l)_[A-Za-z0-9_]+)\b')
runners = set(os.path.abspath(r) for r in sys.argv[2:])
perfile = {}
# The packages of `Proofs/all`'s manifest that are paths or clones of leanVM, not the other git dependencies.
build = os.path.join(formal, 'Proofs/all')
manifest = json.load(open(os.path.join(build, 'lake-manifest.json')))
pkgs = [build] + [os.path.join(build, p['dir']) if p['type'] == 'path' else
                  os.path.join(build, manifest['packagesDir'], p['name'].strip('«»'), p['subDir'] or '')
                  for p in manifest['packages']
                  if p['type'] == 'path' or p['url'] == 'https://github.com/leanEthereum/leanVM']
for root, _, files in (w for pkg in pkgs for w in os.walk(os.path.join(pkg, '.lake/build/ir'))):
    pkg, mod = root.split('/.lake/build/ir')
    for f in files:
        if not f.endswith('.c'): continue
        rel = (mod + '/' + f[:-2]).lstrip('/')
        if not (os.path.exists(os.path.join(pkg, rel + '.lean')) or os.path.exists(os.path.join(pkg, '..', rel + '.lean'))):
            continue
        path = os.path.abspath(os.path.join(root, f)); d = {}
        cur = None
        for line in open(path, errors='replace'):
            if cur is None:
                m = fn_re.match(line)
                if m: cur = m.group(1); body = []; depth = 1
                continue
            depth += line.count('{') - line.count('}')
            if depth <= 0:
                d.setdefault(cur, set()).update(s for s in sym_re.findall(''.join(body)) if s != cur); cur = None
            else: body.append(line)
        perfile[path] = d
def check(runner):
    defs = {}
    for p, d in perfile.items():
        if p in runners and p != runner: continue
        if os.path.dirname(p).endswith('/Test') and p != runner and os.path.basename(p)[:-2] in ('Fast',): continue
        for k, v in d.items(): defs.setdefault(k, set()).update(v)
    root = '_lean_main'
    parent = {root: None}; queue = [root]; found = []
    while queue:
        n = queue.pop(0)
        if slow.match(n):
            path = [n]
            while parent[path[-1]]: path.append(parent[path[-1]])
            found.append(' < '.join(re.sub(r'___at___00\w*', '', x) for x in path[:9])); continue
        for c in defs.get(n, ()):
            if c not in parent: parent[c] = n; queue.append(c)
    return found
for r in sorted(runners):
    paths = check(r)
    print(f'{os.path.basename(r)}: {len(paths)} slow leaves reached')
    for p in paths[:8]: print('   ', p[:400])
