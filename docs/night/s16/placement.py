# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
"""docs/night/s16.md §4: can S32's slice row be opened at `t` with 24 values (16 at `t + V_4`, 8 at `t + ω_16 + V_3`,
two claims on `W`) instead of 32?

The verifier reads cell `c ^ role` at a position of role `role` (`pi2::verifier::Spec::of`, relative groups). With the
reads restricted to `S = V_4 ∪ (16 + V_3)`, a role in group `g = (bit 4, bit 3)` of the row reads no cell of group
`g ^ 3`: each role must avoid one whole group of 8 cells, and each group is avoided by the 8 roles of its partner group.
This searches (simulated annealing over the cells' groups, an exact matching of the roles) for such a placement of
S32's `slice` row (`keccak32.rs`: 25 `B` cells, 5 `C[x][z-1]`, ι and a spare; 25 θ roles, 5 column sums, 2 spare) and
its linear `theta` row. Run: `python3 -I docs/night/s16/placement.py slice 10` (or `theta`).

Result (2026-12-23): `theta` places (seed 0); `slice` never does: at best 12 of its 32 roles stay unplaced, so a
split opening of S32 needs another slice gadget (docs/night/s16.md §4)."""

import random
import sys


def items(kind):
    cells = [('B',x,y) for y in range(5) for x in range(5)] + [('P',x) for x in range(5)] + [('I',), ('Z',)]
    roles = []; reads = {}
    def col(c): return {('B',c%5,y) for y in range(5)}
    for y in range(5):
        for x in range(5):
            if kind == 'slice':
                r = col(x-1)|col(x)|col(x+1)|{('B',(x+2)%5,y),('P',(x+1)%5)}
                if x == 1 or (x,y) == (0,0): r.add(('I',))
            else:
                r = col(x-1)|{('B',x,y),('P',(x+1)%5)}
            reads[('T',x,y)] = r
    for x in range(5):
        if kind == 'slice':
            r = col(x)|col(x+1)|col(x+2)
            if x == 0: r.add(('I',))
        else:
            r = col(x)
        reads[('C',x)] = r
    reads[('R',1)] = set(); reads[('R',2)] = set()
    return cells, reads
def matching(allowed, cap=8):
    # roles -> groups with capacity: simple augmenting paths
    roles = list(allowed)
    assign = {}
    load = {g: [] for g in range(4)}
    def try_role(r, seen):
        for g in allowed[r]:
            if g in seen: continue
            seen.add(g)
            if len(load[g]) < cap:
                load[g].append(r); assign[r] = g; return True
            for r2 in list(load[g]):
                if try_role_excl(r2, seen, g):
                    load[g].remove(r2); load[g].append(r); assign[r] = g; return True
        return False
    def try_role_excl(r, seen, avoid):
        for g in allowed[r]:
            if g == avoid or g in seen: continue
            seen.add(g)
            if len(load[g]) < cap:
                load[g].append(r); assign[r] = g; return True
            for r2 in list(load[g]):
                if try_role_excl(r2, seen, g):
                    load[g].remove(r2); load[g].append(r); assign[r] = g; return True
        return False
    n = 0
    for r in sorted(roles, key=lambda r: len(allowed[r])):
        if try_role(r, set()): n += 1
    return n, assign
def score(cells, reads, grp):
    allowed = {r: [g for g in range(4) if not any(grp[c] == g ^ 3 for c in rd)] for r, rd in reads.items()}
    n, assign = matching(allowed)
    return len(reads) - n, assign
def search(kind, seed):
    random.seed(seed)
    cells, reads = items(kind)
    order = cells[:]; random.shuffle(order)
    grp = {c: i // 8 for i, c in enumerate(order)}
    best, _ = score(cells, reads, grp)
    T = 2.0
    for it in range(20000):
        a, b = random.sample(cells, 2)
        if grp[a] == grp[b]: continue
        grp[a], grp[b] = grp[b], grp[a]
        s, assign = score(cells, reads, grp)
        if s <= best or random.random() < pow(2.718, (best - s) / T):
            best = s
            if s == 0: return grp, assign
        else:
            grp[a], grp[b] = grp[b], grp[a]
        T = max(0.05, T * 0.9995)
    return None, best
kind = sys.argv[1]
for seed in range(int(sys.argv[2])):
    g, a = search(kind, seed)
    if g is not None:
        print(kind, 'FOUND seed', seed)
        for G in range(4):
            print(' group', G, 'cells', [c for c in g if g[c] == G], 'roles', [r for r in a if a[r] == G])
        break
    else:
        print(kind, 'seed', seed, 'best unmatched', a)
