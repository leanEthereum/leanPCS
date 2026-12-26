# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
"""Soundness of pi1-rec4, the univariate PIOP of docs/pi1.md on the Keccak VM (the recursion's inner proof), round by
round with each of its two proof commitments read as two words, as the Lean charges them (the level-0 lists for
comparison), and the sizes of its commitments, at the workloads of crates/leanvm/statement/src/shapes.rs (the
reference: 128 signatures; the benchmark: 8).

    python3 -I params/leanvm_univariate_params.py

Each challenge's error is the Schwartz-Zippel bound of the polynomial it must avoid. Each commitment's out-of-domain
answer singles out one element of its level-0 list before the challenges drawn after it, so a challenge is charged
over two words a commitment (that element, in each of the word's two readings: the Lean's `listB = 2`), plus a
query's out-of-domain events (`ood_term`); for comparison, the same rounds charged over the lists: L1 (C1's list)
for those drawn after C1 and before C2, L1 L2 after C2. The setup commitment F is computed by anyone from the program
(L = 1). The lists are leanPCS's level-0 lists by stack variables (`LIST_HI`: leanerVM's `listHi` bound at the
level's slack; `JL`: the Johnson list leanPCS's parameter search uses), its openings at 2^-160 a query (docs/pcs.md).

As the code states them (crates/leanvm/univariate/src/verifier.rs; tables, flushes and counters from
crates/leanvm/statement/src/layout.rs):
- every degree at t is taken with each quotient's committed capacity (`verifier::chunks`, the third chunk rounded up
  to a power of two), sized for the height's fewest rows 2^(r-1) + 1 (docs/pi1.md), since a cheating prover fills
  the whole capacity;
- a table's leaf identity is checked times Z_act(t), whose degree is the prover's row count (at most 2^r);
- the heap's blocks are `heap.rs`'s, the unused blocks included, each an identity of degree < 2^r;
- the bus's polynomial has degree 16 a tuple in (c, beta) (alpha = (c, c^2, c^4, c^8)), with every table full (the
  counts are the prover's); the leaves and the root multiply out to the two sides' products being equal, so a row
  whose pull and push fingerprints both vanish is a root of their difference, inside that bound;
- rho combines each commitment's relations (C1, C2, F) separately, one power of rho a relation;
- Flock on the Keccak-f block (crates/leanvm/flock/src/keccak.rs, docs/pi1.md): log_n = 17 + h_SHA3, a univariate
  skip of 3, seven fixed zerocheck coordinates then the drawn ones (the squares of one), the lincheck's 11 rounds, the
  slices sent and the terminal computed from the block's structure (no matrix committed, no claim), the ring map in
  tower order (6/|E|, crates/leanvm/statement/src/ring_tower.rs);
- several challenges are drawn from one Keccak-f (`Channel::sample_wide`): alpha's c, beta, gamma and the zerocheck's
  c from one query; t and the ring map's f_0 .. f_3 (after C2's commitment) from one; rho, lambda and f_4, f_5 from
  one. A query's error is then the sum of its challenges' errors, each over the lists of the latest commitment before
  it (the ring map's whole 6/|E| charged to both of its queries);
- the batching sumcheck runs two variables a round (degree 8), its challenges whole elements of E, as every other
  round's.

The figure printed is the rounds alone, not a security level: -log2 of a query's error, the weakest round after its
lists plus the openings' 2^-160 (`rounds_bits`), the rounds summed printed too (the interactive protocol's error). It
has no term for the transcript's collisions (the chain with a 40-byte state, `evm_link::chain`: `(Q + 2^41)^2 / 2^313` in the
Lean's `Security.Pi1.ksBound`, 155.98 bits with its rounds summed), the worst case over every adversary and every number
of calls T as -log2 sup eps/T (formal/README.md).
"""
from fractions import Fraction
import math

LOGQ = 192  # |E| = 2^192

# leanVM 42422001's five tables and the Keccak VM's SHA3 (layout.rs): per flush, the degree in the columns of its pull
# and push tuples (2 for an address fp*o or a product, 1 otherwise; `verifier::tuple_degree`); the counters; the
# factor columns sent (`verifier::factor_columns`); the fingerprints sent (`verifier::table_part`: a pull with an
# unsent column, a push that differs from its pull by one); the columns; the table's own constraints.
TABLES = {
    "XOR": dict(pull=[1, 1, 2, 2, 2], push=[1, 1, 2, 2, 2], counters=4, factors=2, fingerprints=4, width=15),
    "MUL": dict(pull=[1, 1, 2, 2, 2], push=[1, 1, 2, 2, 2], counters=4, factors=5, fingerprints=4, width=15),
    "SET": dict(pull=[1, 1, 2], push=[1, 1, 2], counters=2, factors=2, fingerprints=2, width=8),
    "DEREF": dict(pull=[1, 1, 2, 2, 2], push=[1, 1, 2, 2, 2], counters=4, factors=5, fingerprints=4, width=15),
    "JUMP": dict(pull=[1, 1, 2, 2, 2], push=[2, 1, 2, 2, 2], counters=4, factors=3, fingerprints=6, width=14,
                 constraints=2),
    # the state step, the bytecode read, 13 cells read and 13 written (each at fp * o, degree 2)
    "SHA3": dict(pull=[1, 1] + [2] * 26, push=[1, 1] + [2] * 26, counters=27, factors=2, fingerprints=27, width=86,
                 lanes=50),
}

# The workloads (shapes.rs): rows per table in the order above, memory cells used. Memory 2^ceil(log2 cells).
WORKLOADS = {
    8: ([2630, 3289, 2066, 3112, 1095, 1122], 65_536),  # the trace of keccak8_rec4.txt: memory 2^16
    32: ([6956, 9877, 6578, 9652, 3995, 4440], 184_479),
    128: ([24260, 36229, 24626, 35812, 15509, 17712], 721_598),
    400: ([73288, 110893, 75762, 109932, 48157, 55316], 2_243_324),
    1000: ([181438, 275593, 188562, 273432, 120085, 138266], 5_600_312),
}
REFERENCE = 128
LOG_BYTECODE = 18  # the aggregation program, 2^17.54 instructions
FLOCK_LOG_SIZE = 17  # a Keccak-f block's slots: one permutation a SHA3 row, 2^11 words of q_flock
FLOCK_SKIP = 3
FLOCK_FIXED = 7  # leanVM's fixed zerocheck coordinates
PACKING = 6
QFLOCK_ROW_BITS = FLOCK_LOG_SIZE - PACKING  # 11: q_flock's words a SHA3 row, and the lincheck's rounds
LINCHECK_ROUNDS = QFLOCK_ROW_BITS
RING_MAP = 6

# leanPCS's level-0 lists, by stack variables, from leanPCS's own parameter search (leanVM 7ded2a60,
# crates/lean_pcs/verifier/tests/whir_table/search.rs, ported; it reproduces leanPCS's WHIR_QUERIES and
# WHIR_FOLD_GRINDING at rate 1/2): `LIST_HI` = floor(1 / (2 eta sqrt(rho))) at the level's slack (leanerVM's bound,
# what a Lean port would charge) and the Johnson list `JL` its search uses. Every verifier message of an opening is at
# 2^-160, charged once a query.
LIST_HI = {16: 933, 17: 2073, 18: 716, 19: 748, 20: 792, 21: 816, 22: 821, 23: 824, 24: 825, 25: 414, 26: 414,
           27: 414, 28: 277, 29: 277, 30: 208, 31: 167, 32: 139}
JL = {16: 194, 17: 429, 18: 148, 19: 155, 20: 164, 21: 169, 22: 170, 23: 171, 24: 171, 25: 86, 26: 86, 27: 86,
      28: 58, 29: 58, 30: 43, 31: 35, 32: 29}
EPS_OPEN = Fraction(1, 2 ** 160)
# The out-of-domain answer: each commitment carries its polynomial's value at a point drawn from its root, which singles
# out one element of its list; the rounds are then charged as the Lean charges them, over two words a commitment (the
# survivor in each of two readings of the word, the Lean's `listB = 2`) (`OOD`), plus, a query, the chance
# that a fresh coordinate makes two list elements agree (`C(L, 2)` values) or one fit an answer already named (`L`
# values), with leanPCS's Johnson lists `JL` (the Lean's `Pi1.Sound.Chain.collBad`, `lateBad`).
OOD = "ood"


def log2_ceil(x):
    return max(0, (x - 1).bit_length())


def chunks(count):
    """verifier::chunks: at most three powers of two covering `count` coefficients."""
    sizes, left = [], count
    while left > 0:
        top = left.bit_length() - 1
        if len(sizes) == 2 and left != 1 << top:
            sizes.append(top + 1)
            break
        sizes.append(top)
        left -= 1 << top
    return sizes


def capacity(count):
    return sum(1 << e for e in chunks(count))


def degree(plus, minus):
    """verifier::degree: saturating."""
    return max(0, plus - minus)


def least_rows(r):
    return 0 if r == 0 else (1 << (r - 1)) + 1


def heap_blocks(lm, lb, heights):
    """heap.rs: the used blocks largest first (memory, bytecode, then the tables in order), then aligned unused ones."""
    used = [("memory", lm, 0), ("bytecode", lb, 1)] + [(name, h, 2 + i) for i, (name, h) in enumerate(zip(TABLES, heights))]
    used.sort(key=lambda b: (-b[1], b[2]))
    total = sum(1 << r for _, r, _ in used)
    d = (total - 1).bit_length()
    base = 1 << d
    blocks, offset = [], 0
    for name, r, _ in used:
        blocks.append((name, r))
        offset += 1 << r
    while offset < base:
        r = (offset & -offset).bit_length() - 1
        while offset + (1 << r) > base:
            r -= 1
        blocks.append(("unused", r))
        offset += 1 << r
    return d + 1, blocks


def stack_vars(words, floor=16):
    """StackLayout::new: the placed words' log2 (rounded up), at least `floor` (16: leanPCS's smallest stack)."""
    return max(floor, log2_ceil(max(math.ceil(words), 2)))


def analyse(xmss):
    rows, cells = WORKLOADS[xmss]
    lm, lb = log2_ceil(cells), LOG_BYTECODE
    heights = [log2_ceil(r) for r in rows]
    h_sha3 = heights[-1]
    r_w = max(heights + [lm])
    h, blocks = heap_blocks(lm, lb, heights)
    # The identities at t, by degree.
    ids = {"tree": 1 << (h + 1)}
    c2_words = 3 * ((1 << h) + (1 << h) + 1)  # T, Q_tree's two chunks; E-valued, three K-limbs each
    caps = {}
    for name, r in blocks:
        n = 1 << r
        if name == "unused":
            ids[f"unused 2^{r}"] = n - 1
            continue
        if name in ("memory", "bytecode"):
            # R D_fin + w_r Q = D_init: the fingerprints have degree n - 1 (the setup's addresses, the final counts)
            cap = capacity(degree(2 * (n - 1), n) + 1)
            ids[f"leaf {name}"] = max(2 * (n - 1), n + cap - 1)
        else:
            t = TABLES[name]
            pull_deg, push_deg = 1 + sum(t["pull"]), sum(t["push"])  # the pull side carries R
            cap = capacity(degree(max(pull_deg, push_deg) * (n - 1) + (n - least_rows(r)), n) + 1)
            # R (P_pull w_r + Z_act^2) + Q w_r Z_act = P_push w_r + Z_act^2, deg Z_act <= n
            ids[f"leaf {name}"] = max(pull_deg * (n - 1) + n, 3 * n - 1, cap - 1 + 2 * n, push_deg * (n - 1) + n)
        caps[name] = cap
        c2_words += 3 * cap
    # Q_W (C1-only constraints lifted to V_{r_W}, batched by gamma): its degree as verifier.rs sizes it, and the
    # lifted constraints' degrees.
    qd, lifted, constraints = 0, 0, 0
    for (name, t), r in zip(TABLES.items(), heights):
        n = 1 << r
        lift = (1 << r_w) - n
        if t.get("constraints"):  # JUMP: b + v_cond w, v_cond (b + 1)
            qd = max(qd, degree(n, 2))
            lifted = max(lifted, 2 * (n - 1) + lift)
            constraints += t["constraints"]
        qd = max(qd, degree((n - 1) * (1 + t["counters"]), n))  # z_T prod c_j + 1, on every row
        lifted = max(lifted, (n - 1) * (1 + t["counters"]) + lift)
        constraints += 1
        if t.get("lanes"):  # copy_j - l_j(y(t)), l_j of degree <= r 2^(r-1)
            qd = max(qd, degree(r * (n // 2), n))
            lifted = max(lifted, max(n - 1, r * (n // 2)) + lift)
            constraints += t["lanes"]
    qd = max(qd, degree(1 << lm, 3))  # the public input: (mem_k - I_k) w_{r_W} / w_1, three limbs
    lifted = max(lifted, (1 << lm) - 1 + (1 << r_w) - 2)
    constraints += 3
    cap_w = capacity(qd + 1)
    c2_words += 3 * cap_w
    ids["Q_W"] = max(lifted, (1 << r_w) + cap_w - 1)
    # C1: q_flock (values, 2^11 words a SHA3 row), every column and one inverse a table, memory (3 limbs and the
    # final count), the bytecode's final count.
    c1_words = (1 << (h_sha3 + QFLOCK_ROW_BITS)) + sum((t["width"] + 1) << r for t, r in zip(TABLES.values(), heights)) \
        + (4 << lm) + (1 << lb)
    setup_words = (1 << (lb + 4)) + (1 << lm)  # the bytecode's 16 tuple slots, the memory's addresses
    # The bus: tuples a side, every table full, the memory, the bytecode, the boundary.
    side = sum(len(t["pull"]) << r for t, r in zip(TABLES.values(), heights)) + (1 << lm) + (1 << lb) + 1
    # The relations on each commitment (`Relations::combine`, by rho).
    c1_rel = sum(t["counters"] + t["factors"] + t["fingerprints"] for t in TABLES.values()) + 2 + 1 + 1 + 1
    c2_rel = 1 + 1 + 1 + len(blocks) + 1
    setup_rel = 2
    log_n = FLOCK_LOG_SIZE + h_sha3
    s1, s2, s3 = stack_vars(c1_words), stack_vars(c2_words), stack_vars(setup_words)
    return dict(xmss=xmss, lm=lm, heights=heights, h=h, blocks=blocks, ids=ids, caps=caps, cap_w=cap_w, qd=qd,
                constraints=constraints, c1=c1_words, c2=c2_words, setup=setup_words, s1=s1, s2=s2, s3=s3,
                side=side, rel=dict(C1=c1_rel, C2=c2_rel, setup=setup_rel), log_n=log_n,
                batch_vars=max(s1, s2, s3), values=values_at_t())


def values_at_t():
    """docs/pi1.md: counters, factors and fingerprints; memory 3, bytecode 2; T(t), Q_W(t)."""
    return sum(t["counters"] + t["factors"] + t["fingerprints"] for t in TABLES.values()) + 3 + 2 + 2


def lists(a, table=None):
    if table == OOD:
        return 2, 2
    table = LIST_HI if table is None else table
    return table.get(a["s1"]), table.get(a["s2"])


def ood_term(stacks):
    """A query's out-of-domain events over commitments of the given stack variables: `(C(L, 2) + L) n / |E|`."""
    return sum(err((math.comb(JL[s], 2) + JL[s]) * s, LOGQ) for s in stacks)


def rounds(a, l1, l2):
    """pi1-rec4's rounds: (label, error numerator, log2 of the field it is over, how many such rounds, the lists'
    union). Each round's error is numerator / 2^bits; a row of several rounds has that error each. One query a wide
    draw: its error is its challenges' summed (`Channel::sample_wide`)."""
    drawn = a["log_n"] - FLOCK_SKIP - FLOCK_FIXED
    k = FLOCK_SKIP
    out = [
        ("α's c, β, γ, the zerocheck's c: one Keccak-f (bus, γ, the drawn coordinates)",
         16 * a["side"] + a["constraints"] - 1 + (1 << drawn) - 1, LOGQ, 1, l1),
        (f"Flock: the skip's z (k = {k})", (1 << (k + 1)) - 1, LOGQ, 1, l1),
        (f"Flock: the zerocheck's {a['log_n'] - k} rounds, degree 3", 3, LOGQ, a["log_n"] - k, l1),
        ("Flock: the lincheck's α (4 claims)", 3, LOGQ, 1, l1),
        (f"Flock: the lincheck's {LINCHECK_ROUNDS} rounds, degree 2", 2, LOGQ, LINCHECK_ROUNDS, l1),
        ("t and the ring map's f_0 … f_3, after C2: one Keccak-f", sum(a["ids"].values()) + RING_MAP, LOGQ, 1,
         l1 * l2),
        (f"ρ ({' + '.join(str(n) for n in a['rel'].values())} relations), λ (3 claims), the ring map's f_4, f_5:"
         " one Keccak-f", sum(n - 1 for n in a["rel"].values()) + 2 + RING_MAP, LOGQ, 1, l1 * l2),
    ]
    v = a["batch_vars"]
    out.append((f"batch: {v // 2} pairs, degree 8", 8, LOGQ, v // 2, l1 * l2))
    if v % 2:
        out.append(("batch: the plain round, degree 2", 2, LOGQ, 1, l1 * l2))
    return out


def err(num, bits_):
    return Fraction(num, 2 ** bits_)


def bits(x):
    return -math.log2(x)


def weakest(rs):
    """The largest round error after its lists: (label, error)."""
    return max(((label, err(num, b) * union) for label, num, b, _, union in rs), key=lambda p: p[1])


def interactive(rs):
    return sum(err(num, b) * count * union for _, num, b, count, union in rs)


def rounds_bits(e):
    """The rounds alone, not a security level: -log2 of a query's error, `e` (the weakest round after its lists)
    plus the openings' EPS_OPEN, charged once."""
    return bits(e + EPS_OPEN)


def pi1(xmss, table=None):
    """pi1-rec4's figures: the analysis, the rounds, the weakest round, the rounds alone (`rounds_bits`)."""
    a = analyse(xmss)
    l1, l2 = lists(a, table)
    rs = rounds(a, l1, l2)
    label, w = weakest(rs)
    if table == OOD:
        w += ood_term([a["s1"], a["s2"]])
    return dict(a=a, rounds=rs, weakest=(label, w), total=rounds_bits(w), interactive=interactive(rs))


def main():
    print("== commitments (words) and the stacks (C1, C2: proof; F: setup, L = 1)")
    for xmss in WORKLOADS:
        a = analyse(xmss)
        flag = "  ** over 2^32 **" if max(a["s1"], a["s2"]) > 32 else ""
        print(f" {xmss:>5} signatures (heights {' '.join(map(str, a['heights']))}, memory 2^{a['lm']}): C1"
              f" 2^{math.log2(a['c1']):.2f} (stack 2^{a['s1']}), C2 2^{math.log2(a['c2']):.2f} (2^{a['s2']}),"
              f" F 2^{math.log2(a['setup']):.2f} (2^{a['s3']}); heap 2^{a['h']}; Flock log_n {a['log_n']};"
              f" bus side 2^{math.log2(a['side']):.2f}; Σ deg at t 2^{math.log2(sum(a['ids'].values())):.2f}{flag}")
    a = analyse(REFERENCE)
    print(f"\n== {REFERENCE} signatures: the identities at t (degrees), the quotients' capacities")
    for k, v in a["ids"].items():
        cap = a["caps"].get(k.split(" ", 1)[-1])
        print(f"   {k:16s} {v:>10,}" + (f"   (quotient capacity {cap:,})" if cap else ""))
    print(f"   {'Σ':16s} {sum(a['ids'].values()):>10,}   (Q_W: degree {a['qd']:,}, capacity {a['cap_w']:,})")
    print(f"   relations: C1 {a['rel']['C1']}, C2 {a['rel']['C2']}, F {a['rel']['setup']}; values at t"
          f" {a['values']}; batch over {a['batch_vars']} variables")

    for xmss in [8, 128, 400]:
        p = pi1(xmss, OOD)
        a = p["a"]
        l1, l2 = lists(a, OOD)
        print(f"\n== {xmss} signatures, pi1-rec4, the out-of-domain answer binding C1 (2^{a['s1']}) and C2"
              f" (2^{a['s2']}) to one list element; bits a round")
        for label, num, b, count, union in p["rounds"]:
            e = err(num, b)
            print(f"   {label:72s} {bits(e):6.1f} {bits(e * union):6.1f}" + (f"   (x{count})" if count > 1 else ""))
        label, w = p["weakest"]
        print(f"   weakest round: {label} ({bits(w):.2f} bits with the out-of-domain events);"
              f" all rounds summed (interactive) {bits(p['interactive']):.2f}")
        print(f"   with the openings once (2^{-bits(EPS_OPEN):.0f}): {p['total']:.2f} bits, the rounds alone (params/),"
              f" not a security level; charged over the lists instead (listHi, jl): {pi1(xmss)['total']:.2f},"
              f" {pi1(xmss, JL)['total']:.2f}")


if __name__ == "__main__":
    main()
