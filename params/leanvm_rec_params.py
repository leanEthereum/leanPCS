# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
"""The recursion of docs/leanvm/rec/SPEC-REC.md on the Keccak VM: pi2's sizes (N = 2^24; the deployed circuit is D8t's
rows of 8, docs/night/rd8t.md, D16v's earlier figures kept) and its soundness round by round after the union bounds over
WHIR's level-0 Johnson lists (pi2v2's rounds, pi2v7's, and pi2v8's: docs/night/rgas2.md; the deployed pi2v10 runs
pi2v8's rounds, docs/night/eipfaithful.md §7), pi1-rec4's (from
params/leanvm_univariate_params.py), their composition, the arithmetizations SPEC-REC.md §3 compares, and the batch's
rounds of k variables (docs/leanvm/univariate/SPEC.md §14.3).

    python3 -I params/leanvm_rec_params.py

MEASURED (crates/leanvm/rec: tests/counts.rs, tests/pi2_real.rs, tests/circuit.rs; SPEC-REC.md §1.2, §2.4.5,
§10.3): pi1-rec3's and pi1-rec4's verifier graphs and pi2's positions at 128 and 400 signatures. MODELLED (here):
every soundness figure, the other arithmetizations' sizes, the k-variable rounds' permutations.

pi2's rounds are π2v2's PIOP's, as π2v4 runs it on the PCS claims (docs/leanvm/rec/PI2.md §2, §7;
the copy sum from Q's layout, two claims on Q, PI2.md §2; the Lean, formal/RecPiop/RecPiop/Rounds.lean
`err`, states π2v3's, coarser: (4N - 1 + sum d_j)/|E|, (4N - 1)/|E|, 2^r/|E|): the copy argument (alpha, beta, gamma)
over W's list, the two identities at t, W's fold and Q's pushes' claim at rho over W's and Q's lists. The
composition adds pi2's bound and pi1-rec4's (RecCompose's `RecKnowledgeSoundnessReduction`, stated for pi1-rec3),
each with its openings charged once.
"""
from fractions import Fraction
import importlib.util
import math
import os
import sys

sys.dont_write_bytecode = True  # loading the other script must not write a __pycache__ next to it

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("leanvm_univariate_params", os.path.join(HERE, "leanvm_univariate_params.py"))
uni = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(uni)
LOGQ = uni.LOGQ
CERTIFIED_L0 = uni.CERTIFIED_L0
bits, err = uni.bits, uni.err

# ---------------------------------------------------------------------------------------------------------------------
# The committed real proofs (crates/leanvm/univariate/tests/vectors/): a proof's stream is its calldata past the
# selector and the public word (`PI1_STREAM_AT`, crates/leanvm/univariate/tests/vectors/mod.rs), read here rather
# than copied.
VECTORS = os.path.join(HERE, "..", "crates", "leanvm", "univariate", "tests", "vectors")
STREAM_AT = 4 + 32


def vector_stream(name):
    """The stream bytes of the committed vector `name`."""
    with open(os.path.join(VECTORS, name + ".txt")) as f:
        for line in f:
            key, _, value = line.partition(" ")
            if key == "calldata":
                return len(value.strip()) // 2 - STREAM_AT
    raise ValueError(f"{name}: no calldata")


# MEASURED: pi1-rec3's verifier (point claims; SPEC-REC.md §1.2) and pi2's D16v circuit of it (§2.4.5, §10.3); the
# streams the vectors' (128 signatures: keccak128_rec3, the reference trace; 400: keccak_rec3).
PI1_REC3 = {
    128: dict(stream=vector_stream("keccak128_rec3"), calls=70, perms=116, products=8476, linear=6633, challenges=14,
              values=3),
    400: dict(stream=vector_stream("keccak_rec3"), calls=71, perms=118, products=8673, linear=6887, challenges=14,
              values=3),
}
# pi1-rec4 (docs/leanvm/univariate/SPEC.md §14.4): the challenges no message separates from one Keccak-f each, the
# ring map after C2's commitment. The same stream, E operations and claims as pi1-rec3.
PI1_REC4 = {
    128: dict(stream=vector_stream("keccak128_rec4"), calls=60, perms=106),
    400: dict(stream=vector_stream("keccak_rec4"), calls=61, perms=108),
}
assert all(PI1_REC4[x]["stream"] == PI1_REC3[x]["stream"] for x in PI1_REC3), "pi1-rec4's stream is pi1-rec3's"
KECCAK_D16V = 130_944  # positions a Keccak-f[1600] (SPEC-REC.md §2.4.1; the design's 130,736)
# A permutation whose caller reads its digest alone (lanes 0 .. 3): its last round's plane 0 (SPEC-REC.md §2.4.1).
KECCAK_D16V_DIGEST = 130_944 - 4 * 64 * 16
# Measured (`tests/circuit.rs`, keccak_rec4_*_d16v): pi2 hashes pi1's three claims in its circuit (6 + 6 + 5 Keccak-f),
# its permutations' last rounds trimmed to the lanes read.
CLAIM_HASH_PERMS_REC4 = 17
POSITIONS_REC4 = {128: 16_413_312, 400: 16_684_592}
# pi2 over pi1-rec3 with C1's claim hashed in its circuit (`tests/circuit.rs`, keccak_rec3_*_d16v; docs/HISTORY.md):
# 6 Keccak-f more than pi1's verifier, 16,482,912 and 16,756,288 positions of 2^24 used.
CLAIM_HASH_PERMS = 6
REST = {128: 507_744, 400: 519_232}  # free bits, packings, later blocks' XORs, E units, ports
LOG_N = 24
ROW = 8  # D8t (docs/night/rd8t.md): 8 positions a row, 8 fold values at t (and σ(t), pi2v8; D16v: 16)
PORT_DEGREES = 4  # the four-limb ports' fingerprints, degree 1 in gamma: the statement, pi1's three claim hashes

# pi2's commitments (PI2.md §2): W the witness, 2^24 K-words; Q: h (3N), q < 2N (6N), the pushes P (N, in K) and P's
# definition quotient q_P < 2N (2N, in K), 12N words; the setup, kappa and kappa + sigma (honest: L = 1).
def pi2_stacks(log_n=LOG_N):
    n = 1 << log_n
    return dict(W=n, Q=12 * n, setup=2 * n)


def stack(words):
    """A stack's variables, at least 16, leanPCS's smallest (`verifier::stack_vars`; no 2^24 floor since S32)."""
    return uni.stack_vars(words, floor=16)


def pi2_rounds(log_n=LOG_N, row=ROW):
    """pi2's rounds as RecPiop's `err`: (label, error numerator over 2^192, union)."""
    n = 1 << log_n
    s = pi2_stacks(log_n)
    lw, lq = CERTIFIED_L0[stack(s["W"])], CERTIFIED_L0[stack(s["Q"])]
    return lw, lq, [
        # PI2.md §7: the ports out of the copy argument, as an error term T. A dishonest port's hole x gives
        # h(x) a simple pole at α = w(x) + β x, which no other fraction has: Σ_V h is a nonzero rational function of
        # (α, β) with at most 2N linear factors, plus the vanishing denominators (4N), and the four-limb ports'
        # fingerprints, degree 1 in γ.
        ("copy argument (α, β, γ): 2N fractions, the ports' poles and fingerprints", 4 * n + PORT_DEGREES, lw),
        # π2v4 (docs/leanvm/rec/PI2.md §2, §7): two identities at t which must both vanish: the copy identity as the
        # identity's claim reads it, times c_h = d_pull d_push, I = D² H + x Z_V D q + x² Z_V³ G + x D R (H = x h, G the
        # zero slot the prover fills; degree < 5N), and P's definition P = P_v + Z_V q_P (< 3N). The bound is the
        # larger's, not the sum (π2v3: < 4N with its prover-filled empty slots; π2v1: one identity below 5N).
        ("t: the copy identity (as read with H = x h) and P's definition, degree < 5N", 5 * n, lw * lq),
        (f"ρ: W's fold (degree {row - 1})", row - 1, lw * lq),
        # π2v4: Q's pushes' claim, times Y_3 = 1 + ρ + ρ Z_V, is (1 + ρ)² e_P + ρ (1 + ρ) e_def + ρ² Z_V S(t) in the
        # errors of P(t) = s and q_P's definition at t: degree 2 in ρ, zero iff all three are (π2v3's one claim, the
        # identity's ratio too: degree 3).
        ("ρ: Q's pushes' claim (P(t) = s, P's definition, S(t) = 0), degree 2", 2, lw * lq),
    ]


def pi2v7_rounds(log_n=LOG_N, row=ROW, ports=128):
    """pi2v7's rounds (docs/night/rlcvp.md §3, the linear copy argument with virtual pushes): (label, error numerator
    over 2^192, union). Q holds H, q's two digits and the zero slot G (16 slots of N, as pi2v5: stack 2^28); `ports`
    bounds the outside tags J (99 at 128 signatures, 102 at 400)."""
    n = 1 << log_n
    lw, lq = CERTIFIED_L0[stack(n)], CERTIFIED_L0[stack(16 * n)]
    return lw, lq, [
        # Σ_V h − c(α) = Σ_p r_p / (α + p) over the N + J poles V ∪ T: nonzero unless every residue is (each pull the
        # push sent to it, each hole zero, each port's fingerprint F_J); its numerator below N + J; D vanishing on V_m
        # (α ∈ V ∪ T: N + J); a bad port's fingerprint matching at γ (degree 1).
        ("copy argument (α, γ): N + J poles, D's zeros, the fingerprints", 2 * n + 2 * ports + 1, lw),
        # I = D² H + x Z_V D A + x² Z_V³ G + x D R, D = (α + x)(α + σ) (deg ≤ N), R ≤ 3N − 1: deg I ≤ 4N + 1.
        ("t: the copy identity as the claim on Q reads it (I, degree ≤ 4N + 1)", 4 * n + 1, lw * lq),
        (f"ρ: W's fold (degree {row - 1})", row - 1, lw * lq),
        ("ρ: the setup's κ(t) + ρ σ(t) (degree 1)", 1, lw * lq),
    ]


def pi2v8_rounds(log_n=LOG_N, row=ROW, ports=128):
    """pi2v8's rounds (docs/night/rgas2.md; the deployed pi2v10's, transcript `leanvm-rec-pi2v10`): pi2v7's with the
    setup `σ` alone and `κ` the verifier's own (none in D8t's circuits). The stream sends `σ(t)`, which the setup's claim reads
    at t's digits directly: no ρ round binds the setup (pi2v7's κ(t) + ρ σ(t) is gone)."""
    lw, lq, rs = pi2v7_rounds(log_n, row, ports)
    return lw, lq, [r for r in rs if "setup" not in r[0]]


def pi2sc_rounds(log_n=23, row=32, ports=128):
    """pi2v8's rounds with the sumcheck fold (docs/night/s32diet.md, transcript `leanvm-rec-pi2v10-sumcheck`): no ρ
    fold of W; instead, after σ(t), a sumcheck over the fold values' cube (k_1, k_2) ∈ {0,1}^{2r} of the row's
    quadratic form Θ (degree 2 in each variable, 2r rounds: 2 / |E| each), ending in two claims on W at (r_1, w_r, …)
    and (r_2, w_r, …). W and Q are bound before t, so the union is over both lists."""
    lw, lq, rs = pi2v8_rounds(log_n, row, ports)
    r = row.bit_length() - 1
    rounds = [x for x in rs if "W's fold" not in x[0]]
    rounds.append((f"the sumcheck fold: {2 * r} rounds of degree 2 (Θ, then W's two claims)", 2 * 2 * r, lw * lq))
    # W's two claims must be answered by one list element: leanPCS's out-of-domain answer binds W's root to one table
    # except with probability C(L_W, 2) · n / |E| a root (docs/PCS_CLAIM.md); π2's other rounds never relied on it.
    rounds.append(("W's two claims on one table (leanPCS's out-of-domain binding)", math.comb(lw, 2) * log_n, 1))
    return lw, lq, rounds


def pi2sc_bound(log_n=23, row=32):
    """The sumcheck fold's weakest round after its lists, and its bits at Q = 2^64 with its openings charged once."""
    _, _, rs = pi2sc_rounds(log_n, row)
    worst = max(err(num, LOGQ) * union for _, num, union in rs)
    return worst, uni.per_query(worst)


def pi2v8_bound(log_n=LOG_N, row=ROW):
    """pi2v8's weakest round after its lists, and its bits at Q = 2^64 with its openings charged once."""
    _, _, rs = pi2v8_rounds(log_n, row)
    worst = max(err(num, LOGQ) * union for _, num, union in rs)
    return worst, uni.per_query(worst)


def pi2v7_bound():
    """pi2v7's weakest round after its lists, and its bits at Q = 2^64 with its openings charged once."""
    _, _, rs = pi2v7_rounds()
    worst = max(err(num, LOGQ) * union for _, num, union in rs)
    return worst, uni.per_query(worst)


def pi2_bound():
    """pi2's weakest round after its lists, and its bits at Q = 2^64 with its openings charged once (the per-query WHIR term, whatever their number; `pi2Bound`)."""
    _, _, rs = pi2_rounds()
    worst = max(err(num, LOGQ) * union for _, num, union in rs)
    return worst, uni.per_query(worst)


def recursion_bits(q=2 ** 64):
    """The recursion's bound at Q: pi2's `pi2Bound` + pi1-rec4's (the calculator's rounds, and the Lean's cap) +
    pi1's merge hazard (`hazard_probK`: 2^16 / |E| a query)."""
    pi2_worst, _ = pi2_bound()
    p = uni.pi1(uni.REFERENCE, "rec4")
    e_lean, _ = uni.lean_pi1("rec4")
    hazard = (2 ** 33 + q) * Fraction(2 ** 16, 2 ** LOGQ)
    pi2 = uni.uni_bound128(pi2_worst, q)
    calc = pi2 + uni.uni_bound128(p["weakest"][1], q) + hazard
    lean = pi2 + uni.uni_bound128(e_lean, q) + hazard
    return 64 + bits(calc), 64 + bits(lean)


# ---------------------------------------------------------------------------------------------------------------------
# The arithmetizations (SPEC-REC.md §2, §3): positions a Keccak-f, values at t, the quotient table's words a position.
ROUNDS = 24


def keccak_positions(design):
    if design == "B4":  # crates/membership/quotient's chi gate on bits, 4 cells a row (113,114 rows a Keccak-f, measured)
        return 4 * 113_114
    if design == "C16":  # cell outputs, 16-cell rows: chi5+theta rows (15 cells), 2 C (6) + 1 D (3) rows
        return ROUNDS * (320 + 192) * 16
    if design == "C64":  # cell outputs, slice rows: 25 b, 5 C, 5 C_prev, 25 a' (60 of 64)
        return ROUNDS * 64 * 64
    if design == "D16v":  # measured (the design: 130,736)
        return KECCAK_D16V
    if design == "D32v":  # slice rows: 25 b + 5 C_prev pulls, 30 expression pushes; and a theta prep
        return (ROUNDS + 1) * 64 * 32
    raise ValueError(design)


DESIGNS = {
    "B4": dict(values=5, qwords=13.75, note="the χ gate on bits, cell outputs"),
    "C16": dict(values=18, qwords=9 + 3 / 16, note="cell outputs, χ5+θ rows"),
    "C64": dict(values=66, qwords=9 + 3 / 64, note="cell outputs, slice rows"),
    # Q 12N words; values at t: the row, ξ and s = P(t)
    "D16v": dict(values=18, qwords=12, note="virtual pushes, 16-position rows"),
    "D32v": dict(values=34, qwords=12, note="virtual pushes, slice rows"),
}


def design_size(design, xmss=128):
    """N for pi1-rec3 at `xmss` signatures: its permutations at the design's positions, plus D16v's measured rest
    (an approximation for the other designs)."""
    total = (PI1_REC3[xmss]["perms"] + CLAIM_HASH_PERMS) * keccak_positions(design) + REST[xmss]
    log_n = math.ceil(math.log2(total))
    return dict(total=total, log_n=log_n, fill=total / 2 ** log_n, q=DESIGNS[design]["qwords"] * 2 ** log_n)


def c16_split_t(log_n):
    """C16's Q split into three proof commitments (h; then q and the gate's quotient): t over three lists."""
    n = 1 << log_n
    lw = CERTIFIED_L0[stack(n)]
    lh = CERTIFIED_L0[stack(3 * n)]
    lq = CERTIFIED_L0[stack((DESIGNS["C16"]["qwords"] - 3) * n)]
    e = err(3 * n + 2 * n // 16, LOGQ) * lw * lh * lq
    return lw, lh, lq, e


# ---------------------------------------------------------------------------------------------------------------------
# The batch in rounds of k variables (docs/leanvm/univariate/SPEC.md §14.3).
BATCH_VARS = 27


def permutations_of(data_bytes):
    """Keccak-f permutations of one Keccak-256 of the 32-byte state and `data_bytes` (rate 136, pad10*1)."""
    return (32 + data_bytes) // 136 + 1


def grouped_rounds(k, vars_=BATCH_VARS, degree=2):
    """Rounds of k variables (the last the rest): challenges, scalars, permutations. A round of j variables sends the
    summand on V_j's coordinate-functional curve, of degree degree * j * 2^(j-1), its coefficients but one."""
    rounds = [k] * (vars_ // k) + ([vars_ % k] if vars_ % k else [])
    scalars = [degree * j * 2 ** (j - 1) for j in rounds]
    return dict(challenges=len(rounds), scalars=sum(scalars), perms=sum(permutations_of(24 * s) for s in scalars))


# ---------------------------------------------------------------------------------------------------------------------
# leanPCS (docs/leanvm/rec/LEANPCS.md): the deployed PCS of both layers since the switch. Its level-0 lists, by stack
# variables, from leanPCS's own parameter search (leanVM 7ded2a60, crates/lean_pcs/verifier/tests/whir_table/search.rs,
# ported; it reproduces leanPCS's WHIR_QUERIES and WHIR_FOLD_GRINDING at rate 1/2): `listHi` = floor(1 / (2 eta
# sqrt(rho))) at the level's slack (leanerVM's bound, what a Lean port would charge) and the Johnson list `jl` its search
# uses. Every verifier message of an opening is at 2^-160, charged once a query.
LEANPCS_LIST_HI = {16: 933, 17: 2073, 18: 716, 19: 748, 20: 792, 21: 816, 22: 821, 23: 824, 24: 825, 25: 414, 26: 414,
                   27: 414, 28: 277, 29: 277, 30: 208, 31: 167, 32: 139}
LEANPCS_JL = {16: 194, 17: 429, 18: 148, 19: 155, 20: 164, 21: 169, 22: 170, 23: 171, 24: 171, 25: 86, 26: 86, 27: 86,
              28: 58, 29: 58, 30: 43, 31: 35, 32: 29}
EPS_LEANPCS = Fraction(1, 2 ** 160)
# MEASURED (tests/circuit.rs, keccak_rec4_*_d16v on the leanPCS vectors): pi2 hashing pi1-rec4's three claims into
# their K320 payloads, D16v with plane 4's D values and the fused later-block XORs.
POSITIONS_REC4_LEANPCS = {128: 16_450_528, 400: 16_714_528}
# MEASURED (tests/circuit.rs, keccak_rec4_*_d8t, 2026-12-19): pi2v8's circuit, D8t's rows of 8 (ROW) with no setup
# constant (the `one` region, 4,096 rows), pi1-rec4's three claims hashed into their K320 payloads; 122,880 positions
# a whole Keccak-f. The deployed pi2v10 hashes each claim with its tag (h40): 16,025,416 / 16,289,000 (AGENTS.md).
KECCAK_D8T = 122_880
POSITIONS_REC4_D8T = {128: 16_023_880, 400: 16_287_464}


def leanpcs(lists):
    """The recursion's figures with leanPCS's lists `lists` and its openings at 2^-160 a query: pi1-rec4's weakest
    round and bits at 128 and 400 signatures, pi2's, and the recursion's (bits as Q / eps at Q = 2^64)."""
    saved = dict(uni.CERTIFIED_L0), uni.EPS_WHIR
    uni.CERTIFIED_L0.clear()
    uni.CERTIFIED_L0.update(lists)
    uni.EPS_WHIR = EPS_LEANPCS
    try:
        pi1 = {x: uni.pi1(x, "rec4") for x in (8, 128, 400)}
        worst, pi2_bits = pi2_bound()
        calc, _ = recursion_bits()
        v7 = pi2v7_bound(), pi2v7_rounds()
        v8 = pi2v8_bound(), pi2v8_rounds()
        s32 = pi2v8_bound(23, 32), pi2v8_rounds(23, 32)
        s32sc = pi2sc_bound(23, 32), pi2sc_rounds(23, 32)
        s64sc = pi2sc_bound(23, 64), pi2sc_rounds(23, 64)
        return pi1, (worst, pi2_bits), calc, v7, v8, (s32, s32sc, s64sc)
    finally:
        uni.CERTIFIED_L0.clear()
        uni.CERTIFIED_L0.update(saved[0])
        uni.EPS_WHIR = saved[1]


def main():
    print("== pi1-rec3's verifier (MEASURED, point claims)")
    for xmss, p in PI1_REC3.items():
        used = (p["perms"] + CLAIM_HASH_PERMS) * KECCAK_D16V + REST[xmss]
        print(f"  {xmss} signatures: stream {p['stream']:,} B, Keccak-256 {p['calls']}, Keccak-f {p['perms']}, E products"
              f" {p['products']:,}, linear {p['linear']:,}; claims at {p['challenges']} narrow challenges and"
              f" {p['values']} values; pi2 (D16v) {used:,} positions of 2^{LOG_N} ({100 * used / 2 ** LOG_N:.1f}%)")
    s = pi2_stacks()
    print(f"  pi2's stacks: W 2^{math.log2(s['W']):.2f} (list {CERTIFIED_L0[stack(s['W'])]}), Q 2^{math.log2(s['Q']):.2f}"
          f" (stack 2^{stack(s['Q'])}, list {CERTIFIED_L0[stack(s['Q'])]}), setup 2^{math.log2(s['setup']):.0f} (L = 1)")

    print(f"\n== pi2's rounds (N = 2^24, rows of {ROW}): bits alone and after the lists")
    lw, lq, rs = pi2_rounds()
    for label, num, union in rs:
        print(f"   {label:72s} {bits(err(num, LOGQ)):6.1f} {bits(err(num, LOGQ) * union):6.1f}")
    worst, pi2_bits = pi2_bound()
    print(f"   weakest: t ({bits(worst):.2f} after W's and Q's lists, {lw} · {lq});"
          f" with the openings once: {pi2_bits:.2f} bits as Q / ε at Q = 2^64 (Lean `pi2Bound`)")

    print("\n== pi1-rec4 (MEASURED) and pi2 hashing its three claims")
    for xmss, p in PI1_REC4.items():
        used = POSITIONS_REC4[xmss]
        print(f"  {xmss} signatures: stream {p['stream']:,} B, Keccak-256 {p['calls']}, Keccak-f {p['perms']} (pi1-rec3:"
              f" {PI1_REC3[xmss]['perms']}); with the claims' {CLAIM_HASH_PERMS_REC4}: pi2 {used:,} positions of"
              f" 2^{LOG_N} ({100 * used / 2 ** LOG_N:.1f}%)")

    print("\n== pi1-rec4 at 128 signatures (params/leanvm_univariate_params.py)")
    p = uni.pi1(uni.REFERENCE, "rec4")
    _, lean1 = uni.lean_pi1("rec4")
    print(f"   weakest round: {p['weakest'][0]}, {bits(p['weakest'][1]):.2f} bits after C1's and C2's lists;"
          f" {p['total']:.2f} bits with the openings (with pi1-rec3's Lean round cap, not a Lean proof of pi1-rec4:"
          f" {lean1:.2f})")
    calc, lean = recursion_bits()
    print(f"   the recursion, pi2 + pi1-rec4 + the merge hazard (2^16/|E| a query): {calc:.2f} bits as Q / ε at"
          f" Q = 2^64 (with pi1-rec3's Lean round cap on pi1-rec4's rounds, not proved: {lean:.2f})")

    print("\n== on leanPCS (docs/leanvm/rec/LEANPCS.md): its lists, its openings at 2^-160 a query")
    for xmss, used in POSITIONS_REC4_LEANPCS.items():
        d8t = POSITIONS_REC4_D8T[xmss]
        print(f"  {xmss} signatures: pi2 (MEASURED) {used:,} positions of 2^{LOG_N} ({100 * used / 2 ** LOG_N:.1f}%) in"
              f" D16v, {d8t:,} ({100 * d8t / 2 ** LOG_N:.1f}%) in D8t's rows of {ROW} (deployed, pi2v8), pi1's three"
              f" claims hashed into their K320 payloads")
    for name, lists in (("listHi", LEANPCS_LIST_HI), ("jl", LEANPCS_JL)):
        pi1, (worst, pi2_bits), calc, ((w7, b7), (lw7, lq7, rs7)), ((w8, b8), (lw8, lq8, rs8)), s32 = leanpcs(lists)
        print(f"  lists {name}: pi1-rec4 {pi1[128]['total']:.2f} (128 signatures; weakest: {pi1[128]['weakest'][0]},"
              f" {bits(pi1[128]['weakest'][1]):.2f}), {pi1[400]['total']:.2f} (400), {pi1[8]['total']:.2f} (8); pi2 {pi2_bits:.2f} (weakest"
              f" {bits(worst):.2f}); the recursion {calc:.2f} bits as Q / ε at Q = 2^64")
        print(f"    pi2v7 (docs/night/rlcvp.md, lists {lw7} · {lq7}): {b7:.2f} bits (weakest {bits(w7):.2f}); the recursion"
              f" stays pi1-rec4's")
        for label, num, union in rs7:
            print(f"      {label:72s} {bits(err(num, LOGQ)):6.1f} {bits(err(num, LOGQ) * union):6.1f}")
        print(f"    pi2v8 (deployed, docs/night/rgas2.md: no setup ρ round, lists {lw8} · {lq8}): {b8:.2f} bits (weakest"
              f" {bits(w8):.2f}); the recursion stays pi1-rec4's")
        for label, num, union in rs8:
            print(f"      {label:72s} {bits(err(num, LOGQ)):6.1f} {bits(err(num, LOGQ) * union):6.1f}")
        ((ws, bs), (lws, lqs, rss)), ((wc, bc), (_, _, rsc)), ((w64, b64), (_, _, rs64)) = s32
        print(f"    pi2v8 in S32's rows of 32 (docs/night/s32gas.md: N = 2^23, W at 2^23, Q at 2^27, lists {lws} · {lqs}):"
              f" {bs:.2f} bits (weakest {bits(ws):.2f})")
        for label, num, union in rss:
            print(f"      {label:72s} {bits(err(num, LOGQ)):6.1f} {bits(err(num, LOGQ) * union):6.1f}")
        print(f"    S32 with the sumcheck fold (docs/night/s32diet.md): {bc:.2f} bits (weakest {bits(wc):.2f})")
        for label, num, union in rsc:
            print(f"      {label:72s} {bits(err(num, LOGQ)):6.1f} {bits(err(num, LOGQ) * union):6.1f}")
        print(f"    S64 with the sumcheck fold (docs/night/s64.md: rows of 64, N = 2^23): {b64:.2f} bits (weakest"
              f" {bits(w64):.2f})")
        for label, num, union in rs64:
            print(f"      {label:72s} {bits(err(num, LOGQ)):6.1f} {bits(err(num, LOGQ) * union):6.1f}")

    print("\n== the arithmetizations (SPEC-REC.md §3), pi1-rec3 at 128 signatures (MODELLED: the rest as D16v's)")
    for design, d in DESIGNS.items():
        z = design_size(design)
        print(f"  {design:5s} [{d['note']}]: {keccak_positions(design):,} positions a Keccak-f, total"
              f" {z['total'] / 1e6:.2f}M -> N = 2^{z['log_n']} ({100 * z['fill']:.0f}%); Q 2^{math.log2(z['q']):.2f}"
              f" {'fits 2^28' if z['q'] <= 2 ** 28 else '** over 2^28 **'}; {d['values']} values at t")
    z = design_size("C16")
    lw, lh, lq, e = c16_split_t(z["log_n"])
    print(f"  C16 with Q split in three (lists W {lw}, h {lh}, q {lq}): t {bits(e):.1f} bits after the lists")

    print(f"\n== the batch over {BATCH_VARS} variables in rounds of k (univariate SPEC.md §14.3; pi2 at"
          f" {KECCAK_D16V:,} positions a Keccak-f)")
    plain = grouped_rounds(1)
    for k in (1, 2, 3, 4):
        g = grouped_rounds(k)
        extra = g["perms"] - plain["perms"]
        print(f"    k = {k}: {g['challenges']:>2} challenges, {g['scalars']:>3} scalars, {g['perms']:>2} Keccak-f"
              f" ({extra:+d}: {extra * KECCAK_D16V / 1e6:+.2f}M positions)")
    mixed = 3 * permutations_of(24 * 24) + 9 * permutations_of(24 * 8)
    print(f"    3 triples and 9 pairs: 12 challenges, {mixed} Keccak-f ({mixed - plain['perms']:+d}:"
          f" {(mixed - plain['perms']) * KECCAK_D16V / 1e6:+.2f}M positions)")


if __name__ == "__main__":
    main()
