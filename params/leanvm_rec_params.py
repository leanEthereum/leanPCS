# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
"""The recursion of docs/recursion.md on the Keccak VM: pi2v10's soundness round by round after the union bounds over
leanPCS's level-0 lists of W and Q, in D8t's rows of 8 (benchmark 2.a, N = 2^24) and in S32's rows of 32 with the
sumcheck fold (2.b, N = 2^23), pi1-rec4's (params/leanvm_univariate_params.py), and their composition.

    python3 -I params/leanvm_rec_params.py

MEASURED (crates/leanvm/rec: tests/circuit.rs, tests/pi2_real.rs): pi2's positions at 128 and 400 signatures.
MODELLED (here): every soundness figure.

pi2's rounds (docs/recursion.md, the linear copy argument with virtual pushes): the copy argument (alpha, gamma) over
W's list; the copy identity at t, as the claim on Q reads it, over W's and Q's lists; then W's fold at rho (D8t) or the
sumcheck fold (S32). The setup commits sigma alone and the stream sends sigma(t), which the setup's claim reads at t's
digits directly: no rho round binds the setup. The composition adds pi2's bound and pi1-rec4's, each with its
openings charged once, and pi1's merge hazard (2^16 / |E| a query).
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
bits, err = uni.bits, uni.err

# MEASURED (tests/circuit.rs, keccak_rec4_*_d8t): π2v10's circuit in D8t's rows of 8, π1-rec4's three claims each
# hashed with its tag (h40), positions used of 2^24.
POSITIONS_D8T = {128: 16_025_416, 400: 16_289_000}
D8T = (24, 8)  # N = 2^24, rows of 8
S32 = (23, 32)  # N = 2^23, rows of 32
PORTS = 128  # a bound on the outside tags J (99 at 128 signatures, 102 at 400)


def stack(words):
    """A stack's variables, at least 16, leanPCS's smallest."""
    return uni.stack_vars(words, floor=16)


def pi2_rounds(log_n, row, table):
    """pi2's rounds in D8t's rows (W's fold at rho): (label, error numerator over 2^192, union). Q holds H, q's two
    digits and the zero slot G (16 slots of N)."""
    n = 1 << log_n
    lw, lq = table[stack(n)], table[stack(16 * n)]
    return lw, lq, [
        # Σ_V h − c(α) = Σ_p r_p / (α + p) over the N + J poles V ∪ T: nonzero unless every residue is (each pull the
        # push sent to it, each hole zero, each port's fingerprint F_J); its numerator below N + J; D vanishing on V_m
        # (α ∈ V ∪ T: N + J); a bad port's fingerprint matching at γ (degree 1).
        ("copy argument (α, γ): N + J poles, D's zeros, the fingerprints", 2 * n + 2 * PORTS + 1, lw),
        # I = D² H + x Z_V D A + x² Z_V³ G + x D R, D = (α + x)(α + σ) (deg ≤ N), R ≤ 3N − 1: deg I ≤ 4N + 1.
        ("t: the copy identity as the claim on Q reads it (I, degree ≤ 4N + 1)", 4 * n + 1, lw * lq),
        (f"ρ: W's fold (degree {row - 1})", row - 1, lw * lq),
    ]


def pi2_sumcheck_rounds(log_n, row, table):
    """pi2's rounds with the sumcheck fold (2.b, transcript `leanvm-rec-pi2v10-sumcheck`, `σ(t)` solved for): no ρ
    fold of W; instead, after t, a sumcheck over the fold values' cube (k_1, k_2) ∈ {0,1}^{2r} of the row's quadratic
    form Θ (degree 2 in each variable, 2r rounds: 2 / |E| each), ending in two claims on W at (r_1, w_r, …) and
    (r_2, w_r, …). W and Q are bound before t, so the union is over both lists."""
    lw, lq, rs = pi2_rounds(log_n, row, table)
    r = row.bit_length() - 1
    rounds = [x for x in rs if "W's fold" not in x[0]]
    rounds.append((f"the sumcheck fold: {2 * r} rounds of degree 2 (Θ, then W's two claims)", 2 * 2 * r, lw * lq))
    # W's two claims must be answered by one list element: leanPCS's out-of-domain answer binds W's root to one table
    # except with probability C(L_W, 2) · n / |E| a root (docs/pcs.md).
    rounds.append(("W's two claims on one table (leanPCS's out-of-domain binding)", math.comb(lw, 2) * log_n, 1))
    return lw, lq, rounds


def pi2_sumcheck_one_rounds(log_n, row, table):
    """pi2's rounds with the one-claim sumcheck fold (an option, transcript `leanvm-rec-pi2v10-sumcheck-one`,
    notes/x6h-agg.md): as the sumcheck fold, but after the first r rounds the prover sends ĝ(r_2), the verifier draws
    λ, and the last r rounds run on the summand plus λ eq(r_2, k_1) a_{k_1}. For W's list element ĝ: a false Θ leaves
    a false sum after the first r rounds (2r / |E|); a false ĝ(r_2) makes the batched sum false but for one λ
    (1 / |E|), and a true one leaves it false; the last r rounds (2r / |E|) end in the one claim on W, at
    (r_1, w_r, …). W has one claim: no out-of-domain term."""
    lw, lq, rs = pi2_rounds(log_n, row, table)
    r = row.bit_length() - 1
    rounds = [x for x in rs if "W's fold" not in x[0]]
    rounds.append((f"the one-claim sumcheck fold: {2 * r} rounds of degree 2 and λ (Θ, then W's claim)",
                   2 * 2 * r + 1, lw * lq))
    return lw, lq, rounds


def bound(rs):
    """The weakest round after its lists, and its bits at Q = 2^64 with the openings charged once."""
    worst = max(err(num, LOGQ) * union for _, num, union in rs)
    return worst, uni.per_query(worst)


def recursion_bits(pi2_worst, pi1_worst, q=2 ** 64):
    """The recursion's bound at Q, as bits of Q / ε: pi2's + pi1-rec4's + pi1's merge hazard (2^16 / |E| a query)."""
    hazard = (2 ** 33 + q) * Fraction(2 ** 16, 2 ** LOGQ)
    return 64 + bits(uni.uni_bound128(pi2_worst, q) + uni.uni_bound128(pi1_worst, q) + hazard)


def main():
    print("== π2's circuit in D8t's rows of 8 (MEASURED)")
    for xmss, used in POSITIONS_D8T.items():
        print(f"  {xmss} signatures: {used:,} positions of 2^24 ({100 * used / 2 ** 24:.1f}%), π1's three claims hashed")
    for name, table in (("listHi", uni.LIST_HI), ("jl", uni.JL)):
        pi1 = {x: uni.pi1(x, table) for x in (8, 128, 400)}
        print(f"\n== lists {name}: pi1-rec4 {pi1[128]['total']:.2f} bits (128 signatures; weakest:"
              f" {pi1[128]['weakest'][0]}), {pi1[400]['total']:.2f} (400), {pi1[8]['total']:.2f} (8)")
        for label, (log_n, row), rounds in (
            ("2.a, D8t's rows of 8", D8T, pi2_rounds),
            ("2.b, S32's rows of 32 with the sumcheck fold", S32, pi2_sumcheck_rounds),
            ("option, S32's rows of 32 with the one-claim sumcheck fold", S32, pi2_sumcheck_one_rounds),
        ):
            lw, lq, rs = rounds(log_n, row, table)
            worst, pi2_bits = bound(rs)
            rec = {x: recursion_bits(worst, pi1[x]["weakest"][1]) for x in (8, 128)}
            print(f"  π2, {label} (N = 2^{log_n}, W at 2^{stack(1 << log_n)}, Q at 2^{stack(16 << log_n)}, lists"
                  f" {lw} · {lq}): {pi2_bits:.2f} bits (weakest {bits(worst):.2f}); the recursion {rec[8]:.2f} at 8"
                  f" signatures, {rec[128]:.2f} at 128")
            for r_label, num, union in rs:
                print(f"      {r_label:72s} {bits(err(num, LOGQ)):6.1f} {bits(err(num, LOGQ) * union):6.1f}")


if __name__ == "__main__":
    main()
