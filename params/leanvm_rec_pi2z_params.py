# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
"""The sumcheck pi2 (docs/pi2z.md, crates/leanvm/rec/src/pi2z; docs/pareto.md p4): its soundness round by round, in
S32's rows of 32 (N = 2^23) and D8t's rows of 8 (N = 2^24), W and H each read as two words (the element of leanPCS's
level-0 list its out-of-domain answer fits, in each of the word's two readings, as params/leanvm_rec_params.py and the
Lean charge them; for comparison, over the lists), and its composition with pi1-rec4.

    python3 -I params/leanvm_rec_pi2z_params.py

MODELLED (here): every figure. The rounds alone, not a security level: -log2 of a query's error, the openings charged
once (2^-160 a query), as params/leanvm_rec_params.py prints them for the quotient pi2.

The rounds (docs/pi2z.md section 3): the copy argument (alpha, gamma) over W's list, as the quotient pi2's (the same
linear copy argument: N + J poles, the denominators' zeros, the fingerprints); the zerocheck and the copy sum
(tau, lambda: one wide draw; eq at (tau, tau^2, ..., tau^(2^(m-1))) has degree 2^m - 1 in tau, its lowest monomials
distinct, and lambda enters linearly); the sumcheck's r role rounds (degree 4) and m - r row rounds (degree 5); in D8t
rho', the row's 2^r cells folded into W's claim (degree 2^r - 1); in S32 the block fold (a cubic, then rho' folding the
half row's 2^(r-1) cells, degree 15). sigma(rho) is the setup's (a fixed table: read, or in S32 solved and asserted by
the setup's claim), H(rho) solved from the last round and asserted by H's claim: no round of their own.

p6 (docs/pi2z.md section 7: this pi2 with one setup commitment G, pi2::one_setup) adds one round: the line on G from
F's claim to the setup's, G's restriction to it of degree n (G's variables: 24 in S32, 25 in D8t), s* drawn after it,
n/|E| (G a fixed table: no list).
"""
from fractions import Fraction
import importlib.util
import os
import sys

sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("leanvm_univariate_params", os.path.join(HERE, "leanvm_univariate_params.py"))
uni = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(uni)
LOGQ = uni.LOGQ
bits, err, stack = uni.bits, uni.err, uni.stack_vars

S32 = (23, 5)  # N = 2^23, rows of 2^5
D8T = (24, 3)  # N = 2^24, rows of 2^3
PORTS = 128  # a bound on the outside tags J (92 at 8 signatures in S32)
G_VARS = {5: 24, 3: 25}  # p6: G's variables (F's stack and sigma's table, two blocks) by the rows' log width
ROLE_DEGREE, ROW_DEGREE = 4, 5


def rounds(log_n, log_row, table):
    n = 1 << log_n
    # W: 2^m words; H: three limbs of 2^m in a stack of 2^(m+2).
    lw, lh = uni.lists({"s1": stack(n), "s2": stack(4 * n)}, table)
    return lw, lh, [
        ("copy argument (α, γ): N + J poles, the denominators' zeros, the fingerprints", 2 * n + 2 * PORTS + 1, 1, lw),
        ("zerocheck and copy sum (τ, λ): eq(τ^(2^j)) of degree 2^m − 1, λ linear", n, 1, lw * lh),
        (f"the role rounds (r = {log_row}), degree {ROLE_DEGREE}", ROLE_DEGREE, log_row, lw * lh),
        (f"the row rounds ({log_n - log_row}), degree {ROW_DEGREE}", ROW_DEGREE, log_n - log_row, lw * lh),
    ] + ([
        # S32: the block fold of the row's cells (P(0) + P(1) = Θ, σ(ρ) solved from P(x), the setup's claim asserting
        # it), then the half row's values into W's claim.
        ("the block fold: one round of degree 3 (Θ = P(0) + P(1))", 3, 1, lw * lh),
        (f"ρ': the half row's {1 << (log_row - 1)} cells into W's claim (degree {(1 << (log_row - 1)) - 1})",
         (1 << (log_row - 1)) - 1, 1, lw * lh),
    ] if log_row == 5 else [
        (f"ρ': the row's {1 << log_row} cells into W's claim (degree {(1 << log_row) - 1})", (1 << log_row) - 1, 1,
         lw * lh),
    ])


def line_round(log_row):
    """p6's line on G (one setup commitment): degree n in s*, G a fixed table (no list)."""
    n = G_VARS[log_row]
    return (f"p6: the line on G from F's claim to the setup's (degree n = {n})", n, 1, 1)


def main():
    for name, table in (("two words a commitment by the out-of-domain answer", uni.OOD), ("listHi", uni.LIST_HI)):
        pi1 = {x: uni.pi1(x, table) for x in (8, 128)}
        print(f"== lists {name}")
        for label, (log_n, log_row), p6 in [(f"{v}{s}", shape, s != "") for v, shape in
                                             (("S32, rows of 32", S32), ("D8t, rows of 8", D8T))
                                             for s in ("", "; p6, one setup commitment")]:
            lw, lh, rs = rounds(log_n, log_row, table)
            if p6:
                rs = rs + [line_round(log_row)]
            ood = uni.ood_term([stack(1 << log_n), stack(4 << log_n)]) if table == uni.OOD else 0
            worst = max(err(num, LOGQ) * union for _, num, _, union in rs) + ood
            pi2_bits = uni.rounds_bits(worst)
            rec = {x: bits(worst + pi1[x]["weakest"][1] + 2 * uni.EPS_OPEN + Fraction(2 ** 16, 2 ** LOGQ))
                   for x in (8, 128)}
            print(f"  sumcheck π2, {label} (N = 2^{log_n}, lists {lw} · {lh}): {pi2_bits:.2f} bits (weakest"
                  f" {bits(worst):.2f}); the recursion {rec[8]:.2f} at 8 signatures, {rec[128]:.2f} at 128")
            for r_label, num, count, union in rs:
                print(f"      {r_label:78s} ×{count:<2} {bits(err(num, LOGQ)):6.1f} {bits(err(num, LOGQ) * union):6.1f}")


if __name__ == "__main__":
    main()
