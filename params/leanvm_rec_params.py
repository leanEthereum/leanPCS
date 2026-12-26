# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
"""The recursion of docs/recursion.md on the Keccak VM: pi2v11's soundness round by round, W and Q each read as
two words (the element of leanPCS's level-0 list its out-of-domain answer fits, in each of the word's two readings, as
the Lean charges them; for comparison, over the lists), in D8t's rows of 8 (recursion Slow-Prover/Low-Gas, N = 2^24)
and in S32's rows of 32 with the block fold (recursion Fast-Prover/High-Gas, N = 2^23), pi1-rec4's
(params/leanvm_univariate_params.py), and their composition.

    python3 -I params/leanvm_rec_params.py

MEASURED (crates/leanvm/rec: tests/circuit.rs, tests/pi2_real.rs): pi2's positions at 128 and 400 signatures.
MODELLED (here): every soundness figure.

pi2's rounds (docs/recursion.md, the linear copy argument with virtual pushes): the copy argument (alpha, gamma) over
W's list; the copy identity at t, as the claim on Q reads it, over W's and Q's lists; then W's fold at rho (D8t) or the
block fold (S32: one cubic round, then W's fold of the half row at rho). The setup commits sigma alone and the stream
sends sigma(t), which the setup's claim reads at t's digits directly: no rho round binds the setup. The composition
adds pi2's error and pi1-rec4's, each with its openings charged once, and pi1's merge hazard (2^16 / |E| a query).

Every figure printed is the rounds alone, not a security level: -log2 of a query's error. It has no term for the
transcripts' collisions (one SHAKE256 chain with a 40-byte state: `(Q + 2^42)^2 / 2^315` in the Lean's
`Security.Recursion.pi2Bound`, 157.1 bits in both folds; π1's `ksBound` 155.98), the worst case over every adversary
and every number of calls T as -log2 sup eps/T (formal/README.md).
"""
from fractions import Fraction
import importlib.util
import os
import sys

sys.dont_write_bytecode = True  # loading the other script must not write a __pycache__ next to it

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("leanvm_univariate_params", os.path.join(HERE, "leanvm_univariate_params.py"))
uni = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(uni)
LOGQ = uni.LOGQ
bits, err = uni.bits, uni.err

# MEASURED (tests/circuit.rs, keccak_rec4_*_d8t): π2v11's circuit in D8t's rows of 8, π1-rec4's three claims each
# hashed with its tag (h40), positions used of 2^24.
POSITIONS_D8T = {128: 15_647_848, 400: 15_910_280}
D8T = (24, 8)  # N = 2^24, rows of 8
S32 = (23, 32)  # N = 2^23, rows of 32
PORTS = 128  # a bound on the outside tags J (99 at 128 signatures, 102 at 400)


def stack(words):
    """A stack's variables, at least 16, leanPCS's smallest."""
    return uni.stack_vars(words, floor=16)


def pi2_rounds(log_n, row, table):
    """pi2's rounds in D8t's rows (W's fold at rho): (label, error numerator over 2^192, union). Q holds H, q's two
    digits and the zero slot G (16 slots of N). With the out-of-domain answer (`uni.OOD`) each list is two words, as the
    Lean charges it (the survivor in each of two readings)."""
    n = 1 << log_n
    lw, lq = (2, 2) if table == uni.OOD else (table[stack(n)], table[stack(16 * n)])
    return lw, lq, [
        # Σ_V h − c(α) = Σ_p r_p / (α + p) over the N + J poles V ∪ T: nonzero unless every residue is (each pull the
        # push sent to it, each hole zero, each port's fingerprint F_J); its numerator below N + J; D vanishing on V_m
        # (α ∈ V ∪ T: N + J); a bad port's fingerprint matching at γ (degree 1).
        ("copy argument (α, γ): N + J poles, D's zeros, the fingerprints", 2 * n + 2 * PORTS + 1, lw),
        # I = D² H + x Z_V D A + x² Z_V³ G + x D R, D = (α + x)(α + σ) (deg ≤ N), R ≤ 3N − 1: deg I ≤ 4N + 1.
        ("t: the copy identity as the claim on Q reads it (I, degree ≤ 4N + 1)", 4 * n + 1, lw * lq),
        (f"ρ: W's fold (degree {row - 1})", row - 1, lw * lq),
    ]


def pi2_block_rounds(log_n, row, table):
    """pi2's rounds with the block fold (Fast-Prover/High-Gas, docs/recursion.md; transcript
    `leanvm-rec-pi2v11-block`, `σ(t)` solved for): after t, the cubic P (Θ = P(0) + P(1)), a challenge x (3 / |E|),
    the half row's row / 2 values b(w_{r-1} + x), then ρ and one claim on W at (ρ, …, ρ^(row/4), w_{r-1} + x, w_r, …),
    the values' fold of degree row / 2 − 1 (15 / |E| in rows of 32). W and Q are bound before t, so the union is over
    both lists; one claim on W, so no term for two claims on one table."""
    lw, lq, rs = pi2_rounds(log_n, row, table)
    rounds = [x for x in rs if "W's fold" not in x[0]]
    rounds.append(("the block fold: one round of degree 3 (Θ = P(0) + P(1))", 3, lw * lq))
    rounds.append((f"ρ: W's fold of the half row (degree {row // 2 - 1})", row // 2 - 1, lw * lq))
    return lw, lq, rounds


def bound(rs, ood=0):
    """The weakest round after its lists (and the out-of-domain events, `ood`), and the rounds alone with the openings
    charged once (`uni.rounds_bits`)."""
    worst = max(err(num, LOGQ) * union for _, num, union in rs) + ood
    return worst, uni.rounds_bits(worst)


def recursion_bits(pi2_worst, pi1_worst):
    """The recursion's rounds alone: -log2 of a query's error, pi2's + pi1-rec4's (each with its openings) + pi1's
    merge hazard (2^16 / |E|)."""
    return bits(pi2_worst + pi1_worst + 2 * uni.EPS_OPEN + Fraction(2 ** 16, 2 ** LOGQ))


def main():
    print("== π2's circuit in D8t's rows of 8 (MEASURED)")
    for xmss, used in POSITIONS_D8T.items():
        print(f"  {xmss} signatures: {used:,} positions of 2^24 ({100 * used / 2 ** 24:.1f}%), π1's three claims hashed")
    for name, table in (("two words a commitment by the out-of-domain answer", uni.OOD), ("listHi", uni.LIST_HI),
                        ("jl", uni.JL)):
        pi1 = {x: uni.pi1(x, table) for x in (8, 128, 400)}
        print(f"\n== lists {name}, the rounds alone (params/), not a security level: pi1-rec4 {pi1[128]['total']:.2f}"
              f" bits (128 signatures; weakest:"
              f" {pi1[128]['weakest'][0]}), {pi1[400]['total']:.2f} (400), {pi1[8]['total']:.2f} (8)")
        for label, (log_n, row), rounds in (
            ("Slow-Prover/Low-Gas, D8t's rows of 8", D8T, pi2_rounds),
            ("Fast-Prover/High-Gas, S32's rows of 32 with the block fold", S32, pi2_block_rounds),
        ):
            lw, lq, rs = rounds(log_n, row, table)
            ood = uni.ood_term([stack(1 << log_n), stack(16 << log_n)]) if table == uni.OOD else 0
            worst, pi2_bits = bound(rs, ood)
            rec = {x: recursion_bits(worst, pi1[x]["weakest"][1]) for x in (8, 128, 400)}
            print(f"  π2, {label} (N = 2^{log_n}, W at 2^{stack(1 << log_n)}, Q at 2^{stack(16 << log_n)}, lists"
                  f" {lw} · {lq}): {pi2_bits:.2f} bits (weakest {bits(worst):.2f}); the recursion {rec[8]:.2f} at 8"
                  f" signatures, {rec[128]:.2f} at 128, {rec[400]:.2f} at 400")
            for r_label, num, union in rs:
                print(f"      {r_label:72s} {bits(err(num, LOGQ)):6.1f} {bits(err(num, LOGQ) * union):6.1f}")


if __name__ == "__main__":
    main()
