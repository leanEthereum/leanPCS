# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
"""The recursion of docs/recursion.md: pi2v12's soundness round by round on the circuit of M's verifier, W and Q each
binding one codeword (leanPCS's level 0 in the unique-decoding regime), in D8t's rows of 8 (recursion
Slow-Prover/Low-Gas, N = 2^23) and in S32's rows of 32 with the block fold (recursion Fast-Prover/High-Gas, N = 2^22).
M's own rounds are in docs/middle.md.

    python3 -I params/leanvm_rec_params.py

MEASURED (crates/leanvm/rec, tests/middle.rs): pi2's positions used, at 8, 128 and 400 signatures and the number of ports.
MODELLED (here): every soundness figure.

pi2's rounds (docs/recursion.md, the linear copy argument with virtual pushes): the copy argument (alpha, gamma) after
W's commitment; the copy identity at t, as the claim on Q reads it, after Q's; then W's fold at rho (D8t) or the block
fold (S32: one cubic round, then W's fold of the half row at rho). The setup commits sigma alone and the stream
sends sigma(t), which the setup's claim reads at t's digits directly: no rho round binds the setup.

Every figure printed is the rounds alone, not a security level: -log2 of a query's error, the openings' extraction
(2^-160 a query) charged once. It has no term for the transcripts' collisions (one chain with a 40-byte state,
`evm_link::chain`; formal/README.md).
"""
from fractions import Fraction
import math

LOGQ = 192  # |E| = 2^192
EPS_OPEN = Fraction(1, 2 ** 160)

# MEASURED (tests/middle.rs): pi2's circuit of M's verifier, M's three claims each hashed with its tag (h40).
POSITIONS = {"D8t": (7_237_856, 7_493_192, 23), "S32": (3_365_760, 3_477_664, 22)}
D8T = (23, 8)  # N = 2^23, rows of 8
S32 = (22, 32)  # N = 2^22, rows of 32
PORTS = 80  # The largest number of outside tags J among the benchmark classes.


def bits(x):
    return -math.log2(x)


def err(num):
    return Fraction(num, 2 ** LOGQ)


def stack_vars(words, floor=16):
    """StackLayout::new: the placed words' log2 (rounded up), at least `floor` (16: leanPCS's smallest stack)."""
    return max(floor, (max(math.ceil(words), 2) - 1).bit_length())


def pi2_rounds(log_n, row):
    """pi2's rounds in D8t's rows (W's fold at rho): (label, error numerator over 2^192). Q holds H, q's two digits and
    the zero slot G (16 slots of N)."""
    n = 1 << log_n
    return [
        # Σ_V h − c(α) = Σ_p r_p / (α + p) over the N + J poles V ∪ T: nonzero unless every residue is (each pull the
        # push sent to it, each hole zero, each port's fingerprint F_J); its numerator below N + J; D vanishing on V_m
        # (α ∈ V ∪ T: N + J); a bad port's fingerprint matching at γ (degree 1).
        ("copy argument (α, γ): N + J poles, D's zeros, the fingerprints", 2 * n + 2 * PORTS + 1),
        # I = D² H + x Z_V D A + x² Z_V³ G + x D R, D = (α + x)(α + σ) (deg ≤ N), R ≤ 3N − 1: deg I ≤ 4N + 1.
        ("t: the copy identity as the claim on Q reads it (I, degree ≤ 4N + 1)", 4 * n + 1),
        (f"ρ: W's fold (degree {row - 1})", row - 1),
    ]


def pi2_block_rounds(log_n, row):
    """pi2's rounds with the block fold (Fast-Prover/High-Gas, docs/recursion.md; transcript
    `leanvm-rec-pi2v12-block`, `σ(t)` solved for): after t, the cubic P (Θ = P(0) + P(1)), a challenge x (3 / |E|),
    the half row's row / 2 values b(w_{r-1} + x), then ρ and one claim on W at (ρ, …, ρ^(row/4), w_{r-1} + x, w_r, …),
    the values' fold of degree row / 2 − 1 (15 / |E| in rows of 32). One claim on W, so no term for two claims on one
    table."""
    rounds = [x for x in pi2_rounds(log_n, row) if "W's fold" not in x[0]]
    rounds.append(("the block fold: one round of degree 3 (Θ = P(0) + P(1))", 3))
    rounds.append((f"ρ: W's fold of the half row (degree {row // 2 - 1})", row // 2 - 1))
    return rounds


def main():
    print("== π2's circuit of M's verifier (MEASURED)")
    for label, (small, large, log_n) in POSITIONS.items():
        for signatures, used, ports in [("8", small, 78), ("128 and 400", large, PORTS)]:
            print(f"  {label}, {signatures} signatures: {used:,} positions of 2^{log_n} "
                  f"({100 * used / 2 ** log_n:.1f}%), {ports} ports")
    print("\n== each commitment binding one codeword, the rounds alone (params/), not a security level")
    for label, (log_n, row), rounds in (
        ("Slow-Prover/Low-Gas, D8t's rows of 8", D8T, pi2_rounds),
        ("Fast-Prover/High-Gas, S32's rows of 32 with the block fold", S32, pi2_block_rounds),
    ):
        rs = rounds(log_n, row)
        worst = max(err(num) for _, num in rs)
        print(f"  π2, {label} (N = 2^{log_n}, W at 2^{stack_vars(1 << log_n)}, Q at 2^{stack_vars(16 << log_n)}):"
              f" {bits(worst + EPS_OPEN):.2f} bits (weakest {bits(worst):.2f})")
        for r_label, num in rs:
            print(f"      {r_label:72s} {bits(err(num)):6.1f}")


if __name__ == "__main__":
    main()
