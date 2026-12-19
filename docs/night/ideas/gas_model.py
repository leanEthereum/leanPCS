#!/usr/bin/env python3
"""Gas model of the two benchmarks, as crates/evm_link/src/machine.rs::frame_tx_gas computes it.

total = max(standard, floor), with c claims:
  pcs      = 5,000 + 1,000 c                        (dependency_gas)
  frame    = 1 + 40 c bytes                         (PCS_SCHEME, then one K320 payload a claim)
  standard = 16 nz + 4 z  (calldata and frame)  + execution + pcs
  floor    = 64 (calldata + frame)                               + pcs

The baselines reproduce the measured reports exactly (37,312 / 31,597 and 67,936 / 60,293). A design changes
calldata bytes, claims and execution; execution deltas are estimates (marked in ideas.md).
"""

E = 24      # an element of E = GF(2^192)
ROOT = 40   # a leanPCS root
COMMIT = ROOT + E  # root and out-of-domain answer


def gas(calldata, zero_calldata, claims, execution, zero_frame=0):
    frame = 1 + 40 * claims
    pcs = 5_000 + 1_000 * claims if claims else 0
    std = 16 * (calldata - zero_calldata) + 4 * zero_calldata
    std += 16 * (frame - zero_frame) + 4 * zero_frame + execution + pcs
    floor = 64 * (calldata + frame) + pcs
    return dict(calldata=calldata, claims=claims, frame=frame, standard=std, floor=floor, total=max(std, floor))


# execution of one declared claim's check (V5Z160.md §6: 752 / 800 / 836 at n = 24 / 26 / 28)
CLAIM_EXEC = 800
# execution of one more revealed element read and absorbed (a CALLDATALOAD, a mask, its share of a Keccak block)
VALUE_EXEC = 60

designs = {}

# ---- membership (v5z on leanPCS) ----
m0 = dict(calldata=337, zero_calldata=3, claims=3, execution=16_305)
designs["M0 v5z (baseline)"] = m0
# M1: full domain (the superseded algebra: X, C, V+Y, one wiring value) + v5z's masks and padding rows
designs["M1 full-domain v5z (4 values)"] = dict(m0, calldata=337 - 2 * E, execution=16_305 - 2 * VALUE_EXEC)
# M2: frame index found by a scan instead of a calldata byte
designs["M2 frame scan (-1 B)"] = dict(m0, calldata=336, execution=16_305 + 60)
designs["M1+M2"] = dict(m0, calldata=337 - 2 * E - 1, execution=16_305 - 2 * VALUE_EXEC + 60)
# lower bound of the family: statement 64 B + index byte, 2 commitments, 4 values, 3 claims, no frame byte
designs["M* family floor (2 commits, 3 claims, 4 values, no index byte)"] = dict(
    calldata=64 + 2 * COMMIT + 4 * E, zero_calldata=0, claims=3, execution=15_500)

# ---- recursion (π2v5 over π1-rec4 on leanPCS, 128 signatures) ----
r0 = dict(calldata=593, zero_calldata=2, claims=7, execution=34_345, zero_frame=0)
designs["R0 pi2v5 (baseline)"] = r0
# R1: one claim on Q (no committed P: d_push from P_v, q below 4N, 32 slots) -- s not sent, one claim fewer
designs["R1 one claim on Q, no s"] = dict(r0, calldata=593 - E, claims=6,
                                          execution=34_345 - CLAIM_EXEC - VALUE_EXEC + 300)
# R2: rows of 8 (D8v) at N = 2^25: 8 fold values instead of 16
designs["R2 D8v at 2^25 (10 values)"] = dict(r0, calldata=593 - 8 * E, execution=34_345 - 8 * VALUE_EXEC - 400)
designs["R1+R2 (D8v, one Q claim: 9 values, 6 claims)"] = dict(
    r0, calldata=593 - 9 * E, claims=6, execution=34_345 - CLAIM_EXEC - 9 * VALUE_EXEC - 100)
# R4: rows of 4 (D4v) at N = 2^26: 4 fold values (+ xi, s)
designs["R4 D4v at 2^26 (6 values)"] = dict(r0, calldata=593 - 12 * E, execution=34_345 - 12 * VALUE_EXEC - 600)
# R5: pi3 wrapper: a membership-style bit-gate SNARK (full domain, no ZK) of pi2's verifier;
#     pi2's commitments and values leave calldata, pi3's 2 commitments and 4 values enter; 3 more claims
designs["R5 pi3 wrapper (bit gates, full domain)"] = dict(calldata=32 + 2 * COMMIT + 4 * E + 1, zero_calldata=0,
                                                          claims=10, execution=17_000)
# R6: pi2 itself as bit gates (membership-style, full domain): 2 commits, 4 values, 3 claims of its own
designs["R6 pi2 as bit gates at 2^24 rows"] = dict(calldata=32 + 2 * COMMIT + 4 * E + 1, zero_calldata=0,
                                                   claims=6, execution=17_000)
designs["R* family floor (pi1's 3 + 3 claims, 2 commits, 4 values)"] = designs["R6 pi2 as bit gates at 2^24 rows"]


def main():
    base = {"M": None, "R": None}
    print(f"{'design':64} {'calldata':>8} {'claims':>6} {'standard':>9} {'floor':>7} {'total':>7} {'vs base':>8}")
    for name, d in designs.items():
        g = gas(**d)
        line = name[0]
        if base[line] is None:
            base[line] = g["total"]
        delta = g["total"] - base[line]
        print(f"{name:64} {g['calldata']:8} {g['claims']:6} {g['standard']:9} {g['floor']:7} {g['total']:7} {delta:+8}")
    # the floor/standard crossover: bytes that can be cut at 64 gas each before the standard binds
    for name in ("M0 v5z (baseline)", "R0 pi2v5 (baseline)"):
        g = gas(**designs[name])
        print(f"{name}: floor - standard = {g['floor'] - g['standard']}, "
              f"so about {(g['floor'] - g['standard']) // 48} calldata bytes save 64 gas each, later ones 16")


if __name__ == "__main__":
    main()
