<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Night notes (`rd8t`): π2 in rows of 8, Keccak-f in two aligned arrays (D8t)

Base: `night-opt` (`6fbd6a5a`). The idea is `docs/night/fable-ideas.md` §2 ("D8t"). π1 (π1-rec4, its proof format, its
three claims) is unchanged; only π2's circuit (row width, Keccak-f gadget), and with it π2's verifier, prover and
contract, change.

## 1. Step 1, the go/no-go: the count (measured)

`crates/leanvm/rec/src/circuit/keccak8.rs` (D8t's Keccak-f), the units in rows of 8 (`units.rs`: Horner windows of 7
bits, a top window of 3, the `E` units whose slot operand cannot end there copied first), compiled from π1-rec4's
recorded verifier on the real proofs (`tests/circuit.rs`, `d8t_counts`, ignored; h6, 2026-12-19), π1's three claims
hashed (their `K320` payloads), the witness checked by `spec::Circuit::check` and the claims' hashes equal to the
vector's:

| | D16v, 128 sig. | **D8t, 128 sig.** | D16v, 400 sig. | **D8t, 400 sig.** |
|---|---:|---:|---:|---:|
| positions used (of `2^24`) | 16,450,528 (98.1%) | **15,967,064 (95.2%)** | 16,714,528 (99.6%) | **16,223,448 (96.7%)** |
| Keccak-f positions | 15,992,832 | 15,507,072 | 16,244,736 | 15,751,296 |
| other positions (glue) | 457,696 | 459,992 | 469,792 | 472,152 |
| regions / blocks | 18 / 33 | 14 / 26 | 18 / 42 | 14 / 25 |
| **selector pairs** | 197 | **110** | 305 | **118** |
| **the verifier's formulas: terms / products** | 454 / 176 | **121 / 25** | 454 / 176 | **121 / 25** |
| fold values at `t` | 16 | **8** | 16 | **8** |

**It fits, with room**: 483,464 positions fewer than D16v at 128 signatures (−2.9%), and the glue (packings, `E`
units, free bits, ports) costs about the same in rows of 8 (+0.5%). Beyond the eight fold values, the verifier's work
collapses: 110 selector pairs instead of 197 (305 at 400 signatures, where D16v had no room to pad its regions), and
121 formula terms instead of 454. So the standard side, which binds once the stream loses 192 bytes, drops too.

### The gadget (what was counted)

A round is two arrays of rows of 8, each aligned with one layer:

| region | rows a round | roles (pull: push) |
|---|---:|---|
| `keccak8/theta`, a θ column `(x, ·, z)` | 320 | 0–4 (`A_(j−1)[x, y, z]`): `b = c_y + c_7`, to the Χ row of `ρπ(x, y, z)`; 5, 6 (free ends): `C_j[x][z] = Σ_(y<5) c_y`, to two D slots; 7 (`D_j[x][z]`): spare (a constant, or junk) |
| `keccak8/chi`, a χ row `(·, y', z')` | `64 · planes` | 0–4 (`b`): `χ_x = c_x + c_(x+2) + c_(x+1) c_(x+2)` (+`RC` by `κ` at plane 0, role 0); 5 (`C_j[x−1][z]`): `D_j[x][z] = c_5 + c_6`, to its Θ row's role 7; 6 (`C_j[x+1][z−1]`): spare; 7: a forward (unused) |
| `keccak8/d` | the last round's D values no Χ row holds | four D units (`D = c_(2u) + c_(2u+1)`, then a spare slot) |

- **Every Keccak value has fan-out one**: no forward carries one (D16v forwards each `D` through four rows and chains
  the partial sums). `A_(j−1)` ends at its Θ row, whose column sum `C_j` is its own; `C_j[x][z]` is pushed twice
  (roles 5 and 6), each copy ending at one of its two consumers' D slots; `D_j[x][z]` ends at its Θ row's role 7, read
  by the row's five `b`; each `b` ends at its Χ row. Round `j`'s 320 D values are made in round `j`'s 320 Χ rows (one
  a row), so there are no `kprep` nor `kd` rows.
- **`24 · 640 · 8 = 122,880` positions a permutation** (D16v 128,000); a digest's (the last round's Χ rows of plane 0
  only, its 256 other D values in 64 `keccak8/d` rows) 121,344 (D16v 123,904).
- Degree ≤ 2 throughout; every placed cell is read by a formula of its row (role 7 by roles 0–4, the Χ row's role 6 by
  role 5): the layout's invariant (`Builder::finish`).
- ι: `κ = RC_j[z']` at the plane-0 Χ rows' role 0. The input's constants (padding, capacity) take Θ rows' spare role 7.

## 2. The full π2 (in progress)

(to follow: π2's circuit, the witness plan, the prover, the verifier and contract at `r = 3`, the transcript tag, the
tests, the gas, the timings.)
