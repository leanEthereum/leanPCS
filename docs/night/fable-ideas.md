# Night notes (`fable-ideas`): new PIOP designs for the two benchmarks

Design ideas only: nothing here is built or measured. Every figure is an **estimate** from the documents' measured
figures (`AGENTS.md` "Numbers", `docs/membership/V5Z.md`, `docs/leanvm/rec/SPEC-REC.md`, `PI2.md`), unless it says
"measured" and names its source. Base: `night-opt` (`4689893f`).

## 0. The cost model, itemised

`crates/evm_link/src/machine.rs`, `frame_tx_gas`: with `c` claims, calldata `B` bytes, frame `1 + 40 c` bytes,

- `floor = 64 · (B + 1 + 40 c) + 5,000 + 1,000 c`
- `standard = 16 · nonzero + 4 · zero (calldata and frame) + execution + 5,000 + 1,000 c`
- the transaction pays `max(standard, floor)`.

So at the floor: a claim is 3,560 gas, an element of `E` in calldata 1,536, a root 2,560, an out-of-domain answer
1,536. Where today's gas goes:

| | membership (37,312) | recursion (67,936) |
|---|---:|---:|
| statement / public input | 64 B, 4,096 | 32 B, 2,048 |
| two roots | 5,120 | 5,120 |
| two out-of-domain answers | 3,072 | 3,072 |
| values at the point | 6 (`X, C, Y, V, next_u, next_v`): 9,216 | 18 (16 fold values, `ξ`, `s`): 27,648 |
| claims | 3: 10,680 | 7 (π1's 3, fixed): 24,920 |
| base, the two index bytes | 5,128 | 5,128 |

Two remarks that shape everything below.

- **A claim's value is not a free channel.** The frame holds `K320(claim)`, which the contract recomputes, so it must
  derive every byte of the claim (root, answer, point, value) from calldata. A claim is free of calldata only when
  its value is a function of what is already there. The frame's payloads can be read as *inputs* (π2 does it for
  π1's three claims), never as carriers of something the contract cannot recompute (§7, negative results).
- **What a single-point claim can read.** A claim on a stack is `Σ_slots τ(slot) · f_slot(s)`, with `τ` a rank-one
  tensor over the slot bits and the row bits. Two consequences used below: (a) *a sum or a broadcast along an aligned
  coset is one tensor functional*, so it costs no position, no copy and no value; (b) the number of values a
  quadratic check needs is the dimension of the span of the tensor curve the claim's point runs over, not the row
  width times the number of polynomials (a line binds 2 combinations, a conic 3, a full `2 × 2` tensor 4).

The repository's EIP draft has since moved to one 40-byte statement per proof frame and a flat
`PCS_STATEMENT_GAS`: there a claim costs no gas and no frame bytes, only the contract's `K320` (about 800 gas of
execution) and the prover's aggregation. Under that model ideas 1's and 5's claim savings shrink to execution, and
ideas 2 and 4 (values) keep their full gain. The ranking in §8 gives both.

## 1. π2 on the linear copy argument with virtual pushes ("LC-VP")

**Observation.** π2 uses the logarithmic-derivative copy argument, `1/(α + w + βx) + 1/(α + P + κ + βσ)`. The push
value `P_v` (degree below `3N`) sits in a denominator, which is why `P` is committed, why `q_P`, `s = P(t)` and the
second claim on `Q` exist (`PI2.md` §9, "Two claims on `Q` are this PIOP's minimum"). v5z's *linear* copy argument
(`V3.md` §2) puts the value in the numerator. With virtual pushes:

  `h(x) = w(x)/(α + x) + (P_v(x) + κ(x))/(α + σ(x))`,  `Σ_V h = c(α) := Σ_J F_J/(α + τ_J)`.

- Residues: at a position `ℓ`, `w(ℓ) + push(σ⁻¹ ℓ)`; at an outside tag `τ_J`, the port's push. All poles are
  distinct (tags are positions, `τ_J ∉ V`), so the sum equals `c(α)` for all `α` iff every pull is the push sent to
  it and every port pushes `F_J`. No multiset argument, no `β`, no holes: a position nothing pushes to is forced to
  **zero** (its residue is `w(ℓ)`), so zero constants are free; a zero check is a push to any outside tag (in no
  `c`); a five-limb port becomes two ports (3 + 2 limbs, fingerprints `L_0 + Y L_1 + Y² L_2`), so no `γ` either.
- The identity: `Z_V q = h D + w (α + σ) + (P_v + κ)(α + x)`, `D = (α + x)(α + σ)`. Degrees: `h D < 2N`,
  `(P_v + κ)(α + x) < 3N` (`deg P_v ≤ 3N − 2 − 2^s`), so **`q < 2N` with `P_v` uncommitted**.
- The sum by the layout, as today: `H = x h'` with `h' = h + c(α) λ`, `λ` the top novel-basis polynomial scaled to
  sum 1 over `V` (the verifier adds `c(α) λ(t) D(t)`), `Q`'s slots `H, q_0, q_1, G` (the zero slot, weighed as in
  `PI2.md` §7).

**What changes.** `Q` holds 9 nonzero slots of `N` instead of 12 (no `P`, no `q_P`); one claim on `Q` (the
identity's), so **π2 has 3 claims** (`W`, setup, `Q`) and the recursion 6; the stream loses `s`; the setup claim
must give `σ(t)` and `κ(t)` apart (the `ξ = κ + βσ` trick needs the tag inside the fingerprint), bound by one claim
at a coordinate drawn after them. `κ` can also be removed: zeros are free (above), the round constants become role
variants on cosets periodic across permutations (about 86 more pairs), and each other constant is injected once as a
public term `c/(α + x_c)` of `c(α)` and forwarded: then the setup is `σ` alone (`2^24` words, one value).

**Cost.**

| | today | LC-VP, `κ` kept | LC-VP, no `κ` |
|---|---:|---:|---:|
| calldata | 593 B | 593 B (`−s`, `+κ(t)`) | 569 B |
| claims, frame | 7, 281 B | 6, 241 B | 6, 241 B |
| floor | 67,936 | `64 · 834 + 11,000 =` **64,376** | **62,840** |

The standard side: today 60,293; one claim's hash fewer (about −800) and no pushes' claim arithmetic, so it stays
below the floor. Prover: `Q`'s encode loses a quarter of its nonzero lanes (36 of 64 instead of 48), one `2^28`
opening goes (π2's four openings are 0.55 s today, `Q`'s two batched), and the coset pass drops `P`'s transforms and
`q_P`. Estimate −0.15 to −0.2 s of π2's 1.31 s, and about −1.5 GB at the peak (three slots of `N` words, their
codeword and tree share).

**Soundness** (as `Q/ε`). `α`: `R(α) = Σ_V h − c(α)` has at most `N + J` poles, so a wrong witness passes with
probability `≤ (2N + J)/2^192` over `W`'s list (today `(4N + 4)/2^192`). `t`: the identity as the claim reads it,
degree below `5N`, over `W`'s and `Q`'s lists, as today; no pushes' claim, so no `ρ`-degree-2 term. On leanPCS's
lists (`listHi` 825 and 277) the `t` round is `2^-(192 − 26.3 − 17.5) ≈ 2^-148`: π2 stays near 148 bits, the
recursion at π1's 139.6. Push values may be in `E` (ports' fingerprints): nothing above needs them in `K`.

**Risks.** (a) Constants without `κ` need a forward chain to every use: positions to count on the real circuit.
(b) The `G`-slot argument of `PI2.md` §7 must be redone with `D` a polynomial of the committed `σ` alone (simpler:
`D` no longer depends on `Q`). (c) Completeness: `α` a tag (`2N/2^192`).

**Prototype.** `crates/leanvm/rec/src/pi2/{prover,verifier,contract}.rs`: replace `h_on_v` by the linear `h`
(one inversion per position of `(α + x)(α + σ)`, `σ`'s part once per `α`... per proof), drop `P_SLOT`, `QP_SLOT` and
the pushes' claim; `tests/pi2.rs`'s cheats (`ConstH`, `AbsorbInG`, dishonest ports) carry over unchanged. First
step: `synth::small_d16v` with `κ` kept; measure `real_gas`.

