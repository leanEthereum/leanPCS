<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `pi1piop`: can π1's PIOP shrink π2 to `2^22` (S32) or `2^23` (S16)? No: Flock's sumcheck chain is the floor

Base: `zk-with-basic-WHIR` `e4725d84` with π1-rec5 (`docs/night/pi1fs.md`, cherry-picked). Question: change π1's PIOP
(Keccak-256 Fiat–Shamir kept, at least 128 bits, leanPCS point claims kept) so that π1's transcript costs at most
about 56 Keccak-f at 8 signatures (then S32 fits `2^22`: about half of S32's prover at the S32 fold's 64.5K gas), or
at most 61 (S16 fits `2^23`, 53.8K gas).

**The answer is no, for any π1 that proves the Keccak-f rows with Flock, whatever its packing, block, skip or
transcript order.** At 8 signatures every such π1 costs **at least 68 Keccak-f** (with 32-bit packing and a denser block,
neither leanVM's), and at least **75** with leanVM's 64-bit `q_flock` and π1's block, against the 55 (S32 at `2^22`), 61 (S16 at `2^23`) and 47 (D8t at `2^23`) the targets need.
π1-rec5 is at 85. The cost comes from three sumchecks that must run one after the other (§2). Nothing was built: no
change of π1 at 8 signatures crosses a power of two of π2's `N`, so none would change the gas or the provers' times
(§4). This branch holds π1-rec5's two commits and this note.

## 1. The budgets (8 signatures, measured on the earlier branches)

| π2 | `N` | Keccak-f that fit | π1's three claim hashes | **π1's transcript must be** |
|---|---|---:|---:|---:|
| D8t | `2^23` | 65 | 18 | **≤ 47** |
| S32 (fold or not) | `2^22` | 73–74 | 18 | **≤ 55–56** |
| S16 | `2^23` | 79 | 18 | **≤ 61** |
| (π1-rec4 / π1-rec5 today) | | | | 99 / 85 |

The claim hashes are fixed: the EIP's statement hashes each claim (`h40("leanPCS-claim", c)`), and a claim at 23
variables is 642 bytes, 6 Keccak-f. A smaller point would shrink them, but the point has as many coordinates as the
largest stack has variables (§2, step 7).

## 2. The floor: three sumchecks in a chain

A challenge is one Keccak-256 call, at least one permutation, and it can only be drawn after the message it follows
has been absorbed. A sumcheck round of a summand of degree 2 per variable costs one permutation per variable. Its 2
scalars and the 32-byte state take 81 of a block's 136 bytes. Binding two variables at once sends 8 scalars, two
blocks (SPEC.md §14.3), so no round shape does better. Flock's verifier needs, **in this order, each step needing the
previous one's challenges**:

| step (64-bit `q_flock`, skip 3, `log_n = 17 + h_SHA3`) | why it cannot move earlier | Keccak-f at 8 signatures (`log_n = 28`) |
|---|---|---:|
| 1. the seed, then `C1`'s commitment, then the zerocheck's eq point | `q_flock` is in `C1` | 2 (80 + 88 bytes: never one block) |
| 2. the univariate skip's 8 values | they depend on the eq point | 2 (192 B) |
| 3. the zerocheck's `log_n − 3` rounds | | 25 |
| 4. `v_a`, `v_b`, then the lincheck's `α` | the zerocheck's end | 1 |
| 5. the lincheck's 11 rounds over the block's word bits | its claim is at the zerocheck's point | 11 |
| 6. the 64 slices `ẑ(i, p)`, then the ring map | `p` is the lincheck's point | 12 (1,536 B) |
| 7. the sumcheck that turns the ring switch's claim into a point claim, over `q_flock`'s `log_n − 6` variables | its weight `Φ(eq(p, ·)) = Σ_(k<64) c_k eq(p^(2^k), ·)` needs `p` and the map | ≥ 22 (π1 runs it as the batch over the stack's 23) |
| **chain** | | **≥ 2 log_n + 19 = 75** (π1-rec5 runs these steps in 76) |

π1-rec5's other 9 Keccak-f are `C2`'s call (`t`) and the 41 values at `t` that find no room in Flock's calls. With
every value carried, π1's PIOP as it is reaches 76 to 77 at best, which also matches the byte bound of pi1fs.md §4.

**Why step 7 cannot overlap steps 3 to 5.** A leanPCS claim is a point claim. The ring switch's weight is a sum of 64
`eq` factors at the Frobenius conjugates of `p`. Each factor reads every coordinate of `p` (its slot part from the
lincheck, its instance part from the zerocheck) and is scaled by the map `c_k`. So no round of step 7, not even over
the instance variables, can be computed before steps 5 and 6. The other ways of ending step 7 cost more:

- 64 claims (the values `q̂(p^(2^k))`), over the cap of 16 a statement;
- the lincheck merged into the batch: circular, as SPEC.md §13 notes;
- a weight with low rank across the packing bits, so that step 5 could go: Keccak's rotations give one rank-1 term
  for each distinct ρ offset, about 26 sets of slices.

Every other relation (the bus, the heap, `Q_W`) can share step 7's rounds, as the batch does today, or run beside
step 3. Running it beside step 3 does not shorten the chain and adds a fourth claim (pi1fs.md §4).

## 3. What changes the chain, and by how much

| change (none is leanVM's witness today) | Keccak-f of the chain at 8 signatures |
|---|---:|
| π1's PIOP as it is (π1-rec5: 85 with `C2`'s call and the values left) | 75 |
| 32-bit `q_flock` (32 slices: 6 Keccak-f; the lincheck 12 rounds; step 7 one more variable; `C1` doubles) | 71 |
| 16- or 8-bit packing (slices 4 or 2 Keccak-f; the lincheck and step 7 each one or two longer) | 71 |
| the denser block, `2^16` slots per permutation (FLOCK.md: `C` general, `v_c` sent, a third fold) | 72 |
| both | 68 |
| a larger skip (4: 16 values, 4 Keccak-f for 4 variables; 5: 32 values, 6 for 5) | 76, 77 |

With `C2`'s call (`t`) and π1's three claim hashes, the best case is **87 Keccak-f in π2, against 79 (S16, `2^23`)
and 73 (S32, `2^22`)**. The chain is about `2 log_n + 15` at best, so S32 at `2^22` would need `log_n ≤ 19`, that is
at most 4 Keccak-f rows in the statement (S16 at `2^23`: `log_n ≤ 22`, 32 rows). At 8 signatures there are `2^11`.

**Without sumchecks.** The other route is to prove Keccak-f as π1 proves its other tables: quotient identities at
`t`, no rounds. χ's AND on 64-bit words is no operation of `K`, so the bits would have to be unpacked, about `2^28`
committed words instead of `q_flock`'s `2^22`, with an `E`-valued quotient twice as long. That makes π1's commitments
about 64 times larger, which would cost far more prover time than halving S32 saves. Binius-style packing with a
sumcheck and a ring switch is what makes Flock cheap, and it is also where the rounds come from.

## 4. Consequences

- **Nothing to build at 8 signatures.** π2's `N` is a power of two. Every π1 above keeps D8t at `2^24`, S16 at `2^24`
  and S32 at `2^23`, so the frame, the gas and π2's prover stay those of the earlier branches. The S32 fold stays
  **930 B, 64,520 gas, at `2^23`** with π1-rec4 or π1-rec5. π1-rec5's own measurement (pi1fs.md §0) found no
  measurable change in π1's prover. The S32 fold on π1-rec5 was not re-measured end to end: its `N`, frame and claims
  are the fold's with π1-rec4.
- **The closest point** is π1's PIOP as it is with every value at `t` carried: 76 to 77 Keccak-f, 8 below π1-rec5.
  That is worth building only together with something else that needs room in π2's `N` (pi1fs.md §5).
- **The prover lever stays in π2.** Halving S32's positions needs a cheaper Keccak-f gadget in π2 (S32: 49,152
  positions a Keccak-f), or π1 not hashed in π2 at all, not a smaller π1. At 49,152 positions, `2^22` holds 73 Keccak-f
  and Flock's chain alone takes 75.
- **Soundness.** No protocol was changed, so π1-rec5's figures stand: 137.63 bits at 8 signatures as `Q/ε` on
  leanPCS. The floor in §2 is a counting argument about transcripts, not a soundness claim.
