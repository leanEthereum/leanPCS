<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Lean plan for v5z: soundness and zero knowledge over plain WHIR

**History.** The plan (2026-12-17) of v5z's Lean port, carried out; kept because the Lean files' headers cite its work
packages (WP0, WP-A … WP-R). What is proved now: [`formal/README.md`](../formal/README.md) and
[`../AGENTS.md`](../AGENTS.md), "What is proved and tested". Names below that the port renamed or removed are as
planned, not as built. The port is of v5z on the previous PCS (leanVM `c445e3d5`'s WHIR); the deployed proof opens
with leanPCS, to which the Lean is not yet adapted ([`membership/V5Z160.md`](membership/V5Z160.md) §9).

**v5z** is the membership protocol of [`membership/V5Z.md`](membership/V5Z.md): the
half domain of [`membership/V5.md`](membership/V5.md), **statistically zero knowledge over plain WHIR** (leanVM's
WHIR as is; no zero-knowledge PCS, no zero-knowledge wrapper), the masks in the committed layouts
([`ZK_PLAIN_WHIR.md`](ZK_PLAIN_WHIR.md)) and in the padding rows.

- **Soundness** ([`V5Z.md`](membership/V5Z.md) §3): V3's linear copy argument (one challenge `α`); the gate and the
  pins merged into the quotient with the fixed `Y³ = Y + 1 ∉ K`; the pole condition **(P5z)** of
  [`V5Z_POLES.md`](membership/V5Z_POLES.md) (a peeling of the errors' part `B(α)`, proved on paper, evaluated on
  `membership()` by `crates/membership/quotient/src/half.rs`); `T`'s claim with `s`-dependent kind and digit
  coordinates (`ζ = Z' y`, the `b` correction); `Σ_{T'} h = 0` by `P = y h`, `P(0) = 0`.
- **`W = (ũ, ṽ)`** (`2^24` words) in the **`h, a` layout** (`2^26`; Theorem 1, Lemma 3).
- **`T = (q, P)`** in the **kernel layout with partner lanes** (`2^28`; Theorem 5, Lemma 6, `ZK_PLAIN_WHIR.md` §9):
  the limb bits in-lane with fixed weights (`Y²`, `Y`; the limb slot `(1, 1)` masks only), lane bit 0 `a` at the
  Boolean coordinate `0`, a mask in `N` (dimension 5) at every lane group and in-lane position, uniform on a fixed
  sparse subspace `M` (§9.4). Construction: `cancel_kernel`, `crates/pcs_claim/src/mask.rs`.
- **The index** (`σ_u, σ_v`, `2^24`), public. Three claims (witness, wiring, copy), one opening each.
- **Revealed**: `X, C, Y, V, next_u, next_v` and the two answers (8 elements, +3,072 gas).
- **Padding rows** (315,689 of `2^22`): `X, C, Y` uniform, `V = Y + C + X C`, every cell a fixed point of `σ`
  (`half::padded_sigma`); they make `X, C, Y, V` uniform (`V5Z_HIDING.md`, referenced by V5Z.md, **not yet in the
  tree**).

The target end theorems, analogues of today's, with **zero knowledge of the deployed prover** (`realPcs`):

```lean
theorem V5z.knowledgeSoundness : PcsQuotient5.KnowledgeSoundness V5z.ksBound     -- no hypothesis
theorem V5z.completeness_end (hW : WiringCheck5) : PcsQuotient5.Completeness V5z.deltaPcs
theorem V5z.zeroKnowledge_plain (fuel : ℕ) :
    ZeroKnowledgeWith5 (realPcs fuel) V5z.simulator (fun Q ↦ εW Q + εT Q + εrev + εfs)  -- no PcsZeroKnowledge
```

`ZeroKnowledgeWith5` is today's `ZeroKnowledgeWith` (`Statement/PcsQuotient/Security.lean`: a two-sided bound on a
Boolean distinguisher's acceptance probability, its at most `Q` permutation calls after the proof) for v5z's proof
type. The simulator sees the statement only and programs nothing: it runs the real WHIR prover on dummy tables with
fresh masks.

## Status (2026-12-17)

v5z is the deployed membership protocol. `formal/V5z` gathers the end theorems (`V5z.End.*`, each with its axiom
check); `formal/v5z-build.sh` builds every v5z library, the executables and `V5z`.

| | state |
|---|---|
| **Knowledge soundness** | **done, no hypothesis**: `V5z.knowledgeSoundness`, `ksBound5_le` (`(Q + 2^22) · 2^-126 + 2^-378`), WP0, J1–J3, K1, K2, L, M |
| **The contract** | **done**: `Evm5.evm_accepts_iff_verifyWith` (WP-R) |
| **(P5z), the row count** | **done, by structure**: `Kc5Deployed.p5z_deployed`, `Kc5Circuit.usedR_eq_count` |
| **Zero knowledge over plain WHIR** | **done, under the evaluated `WiringCheck5`**, no `PcsZeroKnowledge` hypothesis: `V5z.End.zeroKnowledge_plainWhir`, `zkBound_le'` (`(Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123` for `Q ≤ 2^64`, about `2^-89 + Q · 2^-119`, 119 bits as `Q/ε`); the chain and the simulator (WP-P); the revealed scalars' step (`V5z.End.stepReveal`: WP-N's values, `valuesClose_closed`; the masks' uniformity, `maskWUniform`, `maskTUniform`; WP-O's phase, `phaseGood5_masks`); Theorems 1 and 5 at a fixed point (WP-A–I) and with the point after the commitment, lifted to v5z (`StepT`: `V5z.StepWT.stepT_tight`; `StepW`: `V5z.StepWT.GlueW.stepW_tight`). Scope: one proof, the distinguisher's queries after it, the prover's coins uniform (ChaCha12 in the Rust: computational there) |
| **Completeness** | **done, under the evaluated `WiringCheck5`** (WP-Q): `V5z.End.completeness`, `≤ 2^-166` |
| **`WiringCheck5`** | **evaluated** (`lake exe membership-v5z-wiring-check`: `c₀ … c₄ = 12547470161698479193, 5287901263603474502, 1088465089426765114, 0, 0`, `wiringCheck5B = true`; about 20 minutes; h5 and h3); not proved in the kernel |

## 0. What exists

**The membership Lean** ([`formal/README.md`](../formal/README.md)). `Statement` (relation, transcript, `reduceWith`,
`verifyWith`, the honest prover `proveWithPcs` over `PcsOps`, `realPcs`, extractor, `zkSimulator`, experiments);
`Kc3` (F1 over one abstract field `F`: `Kc3.Params`, `identity`, `Accepts`, `card_round1_le`, `card_round2_le`,
`card_round3_le`, the pole lemma `card_pole_le`/`card_round1_core`, `consistent_sum`, `Params.ofCantor`,
`roundError_deployed`); `Kc3Circuit` (F0: rows, wiring (`Kc3Wiring`: σ the cyclic successor in each slot's list),
**`Pole.lean`: the pole condition proved from the rows and the wiring, nothing evaluated**,
`relation_of_sat_deployed`, honest cells, dump test); `EndToEnd/PcsBridge` (`claimsAt_spec`, `accepts_of_claims`,
`readTM`, `matches_ofCantor`); `SoundPcs`, `ComposePcs/Chain2`, `EndToEnd/Soundness` (`pcs_sound_oracle` at 24, 24, 28
variables, `ood_binding_coords`, the two-root chain, the RPM transfer, `knowledgeSoundness`); `EndToEnd/Completeness`
(the honest tables are F1's messages; `ProverOpening.lean`, the real openings accepted); `EndToEnd/ZK`; `EndToEnd/Evm`.

**The ZK proof** (`EndToEnd/ZK`, 7,771 lines). `zeroKnowledge_of_pcs` assumes `PcsZeroKnowledge pcs sim εpcs`.
Generic and reusable (about 3,000 lines): `PcsTrace` (`RProg`, `trace_le`, `trace_le_approx`: identical until bad
with adaptive answers, generic in query and answer types), `PcsFresh` (`CloseF` and its calculus, `FProg`, `close`:
the lazy permutation against fresh uniform answers, `badB`), `PcsCoins`, `PcsReplay`, `PcsBad`/`PcsBadQ` (`pmax`,
`δq`, `prEvent_inj_le`), the injectivity lemmas (`PcsAdds`, `PcsNF`, `PcsInj`, `PcsExtract`),
`QuotientSecurity/ZeroKnowledge.lean` (`probOutput_map_uniform_of_fibers`, `card_fiber_affine`), `PcsGroup1Alg`
(`finrank_KE`, `Indep2`, `Indep3`, `indep3_inv`, `kernel4`), the counting of `PcsSpan`/`PcsGroup1Prob`
(`prEvent_hit*`, `prEvent_coord`, `card_rootSet`, `prEvent_inK_poly`), `QuotientSecurity/Distance.probEvent_le_add_of_eq_on`.
Protocol-specific (about 4,000 lines, redone or retired): `Zk.lean`'s `Coins`, `Reveal`, `challengePhase`,
`finishOpenings`; Group 1 (2,232 lines); `PcsSlack`, `PcsSpan`; `PcsPhaseF`, `PcsStream`, `PcsPhi`, `PcsIdealC`,
`PcsBadPhase`, `PcsFSClosed`.

**No Lean exists for the masked layouts or for (P5z).** Theorems 1 and 5, Lemmas 3 and 6 are Rust checks
(`mask.rs`) and arguments in `ZK_PLAIN_WHIR.md`; (P5z) is `half.rs` and `V5Z_POLES.md`.

**leanerVM `mumbai`** (`formal/leanervm` → `h3:/root/pcs-quotient-fv/leanervm`, `6175f1a0`; §4): the verifier, **a
complete honest WHIR prover** (all levels, Merkle trees, grinding), the encoding, ROM and RPM models,
identical-until-bad tools. **No zero knowledge, hiding or simulation of any kind**; no Frobenius or trace; unsalted
leaves.

**Rust.** v5z's layouts and pole check exist (`pcs_claim::mask`, `half.rs`) and the prover is prototyped
(a timing example, since removed); v5z's `protocol.rs` (prover, `reduce`, transcript), its contract and its
Lean-facing writers are **not built**. `Statement5` transcribes them, so it waits on them (R9).

## 1. Reused, adapted, new

| | as is | adapted | new |
|---|---|---|---|
| **Fields, Keccak, models** | `Field/F192`, mumbai's `K = BF64`, `E = BF64.Ext3`, `keccak256With`, `RandomPermutationOracles`, `lazyRandomPermutation`, `edgeOracle` | — | Frobenius `φ`, `Tr` of `E/K`; Lemma 4 (a)–(c) |
| **Statement** | `Relation`, `Domain` (`point`, `S`, `novelEval`, Cantor basis), `Transcript.Chain`, `PcsOpening` (`pcsClaimBytes`, `oodPointWith`, `tableEval`), `Security`'s `Distinguisher` | `Circuit` (padding rows, `padded_sigma`), `Reduction` → `reduceWith5` (label `membership-v5z`), `Verifier`, `Prover` (`proveWithPcs5`), `Extractor` (`W`'s data half; `T` through the fixed limb weights at `a = 0`), `Zk.lean` (`Reveal5`, `challengePhase5`, the simulator), `Circuit.errorsHaveTheirOwnPoles` → `peel` | `MaskHA.embed`/`embedPoint`, `MaskKer.embed`/`point` (executable), `Coins5`, `halfLabel` |
| **F1** (`Kc3`) | `States`, the `roundError` pattern, `Cantor.sum_cells_eq_zero` (on `T'`), `Conic`'s style | `RoundOne.consistent_sum` (`ζ = Z' y`, `b`), `RoundTwo` (`deg I ≤ 4n'`), `RoundThree` (the witness claim's rank-one points span `E⁴`; the wiring claim; the copy claim) | `Kc5`: half domain, linear copy argument, `Y³` merge over `K ⊂ E`, the residue equations and (P5z)'s theorem |
| **F0** (`Kc3Circuit`) | `KeccakGadget`, `Semantics`, `Secret`, `Words`, `Membership` (`relation_of_sat`), `Kc3Wiring`'s slot cycles | `Rows`, `Wiring` (padding rows' fixed points), `Honest` (padding fill), `Closed`, the dump test | `Kc5Circuit.Pole`: (P5z) of the deployed wiring |
| **PCS soundness** | `WhirBridge` (`pcs_sound_oracle`, `ood_binding_coords`, `pcs_union_sound_oracle`), `ComposePcs/Chain2`, `SoundPcs/Stages`, `SoundPcs/Opening` | `SoundPcs/Deployed`, `Tables` (sizes 26, 24, 28; `Whir.Admissible 26`, `δc 26` by `decide +kernel`), `PcsBridge` (`readTM` → `readT5`), `EndToEnd/Soundness` | the layouts' readings |
| **ZK** | the generic files above | Fiat–Shamir phase, hybrid (`PcsHybrid`, `PcsEnd`), revealed scalars (Group 1 → padding rows) | view model and its factorization, coupling, Lemmas 3 and 6, the bad sets, Merkle hiding, Theorems 1 and 5, the end theorem over `realPcs` |
| **Completeness** | `E2ECompleteness`'s probability layer, `ProverOpening`, `UniKeccakComplete/K/PcsProver.lean` (`pcsProveH_eq_prove`) | `PcsH*` (honest tables), sizes, `b`'s denominator (`WiringCheck5`) | masked tables accepted |
| **EVM** | `Implementation`'s interpreter | `Graph.lean` regenerated, `Evm/*` | — |

Retired for v5z (kept where the leanVM line imports them): the slack words, `b_0, b_1`, `εslack`, Group 1's answer
part, the 16 random rows, `PcsZeroKnowledge` and the ideal PCS as the ZK route.

## 2. The new modules and their main statements

Each a Lake library under `formal/` with a `#guard_msgs` axiom check. `K`, `E` abstract in the algebra
(`[Field K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]`, `finrank K E = 3`), concrete in the instances, as `Kc3`
is with `F`. Statements are Lean-like; names are proposals.

### (a) v5z's statement and circuit on the half domain

**`Statement5/PcsQuotient5/*`** (transcription of v5z's `protocol.rs`; differential-tested as today):

```lean
def halfLabel (c : ℕ) : K := point (c >>> 1) + (if c % 2 = 1 then γ else 0)   -- half::label, γ = β_23
structure ReductionProof5 where
  witness table : CommitmentScalars;  vals : Vector E 4;  nextU nextV : E       -- X C Y V; σ_u(s), σ_v(s)
def claimsAt5 (stmt) (α s c₀ c₂₃ r : E) (vals : Vector E 4) (nextU nextV : E) : Option Claims
def reduceWith5 (index : Commitment) (stmt : Statement) (p : ReductionProof5) : m (Option Reduced5)
def MaskHA.embed (data R : Array K) : Array K;   def MaskHA.embedPoint (p : List E) : List E  -- 1 at h, 0 at a
def MaskKer.embed (data : Array K) (m : MaskKer.M) : Array K;  def MaskKer.point (p : List E) : List E
structure Coins5 where
  pad : Fin padRows → K × K × K                    -- X, C, Y of each padding row
  maskW : Fin (3 * 2^24) → K                        -- W's every non-data word
  maskT : MaskKer.M                                 -- coordinates on §9.4's subspace M (about 11 M words)
def Circuit.paddedSigma (c : Circuit) : Array ℕ     -- half::padded_sigma
def peel (sigma : Array ℕ) : Peeling                -- half::peel, the evaluated form of (P5z)
def proveWithPcs5 (pcs : PcsOps m Hd) (fuel) (circuit) (stmt) (cells₀) (coins : Coins5) : m (Option Proof5)
```

**`Kc5Circuit`** (F0, from `Kc3Circuit`):

```lean
theorem Kc5Deployed.halfLabel_bijective : Function.Bijective (halfLabel · : Fin (2^24) → span β_0..β_23)
theorem Kc5Deployed.padding_sat (x c y : K) : gate x y c (y + c + x * c) = 0
theorem Kc5Deployed.p5z_deployed : (deployedParams5 B).P5z           -- (P5z) of membership 22 with padded_sigma
theorem Kc5Deployed.relation_of_sat_deployed5 (h : P.Sat stmt w) : ∃ sec, Relation stmt sec
```

`p5z_deployed` **by the structure**, as `Kc3Circuit/Pole.lean` is today, following V5Z_POLES.md §4 and the corollary
by cycles: every `V`-cell edge is unowned, so every output cycle is seeded; a row reading an output at `X` or `Y`
joins a seeded cycle (χ rows at `X`; XOR and packing rows at `Y`; input rows on their own output cycle); the zero,
one and three cycles hold unowned or anchor edges; the padding rows' `X`, `Y` cells are fixed points (double poles,
resolved at once). The Lean form is the peeling order itself (an explicit well-founded order on terms: padding
rows, then rows by the slot cycles of `Kc3Wiring`), so no union–find need be formalized. **Fallback**: an evaluated
check `lake exe membership-p5z-check` running `peel` (linear in the cells; `half.rs` runs it in under 1 s), a
`Prop` like `WiringCheck` (the kernel cannot run it at `2^24` cells).

### (b) PIOP knowledge soundness, composed with WhirBridge

**`Kc5`** (F1, abstract over `K ⊂ E`):

```lean
structure Kc5.Params (K E) where
  T' : Finset K;  γ : K;  hγ : γ ∉ T';  label : Cell ≃ span … ;  σ : Equiv.Perm Cell
  sigmaU sigmaV : E[X];  hσ : …;  pins : Fin 11 ↪ Cell;  hpinsC : ∀ k, role (pins k) = C
  hSum : ∀ p : E[X], p.natDegree + 2 ≤ T'.card → ∑ y ∈ T', p.eval (ofK y) = 0
-- I := y Z' q + (D_u D_v) P + y · rest,  rest = ũ S_u D_v + ṽ S_v D_u + Y³ [(Z'/Z_{P'}) (ũ + v) D_v + Z_{R'+1} G]
def identity5 (stmt) (g : Msg₁) (R : TMsg5) (α : E) : E[X]

-- V5Z_POLES §1: on T' the identity fixes h, and Σ h = A(α) + Y³ B(α)
theorem Kc5.sum_eq_A_add_Y3B (h : P.Consistent5 stmt g R α) (hα : ∀ c, α ≠ ofK (label c)) :
    ∑ y ∈ T', hPoly.eval (ofK y) = (A g).eval α + Y³ * (B stmt g).eval α     -- A B : RatFunc K
theorem Kc5.merge_Y3 {A B : RatFunc K} (h : A.map ofK + Y³ • B.map ofK = 0) : A = 0 ∧ B = 0
theorem Kc5.linearCopy_residues (w : Cell → K) : A w = 0 ↔ ∀ c, w (σ c) = w c          -- V3 §2

-- V5Z_POLES §2–3: owned edges, the residue equations (R1), (R1'), (R2), the peeling
def Kc5.owns (t : Term) (c : Cell) : Prop               -- a row owns its X, Y cells' edges; a pin its cell's
inductive Kc5.Peeled : Finset Term → Prop                -- the peeling as an inductive (or a list order)
def Kc5.P5z : Prop := Kc5.Peeled univ
theorem Kc5.residue_eq (hB : B = 0) (x : Cell) : ε (owner (in x)) * ρ … + ε (owner (out x)) * ρ … = 0  -- uniqueness of partial fractions in K(α)
theorem Kc5.errors_zero_of_P5z (hP : P.P5z) (hB : B stmt g = 0) : ∀ t, ε t = 0          -- the induction along the peeling
theorem Kc5.card_round1_le (hP : P.P5z) (hsat : ¬ P.Sat stmt (P.cells g)) :
    (univ.filter fun α : E => ∃ R : P.Msg₂, P.Consistent5 stmt g R α).card ≤ 2 * n + d   -- d ≤ n suffices
theorem Kc5.consistent_sum5 : P.Consistent5 … → (D_u D_v)(0) ≠ 0 → ∑ y ∈ T', hPoly.eval (ofK y) = 0
theorem Kc5.card_round2_le : … ≤ 4 * n'                  -- I(s) = 0, deg I ≤ 4n'
theorem Kc5.card_round3_le : …                            -- witness claim: (1+c₂₃, c₂₃) ⊗ (1+c₀, c₀) spans E⁴ (2/|E|); wiring 1/|E|
theorem Kc5.roundError_deployed (hn : n' = 2^23) (hq : Fintype.card E = 2^192) : P.roundError ≤ 2^-16x
```

`Kc5/Pole.lean` is the Lean port of V5Z_POLES's theorem, in `Kc3/Pole.lean`'s style but with multiplicities: each
term is `ε_t / Π_{M_t}(α + ℓ)`, `ρ_{t,x} = g_{t,x}(ℓ x) ≠ 0` by injectivity of `ℓ`, and the principal part at a double
pole carries `ρ` at order 2. The cleanest route is to multiply `B` by `Π_ℓ (α + ℓ)^{k_ℓ}` and evaluate the cleared
numerator and its derivative at `α = ℓ(x)` (Mathlib's `Polynomial.eval`, `derivative`), avoiding a partial-fraction
API. The `K`-structure is used for the residues (`ε_r = c_R G(y_r)`, `π_k`, labels in `K`), so the extracted `W` must
be `K`-valued: it is (WHIR's tables are `K`-columns).

**`PcsBridge5`, `SoundPcs5`, `Soundness5`** (from today's):

```lean
theorem MaskHA.read_data (f : Column 26) (p : Vector E 24) : colEval f (embedPoint p) = colEval (dataOf f) p
theorem MaskKer.read_fixed (f : Column 28) (p) : colEval f (MaskKer.point p) = colEvalE (readFixed f) p
  -- readFixed: the a = 0 slots read with weights (1, Y², Y, Y³), limb (1,1) included; a = 1 never read
theorem Kc5Accepts.accepts_of_claims5 : claims hold of (dataOf W, σ̂, readFixed T) → P.Accepts5 stmt … α s vals nextU nextV
theorem V5z.knowledgeSoundness : PcsQuotient5.KnowledgeSoundness V5z.ksBound
  -- openings at 26, 24, 28 (pcs_sound_oracle), binding δc 26, δc 28, Chain2, the RPM transfer
```

### (c) PIOP-level zero knowledge: the revealed scalars

`next_u, next_v` are public; the commitments' answers belong to the openings' views (Theorems 1, 5). So only
`X, C, Y, V` at `s`. In two stages (V5Z.md §4): `(X, C) = (ũ(s), ũ(s+1))` is `K`-linear in the padding rows' `X, C`
words (Lagrange weights of `T'` at `s`, `s + 1`), onto `E²` by Lemma 4 (a); given them, `(Y, V)` is affine in the
padding rows' `Y` words (`V = Y + C + X C` is affine in `Y` for fixed `X, C`), onto `E²` likewise.

```lean
theorem Zk5.reveal_XC (hs : GoodXC s) : Function.Surjective (xcMap s : (Fin padRows → K × K) →ₗ[K] E × E)
theorem Zk5.reveal_YV (hs : GoodYV s) (xc) : Function.Surjective (yvMap s xc : (Fin padRows → K) →ₗ[K] E × E)
theorem Zk5.prEvent_notGood5 : Pr_{s, α}[¬ GoodXC s ∨ ¬ GoodYV s] ≤ εrev
theorem Zk5.revealedUniform5 : RevealedUniform5 εrev 0          -- card_fiber_affine, twice
```

The written argument (`V5Z_HIDING.md`) is not in the tree yet; WP-N transcribes it.

### (d) PCS-level zero knowledge over plain WHIR

**`PlainView`** (`ZK_PLAIN_WHIR.md` §1 in mumbai's conventions: lanes the first six coordinates after `rotIndex`, a
row `row.reverse.map ofK`, a round polynomial `[c₀, c₂]` with `c₁ = claim + c₂`):

```lean
structure OpenCoins (n m) where
  z : Fin m → Vector E n;  P : Vector E n;  λ : E;  α : Fin 6 → E;  Q : Finset (Fin (2 ^ (n - 5)))
structure View (n m) where
  answers : Fin m → E;  value : E                 -- (V1)
  rounds : Fin 6 → E × E                          -- (V2): P₀ … P₅, the lane rounds
  rows : c.Q → Fin 64 → K                         -- (V3)
  f₁ : Fin (2 ^ (n - 6)) → E                      -- (V4)'s input: P₆ and every later move are functions of it
def view (c : OpenCoins n m) : Column n →ₗ[K] View n m
theorem PlainView.vanish_of_lines (hP : ∀ j, φ_P (R^P_j) = 0) (hZ : ∀ k j, φ_{z_k} (R^{z_k}_j) = 0)
    (hline : ∀ i, c.α i ≠ c.lane i) (hf : (view c Δ).f₁ = 0) : (view c Δ).rounds = 0 ∧ (view c Δ).answers = 0
```

**`WhirView`** (against mumbai's prover, §4): the honest opening factors through the view and level 0's tree.

```lean
theorem WhirView.honestOpening_factor (hn : Whir.Admissible n logInvRate) :
    ∃ G, ∀ (q : Column n) claims, honestOpening n R q claims =
      G (stackWord q) (fun α ↦ (view (coins α) q).rounds) (fun α ↦ foldAll q α)   -- after level 0, f₁ only
theorem WhirView.proveClaimWith_factor : ∀ π table c claim,
    proveClaimWith π fuel (tree π table) table c claim = Gπ π (tree π table).root (paths π table) (view … table)
```

Proved on the spec-level `honestOpening` (`Complete/Opening.lean`: `hWhirRun`, `hLevels`, `hFoldRounds`, `hRound`),
carried to `openingFast`/`pcsOpeningScript` by `corr_openingFast` and `runFrom_of_follows`.

**`Coupling`** (Lemma 2, adaptive):

```lean
theorem Coupling.dist_eq {R V : Type} [Fintype R] [AddCommGroup R] (v v' : R → V) (ρ : V → R) (good : V → Prop)
    (h : ∀ r, good (v r) → v' (r + ρ (v r)) = v r) (h' : ∀ r, good (v' r) → v (r - ρ (v' r)) = v' r) :
    ∀ S, Pr_r[v r ∈ S ∧ good (v r)] = Pr_r[v' r ∈ S ∧ good (v' r)]
theorem Coupling.block_uniform (h : ∀ τ, ∃ ρ ∈ M, V ρ = 0 ∧ block ρ = τ) : (block | view) is uniform on K^17
```

`r ↦ r + ρ(v r)` is injective because `ρ` is read off the view, which the coupled run reproduces: this is what makes
the adaptive claim point (`P`, `z` from the transcript, `Q` from the root) harmless. `R` ranges over the mask
subspace (`W`'s random words; `T`'s `M`).

**`MaskHA`** (Lemma 3, `W`):

```lean
structure NConds (c : OpenCoins n m) : Prop          -- (N1)–(N5), as rank conditions
theorem MaskHA.construction (hN : NConds c) (δ : Column (n - 2)) (hδ : colEval δ p = 0) :
    ∃ ρ : MaskHA.Mask n, view c (embed δ ρ) = 0
theorem MaskHA.construction_block (hN : NConds c (c.Q ∪ {π})) (hπ : π ∉ c.Q) (τ : Fin 17 → K) :
    ∃ ρ, view c (embed 0 ρ) = 0 ∧ firstBlock π (embed 0 ρ) = τ                       -- for (V5)
```

**`MaskKer`** (Lemma 6, `T`): the same two statements with `ρ ∈ M` (§9.4: dense in groups 0–3, in-lane positions
`< 2^{r+3}` elsewhere), under `KConds` = (N1)–(N5) at `d − 2`, (K2'), `⟨e_z, κ⟩ ≠ 0`, and the constants' (C1), (C2)
= (K3a). (C1), (C2) at `partner_constants` are a finite check (eight value classes, `k3a_holds`):
`decide +kernel` if `BF64.Ext3` arithmetic reduces in the kernel at that size, else an evaluated `Prop`.

**`MaskBad`**:

```lean
theorem MaskBad.prEvent_notNConds (hn : n ≤ 30) (hm : m ≤ 2) (hP : N2 P) :
    Pr[¬ NConds c | α uniform, z uniform, Q fresh after z] ≤ εBadHA            -- ≈ 2^-122
theorem MaskBad.prEvent_notKConds … ≤ εBadKer
theorem MaskBad.n2_claimPoints : Pr_s[¬ N2 (W's point) ∨ ¬ N2 (T's point)] ≤ c · 2^64 / 2^192
```

**`MerkleHide`** ((V5) in the random-permutation model):

```lean
theorem MerkleHide.level0 (L : Layout) (A : the distinguisher after the proof, Q calls) :
    |Pr[A ↦ true | real] − Pr[A ↦ true | level 0's leaf digests fresh uniform]|
      ≤ Q · 2^(d+1) · 2^-1088 + Pr[two rows equal] + (collisions and capacity guesses)
```

Mumbai's leaves are unsalted `keccak256With F (row bytes)` (512 bytes, four absorptions at rate 136; the first
block is 17 words of the row). The prover's leaf queries are at fresh inputs when the rows are pairwise distinct
(from the masks), so `PcsFresh.close` / mumbai's `common/Common/Prob.prEvent_run_le_add_bad` make their answers
fresh; the distinguisher tells the hybrid only by querying an unopened row's first-block state (17 uniform words
given the view: `construction_block` and `block_uniform`) or by inverting to an unrevealed capacity.

**`PlainZkTable`** (Theorems 1 and 5):

```lean
theorem PlainZkTable.theorem1 (D D' : Column 24) (hp : colEval D p = colEval D' p) :
    CloseF (openExp MaskHA D) (openExp MaskHA D') (εBadHA + εMerkle 26 Q)
theorem PlainZkTable.theorem5 (D D' : TData) (hp : …) : CloseF (openExp MaskKer D) (openExp MaskKer D') (εBadKer + εMerkle 28 Q)
```

### (e) The end-to-end theorem with plain WHIR

**`ZK5End`**. The simulator samples `X, C, Y, V` uniform, runs the transcript (challenges off the permutation),
computes the three claims' points and values (the copy claim's from `rest(s)`, as the verifier does), and opens with
the real prover tables of zero data but for three words giving each value, in their layouts with fresh masks (the
index's opening is the real one).

```lean
def V5z.simulator : Statement → OracleComp RandomPermutationOracles (Option Proof5)
theorem V5z.zeroKnowledge_plain (fuel) :
    ZeroKnowledgeWith5 (realPcs fuel) V5z.simulator (fun Q ↦ εW Q + εT Q + εrev + εfs)
-- real → T's opening replaced (theorem5; its value a function of the revealed scalars and coins)
--      → W's (theorem1) → X, C, Y, V uniform (revealedUniform5) → challenges and openings' coins fresh (Zk5FS) → simulator
```

Statistical for uniform masks and padding words (`Coins5` uniform), as today's for uniform `Coins`; the deployed
randomness comes from a KDF or ChaCha8 (computational), to say in the README.

## 3. Work packages, dependencies, parallelism

Lines include proofs. Agent-hours assume builds on h3–h6 (never on the Mac) and today's pace (about 100–150 checked
lines an agent-hour on algebra, 50–80 on oracle and probability code). **WP0 first**: it fixes the shared definitions
and statements, so the rest proceeds in parallel against stated `def`s and theorem statements; merges are sorry-free.
**WP0 is done**: [`formal/V5zCore`](../formal/V5zCore/README.md).

| WP | What | Inputs | Lines | Agent-h | Risk | Uses mumbai's prover |
|---|---|---|---|---|---|---|
| **WP0** | Interfaces `V5zCore`: abstract `K ⊂ E`; `OpenCoins`, `View`, `view`; `Layout` (embed, mask subspace, point); Theorem 1/5 statement; `Kc5.Params`, `Term`, `owns`, `P5z`; `Coins5` | this plan | 600 | 8 | low | reads its types |
| **D0** | Docs, not Lean: `V5Z_HIDING.md` (the revealed values' maps and bad set) into the tree; the transcript order fixed with the Rust | V5Z.md | — | 6 | low | — |
| **WP-A** | `ZkAlg`: Frobenius, `Tr`, Lemma 4 (a) surjectivity by conjugates, (b) separation, (c) annihilators; eq/MLE lane–in-lane split; lane evaluation in the novel basis; `G_Q`, `U ⊗ V` | WP0 | 1,800–2,500 | 20–30 | medium (R6) | no |
| **WP-B** | `PlainView`: `view` linear, `vanish_of_lines`, (f₁) halves, rows as lane evaluations | WP0, WP-A | 800–1,200 | 10–15 | low | types |
| **WP-C** | `MaskHA`: Lemma 3's stages, `construction_block` | WP-A, B | 2,000–3,000 | 30–45 | medium | no |
| **WP-D** | `MaskKer`: Lemma 6 (`N_κ ⊕ N'`, partner lanes, `ρ ∈ M`), `construction_block`, (C1)/(C2) | WP-A, B, §9 | 2,500–3,500 | 40–60 | medium-high | no |
| **WP-E** | `MaskBad`: (N1)–(N5), (K2'), `⟨e_z, κ⟩`; (N2) at v5z's points | WP-C/D statements, `prEvent_hit*`, `card_rootSet` | 1,200–1,800 | 15–25 | medium ((N4): `z` before `Q`) | no |
| **WP-F** | `Coupling`: `dist_eq`, `block_uniform`, their `OracleComp`/`CloseF` forms | WP0 | 600–1,000 | 8–12 | low | no |
| **WP-G** | `WhirView`: `honestOpening_factor`, carried to `openingFast`, `pcsOpeningScript`, `proveClaimWith` | WP-B's `View`, mumbai | 2,000–3,500 | 30–50 | **high** (R3) | **yes** |
| **WP-H** | `MerkleHide`: level 0's tree in the RPM; rows distinct per layout; the hybrid; first-block and capacity guesses | WP-F, WP-G's tree, `PcsFresh`, mumbai's `Prob`, `Eager` | 2,500–4,000 | 40–70 | **high** (R5) | yes (`runFrom`'s trees) |
| **WP-I** | `PlainZkTable`: Theorems 1 and 5 | WP-C, D, E, F, G, H | 800–1,200 | 12–18 | medium | yes |
| **WP-J1** | `Kc5` algebra: `sum_eq_A_add_Y3B`, `merge_Y3`, `linearCopy_residues` | WP0 | 900–1,300 | 12–18 | low | no |
| **WP-J2** | `Kc5/Pole`: owned edges, `residue_eq` (cleared numerator and its derivative at a label), `errors_zero_of_P5z`, the `(2n + d)/|E|` count | WP0, WP-J1 | 1,000–1,600 | 15–25 | medium (R2) | no |
| **WP-J3** | `Kc5` protocol: identity, `consistent_sum5` (`ζ = Z' y`, `b`), rounds 1–3, `roundError_deployed`, `ofCantor` on `T'` | WP-J1, J2 | 1,500–2,500 | 25–40 | medium | no |
| **WP-K1** | `Kc5Circuit` rows and wiring: padding rows, `paddedSigma`, `halfLabel` bijective, `relation_of_sat` reuse, honest cells, dump test | `Kc3Circuit` | 1,200–2,000 | 20–30 | medium | no |
| **WP-K2** | `Kc5Circuit/Pole`: `p5z_deployed` by structure (V5Z_POLES §4), else the evaluated `membership-p5z-check` | WP-K1, WP-J2's `P5z`, `Kc3Circuit/Pole`, `Kc3Wiring` | 800–1,500 | 12–25 | medium | no |
| **WP-L** | `Statement5`: transcription of the Rust v5z; layouts; `peel`; differential runners | **Rust v5z**, WP0 | 2,500–3,500 | 30–45 | medium (R9) | runs it |
| **WP-M** | `PcsBridge5`, `SoundPcs5` (26, 24, 28), `Soundness5.knowledgeSoundness` | WP-J3, K, L, WhirBridge | 2,000–3,000 | 30–45 | medium | no (verifier) |
| **WP-N** | `Zk5Reveal`: the two stages' maps, onto off the bad set, `revealedUniform5` | WP-A (Lemma 4 a), D0, WP0/WP-L tables | 800–1,500 | 12–20 | medium | no |
| **WP-O** | `Zk5FS`: v5z's Fiat–Shamir phase (from `PcsPhaseF` … `PcsFSClosed`); the openings' coins fresh (for WP-E) | WP-L, `PcsFresh`, `PcsTrace` | 1,500–2,500 | 25–40 | medium | yes (the opening's sponge) |
| **WP-P** | `ZK5End`: simulator, hybrid chain, `zeroKnowledge_plain` | WP-I, N, O, L | 1,500–2,500 | 25–40 | medium-high | yes |
| **WP-Q** | `Completeness5`: honest tables = F1's messages, `WiringCheck5` (`b`'s denominator), masked openings accepted | WP-J3, K1, L, `E2ECompleteness` | 2,500–3,500 | 35–50 | medium | yes |
| **WP-R** | `Evm5`: contract = verifier | Rust contract, WP-L | 600–1,000 | 10–15 | low | no |

Totals: about 32,000–49,000 lines, 450–700 agent-hours; the zero-knowledge line (WP-A … I, N, O, P) is about 60%.

**Dependency graph** (`X ─> Y`: `Y` needs `X`):

```
WP0 ──┬─> WP-A ─> WP-B ─┬─> WP-C ─┬─> WP-E ─┐
      │                 └─> WP-D ─┘         │
      ├─> WP-F ─────────────┬─> WP-H ───────┼─> WP-I ─┐
      ├─> WP-G ─────────────┘               │         │
      ├─> WP-J1 ─> WP-J2 ─> WP-J3 ─┐        │         ├─> WP-P  (zero knowledge)
      ├─> WP-K1 ─> WP-K2 (with J2) ┼─> WP-M (soundness)
      └─> WP-N (with WP-A, D0)     │                  │
Rust v5z ─> WP-L ──────────────────┴─> WP-M, WP-O, WP-Q, WP-R ─> WP-P
```

**Waves.**

1. *Now* (nothing waits on the Rust or on a write-up): WP0 (one agent, first day); then in parallel WP-A, WP-F,
   **WP-G**, **WP-H** (against `block_uniform` and the factorization as stated), WP-J1, WP-K1, D0. Seven agents.
2. *After WP-A, WP-B, WP-J1*: WP-B, WP-C, WP-D, WP-E, WP-J2, WP-J3, WP-K2, WP-N. Seven or eight agents.
3. *After the Rust v5z*: WP-L, then WP-M, WP-O, WP-Q, WP-R; then WP-I and WP-P.

**Critical path.** Zero knowledge: WP0 → WP-G (the prover's factorization) → WP-H (Merkle hiding) → WP-I → WP-P,
about 110–180 agent-hours in sequence; the second chain WP0 → WP-A → WP-B → WP-D → WP-E → WP-I is about 95–145.
Soundness: WP0 → WP-J1 → WP-J2 → WP-J3 → WP-M (about 80–130), joined by the Rust v5z → WP-L → WP-M; WP-K2 ((P5z)
deployed) in parallel. Start WP-G and WP-H at once: they are the longest and the riskiest, and neither waits.

**The WHIR view model from leanerVM does not exist** (no view, hiding or simulation lemma in mumbai or here); WP-G
builds it from mumbai's honest prover, which exists in full (§4). WP-H needs WP-G's level-0 tree; WP-I, WP-O (the
opening's coins), WP-P and WP-Q run the prover. WP-A … F, J, K, M, N do not need it.

## 4. leanerVM's WHIR: what exists and what WP-G, WP-H build on

From a read-only survey of `h3:/root/pcs-quotient-fv/leanervm` (`LVM = lean_vm/LeanVM`).

- **Verifier** (`Statement/LeanVmVerifier.lean`, 2,068 lines): `Prog` (`ret | fail | read | sample | grind |
  commit | query`); `verifyStackedOpening` → `verifyWhir` → `whirLevels` (`foldRounds`, `tailRounds`,
  `sampleQueries`, `enforcedSum`, `inducedWeight`, `glue`). A proof is `{stream : List E, openings : List Opening}`,
  `Opening = {leaf : List K, path : List Digest}`: a flat scalar stream, no named fields. Level 0 takes no
  out-of-domain sample; `initialFold = 6`.
- **The lane rounds are not a separate protocol**: `verifyWhir` reads `P₀`, then `foldRounds 6` alternates sample
  and read, so `P₀ … P₅` fold the six lane variables ((V2)); **`P₆`**, on `f_1`'s first variable, is sent before
  level 1's commitment and is a function of `f_1` and the weights. A round polynomial is `[c₀, c₂]`,
  `c₁ = claim + c₂`. Lanes are the first six coordinates after `rotIndex`; a level-0 row is 64 `K` words, read
  `row.reverse.map ofK` (lane `u` at word `63 − u`, as `mask.rs` finds).
- **The honest prover is complete**: spec level `honestOpening` (`LVM/Protocol/Whir/Complete/Opening.lean`, 942
  lines: `hWhirRun`, `hLevels`, `hFoldRounds`, `hTailRounds`, `hRound` sending `roundC0`, `roundC2`, `glueTables`,
  `queryTable`); the `Script` language (`Statement/Prover/Script.lean`; `Complete/Script.lean`: `Follows`,
  `runFrom_of_follows`); the executable twin `openingFast` (`Statement/Prover/Whir.lean`) with `corr_openingFast`;
  `runFrom`/`runScript` (`Statement/Prover/Run.lean`: `buildTreeM`, `Tree.opening`, `findNonceM`); the compiled
  `prove`, `proveM : OracleComp KeccakCalls`. The last level sends its table in full. The Statement's `realPcs` runs
  exactly this (`pcsOpeningScript` is `openingFast` with the PCS weight table); `UniKeccakComplete/K/PcsProver`
  proves `pcsProveH_eq_prove`.
- **Encoding**: `Statement/Prover/Code.lean` (`normVanishingAt` = `Ŵ_i`, `novelAt`, `encAt`, `y_p = K.ofBits p`),
  `Complete/Encoding.lean` (`stackWord`, `readRow_stackWord`, `stackWord_agrees`), `Whir/NovelBasis.lean` (`enc`
  `E`-linear, `enc_eq_evalOnPoints`, `range_enc`, `enc_injective`), `Whir/ColumnWeight.lean`
  (`enc_eq_sum_colWeight`, `eval₂Mle_colWeightTable`), `Whir/Subspace.lean`, the NTT (`ntt_getD`,
  `stackWordFast_eq`).
- **Merkle**: unsalted leaves `keccak256With F (leaf.flatMap kBytes)` (512 bytes at level 0), parents the Keccak-256
  of two digests; `climb`, `openOne`, `openAll`; binding and extraction in the ROM (`Compile/Rom/Extract.lean`,
  `Rom/Sound.lean`). No hiding lemma.
- **Models**: ROM `KeccakCalls` (`romExperiment`, `IsTotalQueryBound`); RPM `Statement/RandomPermutation.lean`
  (`lazyRandomPermutation`, `RandomPermutationOracles`, `runWithRandomPermutation`, `QueryCostAtMost`); the transfer
  (`common/Common/Transfer.lean`); identical until bad `common/Common/Prob.prEvent_run_le_add_bad`, lazy versus eager
  `common/Common/Eager.lean`, commuting queries `RomComm.lean`; a duplex-programming simulator
  `common/Common/Duplex/*` (not needed: this simulator programs nothing). No `tvDist`: closeness is `evalDistEq` or
  event bounds, as `CloseF` here.
- **Fields**: concrete `K = BF64`, `E = BF64.Ext3` (CompPoly), `card_E`; no Frobenius, no trace.

**For WP-G.** State `View` in mumbai's terms (rounds `P₀ … P₅`, rows as `queryTable` reads them, `f_1 = foldAll` of
the stack at the six lane challenges) and prove the factorization on `honestOpening` by unfolding `hWhirRun` once:
level 0's moves are `commit (stackWord …)`, six `hRound`s and the `queryTable` answers at the sampled positions;
everything after is `hLevels` on the folded table and the glued weights. The commit move is where `runFrom` builds the
level-0 tree, which WP-H takes over. Then transfer to `openingFast` by `corr_openingFast`.

## 5. Risks and early decisions

- **R1 (settled): `T`'s claim.** A fixed digit weight with a revealed `q_1(s)` is unsound (V5Z.md, "Why `T` is
  `2^28`"); v5z keeps `s`-dependent kind and digit coordinates and fixes only the limb bits and `a`.
- **R2 (soundness): porting (P5z).** On paper and evaluated, but its Lean form needs partial fractions with
  multiplicities in `K(α)` (double poles at `d = 639,867` labels: the padding rows' fixed points and `σX_r = Y_r`-type
  cells). Prefer cleared numerators and derivatives at a label to a partial-fraction API. The deployed (P5z): by
  structure (like `Kc3Circuit/Pole.lean`, which already walks `Kc3Wiring`'s slot cycles), with an evaluated `peel` as
  the fallback. The bound needs only `d ≤ n`, so `d` need not be evaluated.
- **R3 (ZK): model what the opening shows by proof, not by assumption.** Prove the factorization of mumbai's own
  prover (WP-G); an abstract "plain opening view" left as a hypothesis would be the kind of assumption the plain-WHIR
  theorem is meant to remove. Keep levels `≥ 1` abstract (a function of `f_1`, the weights and the sponge).
- **R4 (ZK): the revealed scalars.** Simpler than today's Group 1 (no answers, four values, padding rows of a clean
  shape), but `V5Z_HIDING.md` must be in the tree before WP-N.
- **R5 (ZK): Merkle hiding.** `ZK_PLAIN_WHIR.md`'s hybrid programs the permutation; the Lean model need not: keep
  `RandomPermutationOracles` and the distinguisher after the proof (today's model), argue fresh leaf queries
  (`PcsFresh.close`) and the first-block guess. Rows must be pairwise distinct: bound it per layout from the masks
  (`W`'s rows have 48 uniform lanes; `T`'s sparse `M` still has dense groups 0–3 in every row). Inverse queries guess
  a 512-bit capacity. The largest single risk in size.
- **R6 (algebra): Frobenius and trace.** Mumbai has neither. Avoid Mathlib's Galois API: `φ x = x ^ Fintype.card K`
  (a ring hom fixing `K`), `Tr = id + φ + φ²` (`K`-valued as `φ³ = id`), nondegenerate as a nonzero polynomial map of
  degree `|K|² < |E|`; every `K`-linear form on `E` is then `x ↦ Tr(θ x)` by dimension, and Lemma 4 (a) follows.
  Check on h3 first that `BF64.Ext3` carries `Algebra BF64 _` with `finrank 3` (`PcsGroup1Alg.finrank_KE` suggests so).
- **R7: `M` and the constants.** Lemma 6's masks must lie in §9.4's sparse `M` for every coin; state the
  construction so (`ρ ∈ M`), or the prover's sparse masks are not covered. (C2) = (K3a) at `partner_constants`:
  decide early whether the kernel evaluates it.
- **R8: one opening per masked commitment.** Theorems 1 and 5 cover one opening per commitment; the Rust, the
  contract and the frame must never batch two claims on `W` or `T`.
- **R9: the Rust first.** `Statement5` transcribes v5z's Rust, so WP-L, M, O, P, Q, R wait for it; the abstract
  packages (WP-A … K, N: most of the work) do not. Fix the transcript order (`W`, `α`, `T`, `s`, values, `c₀, c₂₃,
  r`) in WP0 so that its stubs match.
- **R10: out-of-domain points.** `pcs_claim` has `m = 1`, the EIP draft `2`: prove WP-C/D/E for `m ≤ 2`.
- **R11: sizes.** `W` at `2^26`, the index at `2^24`, `T` at `2^28`: inside WhirBridge's `15 ≤ n ≤ 28`;
  `Whir.Admissible 26` and `δc 26` by `decide +kernel` (24 and 28 are used today).
- **R12: statistical versus computational.** The theorem is for uniform masks; the deployed ones come from a KDF.
