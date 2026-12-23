<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `ZK5End`: v5z is zero knowledge over plain WHIR

The deployed membership prover (v5z, [`docs/membership/V5Z.md`](../../docs/membership/V5Z.md) §4) is statistically
zero knowledge over leanerVM `mumbai`'s plain WHIR openings, with no zero-knowledge PCS: the hiding comes from the
masked layouts of `W` and `T` (Theorems 1 and 5 of [`docs/ZK_PLAIN_WHIR.md`](../../docs/ZK_PLAIN_WHIR.md)) and the
random padding rows. The end theorems are restated in `formal/V5z/V5z/End.lean` (`V5z.End.*`, with their axiom
checks); build them with `sh formal/v5z-build.sh` on a build host.

mumbai's WHIR is leanVM `c445e3d5`'s, the PCS v5z opened with before 2026-12-18 (128 bits, Keccak-256 trees). The
deployed v5z now opens with leanPCS (160 bits, SHAKE256-320 trees, fold grinds, `T`'s masks at `r = 9`), which this
library does not model yet ([`docs/membership/V5Z160.md`](../../docs/membership/V5Z160.md) §9).

## The theorem

```lean
theorem V5z.End.zeroKnowledge_plainWhir (hW : C5.WiringCheck5) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ ζWT εOneW Q + (εOneT (4 * Q + QrTWT) + δT) + εReveal)
theorem V5z.End.zkBound_le' (Q : ℕ) (hQ : Q ≤ 2 ^ 64) :
    … ≤ (Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123
```

- **The experiments** (`Defs.lean`): `realExperiment5` runs the deployed prover (`realPcs`: mumbai's plain WHIR
  prover on the masked layouts; the masks and padding words uniform) over one lazily sampled permutation of
  Keccak-f[1600], then the distinguisher's `Q` calls of `π`, `π⁻¹`. The ideal world runs `simulator5` (a function of
  the statement only, `Explicit.lean`: `simulator5_eq_with`) with its oracle `progOracle` (the lazy permutation with
  programmed edges behind its own). The simulator's PCS: `simCommit` (fresh level-0 chain answers, the tree over their
  digests, the out-of-domain point from the root) and `simOpen` (a table of the layout with the claim's value and the
  committed answer, its mask uniform on the answer's fibre, mumbai's honest prover on it, then only the opened leaves'
  chains programmed: `RevOpen.lean`).
- **The hypothesis** is the evaluated `WiringCheck5` (`lake exe membership-v5z-wiring-check`), completeness's too.
- **The bound** is about `2^-89 + Q · 2^-119` (119 bits as `Q/ε`). The floor is the grinding of `λ` (`PreLam`'s
  `(Q + 1)` factor, `2^-124` a call) charged on every call of the reductions between the tested table's commitment and
  its claim, four times in each step's chain; the reductions' own calls are counted tight (`TightCost.lean`: each WHIR
  operation at its own blocks, `QrTWT = 1,066,763,062`, `QrWTT = 1,361,150,826`, `V5z.End.tightCalls`).
  `V5z.End.zeroKnowledge_unconditional`, `zkBound_le` keep the earlier count (each operation a full tree:
  `2^46` in place of `2^30`, floor `2^-73`).
- **Scope**: one proof made from an empty permutation, the distinguisher's queries after it, the statement and
  witness fixed before `π`. The prover's coins are uniform here; the Rust's come from ChaCha12 under a Keccak-256 KDF
  (`formal/V5z/V5z/Stream.lean`: the deployed prover with an ideal stream meets the same bound).

## The hybrid chain

`End.lean`: `realExperiment5 ≈[StepT] hyb5 false true ≈[StepW] hyb5 true true ≈[StepReveal] simulator5`
(`zeroKnowledge_plain_of_steps`).

1. **`StepReveal`** (`V5z.End.stepReveal`, `εReveal ≤ 2^-124`): with both tables simulated, the hybrid and the
   simulator are one program with six reveal queries (`StepRevealProg`); the prover's answers are within `εReveal` of
   uniform: `X, C, Y, V` by the padding rows (`ValuesClose`, `RowCount`: `|K|^11/|K|^315,689`, the row count proved
   in the kernel), each table's out-of-domain answer uniform over its masks at the good points (`MaskUniformAlg`,
   `MaskUniform`: the masks' answer maps are onto `E`), and the simulator's Fiat–Shamir phase good but with
   probability `εfsSim ≤ 2^-160` (`PhaseGood*`: each simulated tree's right spine tracked).
2. **`StepT`**, **`StepW`**: each table's opening simulated, reduced to the single-table statement **`AdaptOne`**
   (`AdaptOne.lean`: one table committed, a claim chosen after the commitment by an environment, opened; real against
   simulated). `StepWT*`, `AdaptGlueT`, `AdaptGlueW` reduce the steps to it (the reduction runs the rest of the proof
   with the witness; its own calls `StepWTCost`, `TightCost`); the bad openings (the degenerate `α`, `s`, `s ∈ K`, a
   repeated chain state) cost `δT ≤ 2^-127` (`StepWTFlag*`). In `W`'s step `T`'s prover runs on the fake table
   before `T`'s opened leaves are programmed, so its calls are logged and kept in front of the leaves
   (`EmulateShadow`, `WFilterLog`, `WFilterGlue`, `WFilterConf`, `NoConfW`, `NoConfStart`: `stepW_final`).
3. **`AdaptOne`, proved** (`Assemble.lean`: `adaptOne_W`, `adaptOne_T`) from `CutCore` and `FlagStep`
   (`AdaptOneCut`): `FlagStep` bounds a bad claim in the simulated world by the real world's (`MerkleTagged`,
   `FlagGame`, `FlagRun`, `FlagStep`); `CutCore` is the chain of cut games, for good claims:
   - C0 ≈ C1, the edge order (`CutGame`, `CutChain*`, `CutC0C1*`, `HybOpen`, `EdgeOrder*`, `FlagLeCut*`, `CutBadV`,
     `CutGoodV`, `RevOpenBirthday`);
   - C1 ≈ C2, Lemma 2 along the opening frozen at the bad histories (`AdaptCutMid`, `AdaptCutRel`, `AdaptCutRevOpen`,
     `AdaptCutShift`, `AdaptCutOod*`, `AdaptCutBad*`, `AdaptCutStatic`, `AdaptCutDrive`, `AdaptCutFrozen`, `CutHist`,
     `CutView`, `CutCouple`), the coins after the opening (`SimBridge`, `SimCoins*`, `PostLam*`, `RankFirstMsg`,
     `RankGood`);
   - C2 ≈ C3, the commitment's mask against a fresh one (`AdaptCutAll`, `AdaptCutYs`, `AdaptCutFib*`, `LeafProgOpen`);
   - the good points and the out-of-domain point (`GoodPoints`, `SurjZ`, `IdealPre`).
4. **The bound** (`AssembleBound`, `AssembleTotal`, `TightSteps`, `TightTotal`): `εOne N ≤ (N + 2) 2^-122 +
   (N + 2^30)² 2^-200` at `N = Q + Qpre`, then `zkBound_le'`.

## Pre-proof phase, several proofs

- **`Pre*`** (`V5z.End.zeroKnowledge_plainWhir_pre`, `ZeroKnowledgeWith5Pre`): the distinguisher first makes `Qpre`
  calls, then chooses the statement and witness, receives the proof and makes `Q` more calls; within
  `(N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-109`, `N = Q + Qpre ≤ 2^64` (`PreBound`). The chain is the same,
  from the edges of the pre-proof phase (`PreEnv`, `PreStepT`, `PreStepW`, `PrePhase`, `PreReveal`, `PreFlag*`).
- **`Multi*`** (`V5z.End.zeroKnowledge_plainWhir_multi`, `ZeroKnowledgeMulti5`): up to `k` proof requests
  interleaved with `Q` calls of `π`, `π⁻¹`, all simulations sharing one `progOracle` state; a hybrid over the proofs
  (the earlier ones real), each step the pre-proof theorem, the later simulated proofs' programming kept privately
  (`MultiFree`: the private emulation `layerF`, `emulRun`; `MultiCouple`: `close_core`; `MultiFlag*`: a simulated
  proof rarely programs a bad edge). Within `ζMulti k Q = k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)`,
  `N = 2 Q + k · 2^32 ≤ 2^64`: about `k² · 2^-87 + k · Q · 2^-118`, meaningful for moderate `k` only (about `2^-38` at
  `k = 2^20`, `Q = 2^60`), vacuous past `k = 2^32`. The 119 bits as `Q/ε` are for one proof.
- **Simulation-extractability** (`formal/SE5`, `V5z.End.simulationExtractable`, no hypothesis, **the challenge
  proof verified without the simulator's programmed edges**) reuses `layerF`, `close_core` and the flag's bound.

## Files

| Files | What |
|---|---|
| `Defs`, `Solve`, `Explicit`, `RevOpen` | the experiments, `simulator5`, `progOracle`, the simulator's PCS; the linear solves; the opened leaves |
| `End` | the chain (`zeroKnowledge_plain_of_steps`), `StepT`, `StepW`, `StepReveal` |
| `StepRevealProg`, `StepReveal`, `StepRevealMass`, `ValuesClose`, `RowCount`, `MaskUniform*`, `PhaseGood*` | `StepReveal` |
| `StepWT`, `StepWTHom`, `StepWTSplit`, `StepWTT`, `StepWTW`, `StepWTW2`, `StepWTCost`, `StepWTFlag*`, `StepWTEnd`, `AdaptGlueT`, `AdaptGlueW` | `StepT`, `StepW` from `AdaptOne` |
| `EmulateShadow`, `WFilter*`, `NoConfW`, `NoConfStart` | `W`'s step: `T`'s prover's calls in front of `T`'s leaves |
| `AdaptOne`, `AdaptOneCut`, `Assemble`, `FlagGame`, `FlagRun`, `FlagStep`, `MerkleTagged` | `AdaptOne` from `CutCore` and `FlagStep` |
| `CutGame`, `CutChain*`, `CutC0C1*`, `HybOpen`, `EdgeOrder*`, `FlagLeCut*`, `CutBadV`, `CutGoodV`, `RevOpenBirthday`, `ProverSwap` (the chain answers' law) | C0 ≈ C1 |
| `AdaptCut*` (but `AdaptCutAll`, `AdaptCutYs`, `AdaptCutFib*`), `CutHist`, `CutView`, `CutCouple`, `SimBridge`, `SimCoins*`, `PostLam*`, `RankFirstMsg`, `RankGood` | C1 ≈ C2 |
| `AdaptCutAll`, `AdaptCutYs`, `AdaptCutFib`, `AdaptCutFibExp`, `LeafProgOpen` | C2 ≈ C3 |
| `GoodPoints`, `SurjZ`, `IdealPre` | the good claim points, the simulated out-of-domain point |
| `AssembleBound`, `AssembleTotal`, `TightCost`, `TightSteps`, `TightTotal` | the bound |
| `Pre*` | the pre-proof phase |
| `Multi*` | several proofs |
| `StepWTAxioms` | `Emulate`'s oracle is the simulator's (`progImpl_eq`); axiom checks of the steps' reductions |
