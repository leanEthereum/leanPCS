-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: v5z's end theorems restated under stable names, with their axiom checks.
import Soundness5
import ZK5End
import Evm5
import Kc5Circuit
import Completeness5
import V5z.Stream
import SE5

/-!
# v5z's end theorems

Each theorem below is a restatement, under a stable name, of the end theorem a v5z library proves; its docstring says
exactly what it assumes. Every one depends on `propext`, `Classical.choice` and `Quot.sound` only (checked below).

* `knowledgeSoundness`, `index_eq`, `ksBound_le` (`Soundness5`): knowledge soundness of the deployed membership
  proof, **no hypothesis**, at the Statement's index, and its error in numbers.
* `zeroKnowledge_plainWhir`, `zeroKnowledge_plainWhir_exists`, `zkBound_le'` (`ZK5End`): zero knowledge of the
  deployed prover over **plain WHIR** (no `PcsZeroKnowledge` hypothesis), given only the evaluated `WiringCheck5`, and
  its error in numbers (`(Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123` for `Q ≤ 2^64`, about
  `2^-89 + Q · 2^-119`); with no instance argument. `zeroKnowledge_unconditional'` is the same theorem with the
  masks' samplers and `Fintype Digest` as instance arguments; `zeroKnowledge_unconditional`, `zkBound_le` the earlier,
  looser count (`2^46` in place of `2^30`); `zeroKnowledge` (from the two steps), `zeroKnowledge_final` (from `W`'s
  step), `stepReveal`, `εReveal_le`. Scope: one proof, the distinguisher's queries after it (see
  `zeroKnowledge_plainWhir`). `zeroKnowledge_plainWhir_pre`, `zeroKnowledge_plainWhir_pre_exists` (`ZK5End.PreEnd`):
  the same with a pre-proof phase (the distinguisher's queries before the proof, its statement and witness chosen
  after them), within `(N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-109`, `N = Q + Qpre`; `zeroKnowledge_of_pre`: it
  contains the one-proof statement. `zeroKnowledge_plainWhir_multi`, `zeroKnowledge_plainWhir_multi_exists`
  (`ZK5End.MultiEnd`): several proofs under one permutation, up to `k` proof requests interleaved with `Q` calls,
  within `ζMulti k Q = k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)`, `N = 2 Q + k · 2^32 ≤ 2^64`: about
  `k² · 2^-87 + k · Q · 2^-118`, meaningful for moderate `k` only (about `2^-38` at `k = 2^20`, `Q = 2^60`; vacuous
  past `k = 2^32`). The 119 bits as `Q/ε` are for one proof.
* `simulationExtractable`, `simulationExtractable_exists`, `seExperiment5_view` (`SE5`): simulation-extractability
  with **no hypothesis**, the challenge proof verified without the simulator's programmed edges; error
  `(Q + k · 2^31 + 2^23) · 2^-126 + 2^-234` for `Q + k · 2^32 ≤ 2^63` (`k` simulated proofs, `Q` calls). Not
  covered: a challenge proof whose verification passes through a programmed edge (`docs/membership/V5Z.md` §4.1).
* `contract_iff_verifier` (`Evm5`): the deployed contract accepts exactly what the verifier accepts.
* `completeness`, `completenessBound` (`Completeness5`): the honest prover is rejected with probability at most
  `2^-166`, given only the evaluated check `WiringCheck5` (the `b` correction's denominator is a nonzero quadratic in
  `α`; `lake exe membership-v5z-wiring-check`).
* `poleCondition`, `rowCount` (`Kc5Circuit`): (P5z) of the deployed circuit, proved from its structure; its
  used rows counted in the kernel.
* `samplers_eqd`, `completeness_shared` (`V5z/Coins.lean`): completeness's and zero knowledge's samplers of the coins
  are equal in law, and completeness holds for the experiment built on zero knowledge's real run
  (`V5z.Coins.realProof5`: zero knowledge's sampler, the deployed prover over plain WHIR), so both theorems are about
  one prover run (`realExperiment5_eq`).
* `deployed_coins`, `deployed_prove`, `enc_injective`, `zeroKnowledge_plainWhir_stream`, `zeroKnowledge_idealStream`
  (`V5z/Stream.lean`): the deployed coins (`RunCoins.ofKey`, ChaCha12 keyed by the KDF) are the coins read from the
  keystream function `chachaStream key` at distinct positions, the deployed proof is the theorems' proof of the words
  read there, and the deployed prover with an ideal stream (uniform words at the positions read) is zero knowledge
  with `zeroKnowledge_plainWhir`'s bound. What is left is computational: ChaCha12's pseudorandomness with the KDF's
  key.
-/

namespace V5z.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (iidE)
open scoped ENNReal

/-- **v5z's knowledge soundness** (`V5z.knowledgeSoundness`, `formal/Soundness5`), with **no hypothesis**: in the
random-permutation model, for every adversary of at most `Q` calls of `π`, `π⁻¹` (after the setup commits the
deployed index `halfCircuit22.wiringTable5`), the verifier `verifyWith5 … 22` accepts while the computable extractor
`extractor5` finds no witness of the relation with probability at most `Soundness5.ksBound5 Q`. The pole condition
(P5z), `Y³ ∉ K`, the rounds' error and the three WHIR openings' soundness (under leanerVM `mumbai`'s) are proved
inside. -/
theorem knowledgeSoundness : KnowledgeSoundness5 Soundness5.ksBound5 :=
  V5z.knowledgeSoundness

/-- **The soundness theorem's index is the Statement's** (`V5z.halfCircuit22_eq`, `formal/Soundness5/SigmaEqEnd.lean`):
the circuit `knowledgeSoundness` commits (`PcsBridge5.halfCircuit22`, the padded wiring of `Kc5Circuit`, on which
(P5z) is proved) is `HalfCircuit.of (membership 22)`, the one the Statement's prover, completeness and zero knowledge
use; the two transcriptions of the padded wiring are proved equal in the kernel (`PcsQuotient5.paddedSigma_agree`).
`V5z.knowledgeSoundness_statementIndex` states the experiment's setup and extractor at it. No hypothesis. -/
theorem index_eq : PcsBridge5.halfCircuit22 = HalfCircuit.of (membership 22) :=
  V5z.halfCircuit22_eq

/-- **The knowledge-soundness error in numbers** (`Soundness5.ksBound5_le`): for `Q ≤ 2^64`,
`ksBound5 Q ≤ (Q + 2^22) · 2^-126 + 2^-378` (about 126 bits as `Q/ε`). No hypothesis. -/
theorem ksBound_le (Q : ℕ) (hQ : Q ≤ 2 ^ 64) :
    Soundness5.ksBound5 Q ≤ ((Q + 2 ^ 22 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 126 + (2 : ℝ≥0∞)⁻¹ ^ 378 :=
  Soundness5.ksBound5_le Q hQ

/-- The revealed scalars' step's bound: `εRevealBad + (3 · 2^-128 + 3 · 2^-128 + 2^-128 + εfsSim)`, about `2^-125.2`
(`εRevealBad = |K|^11/|K|^315,689`, `εfsSim ≤ 2^-160`). -/
noncomputable def εReveal : ℝ≥0∞ :=
  εRevealBad + (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹ + εfsSim)

/-- **The revealed scalars' step, proved with no hypothesis** (`V5z.stepReveal_parts` with
`V5z.MaskUniform.maskWUniform`, `maskTUniform`, `V5z.Values.valuesClose_closed` and
`V5z.MaskUniform.phaseGood5_masks`): with both tables simulated, the hybrid is within `εReveal` of the simulator:
`X, C, Y, V` within `εRevealBad` of uniform by the padding rows (the row count proved in the kernel), each table's
out-of-domain answer uniform over its masks at the good points `GW`, `GT` (missed with probability `3 · 2^-128`
each), `s ∉ K` but with probability `2^-128`, and the simulator's Fiat–Shamir phase `εfsSim`. -/
theorem stepReveal : StepReveal fun _ ↦ εReveal :=
  stepReveal_parts V5z.MaskUniform.maskWUniform V5z.MaskUniform.maskTUniform V5z.Values.valuesClose_closed
    V5z.MaskUniform.phaseGood5_masks

/-- **v5z is statistically zero knowledge over plain WHIR** (`V5z.zeroKnowledge_plain_of_steps` with
`stepReveal`): the deployed prover (`realPcs`, leanerVM `mumbai`'s plain WHIR prover on the masked layouts, the masks
and padding words uniform) against the explicit simulator `simulator5` with its programmed oracle `progOracle`,
within `ζW Q + ζT Q + εReveal`. **No `PcsZeroKnowledge` hypothesis**; the revealed scalars' step is proved
(`stepReveal`). It assumes, until they are discharged, only

* `hWs : StepW ζW`, `hTs : StepT ζT`: `W`'s, then `T`'s, opening simulated (Theorems 1 and 5 with the claim point
  chosen after the commitment, lifted to v5z), at the bounds their proofs give (left free here).

Deployed masks come from ChaCha12 keyed by a Keccak-256 KDF: in deployment the property is computational. -/
theorem zeroKnowledge {ζW ζT : ℕ → ℝ≥0∞} (hWs : StepW ζW) (hTs : StepT ζT) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ ζW Q + ζT Q + εReveal) :=
  zeroKnowledge_plain_of_steps hWs hTs stepReveal

/-- **v5z is statistically zero knowledge over plain WHIR, assembled** (`zeroKnowledge` with `StepT` and `W`'s
`AdaptOne` proved by `ZK5End.Assemble`): `T`'s step is `V5z.Assemble.stepT_final`, `W`'s single-table statement
`V5z.Assemble.adaptOne_W`, each from the hybrids C0 ≈ C1 ≈ C2 ≈ C3 of `CutCore` (the cut game's output, the coins'
bridge, the grinding of `λ`, the coins after `λ`, the edge order, the Merkle hybrid, the out-of-domain point and the
mask swap all proved) and `FlagStep`. Within

  `ζW εOneW Q + (εOneT (4 Q + QrTW) + δT) + εReveal`

(`εOneW`, `εOneT`: the cut chain's error at the worst split of `Q + Qpre` plus `εFlag`; `δT ≤ 2^-127`). It assumes:

* `hW : WiringCheck5` (evaluated: `lake exe membership-v5z-wiring-check`);
* `hSW`: `W`'s step from `W`'s single-table statement, at the bound `ζW ε`.

The instances (the masks' samplers in the cut game's statement, a `Fintype Digest`) are any. -/
theorem zeroKnowledge_final [SampleableType (Fin wLayout.maskDim → K)]
    [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] (hW : C5.WiringCheck5)
    {ζW : (ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞}
    (hSW : ∀ ε : ℕ → ℝ≥0∞, (∀ Qpre, V5z.StepWT.AdaptOne wLayout V5z.StepWT.goodW ε Qpre) → StepW (ζW ε)) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ ζW V5z.Assemble.εOneW Q + (V5z.Assemble.εOneT (4 * Q + V5z.StepWT.QrTW) + V5z.StepWT.δT) +
        εReveal) :=
  zeroKnowledge (hSW _ (V5z.Assemble.adaptOne_W)) (V5z.Assemble.stepT_final hW)

/-- **v5z is zero knowledge over plain WHIR, given only `WiringCheck5`** (`zeroKnowledge_final` with `W`'s step
`V5z.StepWT.GlueW.stepW_final`, `formal/ZK5End/ZK5End/WFilterConf.lean`): for every statement and witness of the
relation and every distinguisher of at most `Q` calls of `π`, `π⁻¹`, the real experiment (the deployed prover over
plain WHIR) and the ideal one (`simulator5` with `progOracle`) output `true` with probabilities within

`ζW εOneW Q + (εOneT (4 Q + QrTW) + δT) + εReveal`,

`ζW ε Q = epsW ε (κW (ρW 0)) (4 Q + QrWT) + δT` (`W`'s step: `AdaptOne`'s error, the two private lookups of `T`'s
leaves behind `T`'s prover's log, `κW (ρW 0) Q ≤ (Q + 2^48) (2^-873 + 2^-486)`); in closed form `zkBound_le`, about
`2^-73 + Q · 2^-119`. It assumes only `hW : WiringCheck5` (evaluated: `lake exe membership-v5z-wiring-check`). The
tighter count is `zeroKnowledge_unconditional'` (`zeroKnowledge_plainWhir` without instance arguments).

**Scope.** `ZeroKnowledgeWith5` is about one proof, made from an empty permutation, the distinguisher's queries all
after it: the statement and witness are quantified over all, but fixed before `π` is sampled (independent of it);
there are no queries before the proof and no second proof under the same `π` (those are `zeroKnowledge_plainWhir_pre`
and `zeroKnowledge_plainWhir_multi`; simulation-extractability is `simulationExtractable`). The model is one lazily sampled uniform permutation of Keccak-f[1600] (`π` and `π⁻¹`), which the simulator programs
(`progOracle`); the relation uses the real Keccak-256. The prover's coins (the masks and the padding rows' words) are
uniform here; the Rust derives them with ChaCha12 keyed by a Keccak-256 KDF (`Randomness::derive`), so deployed zero
knowledge is computational (ChaCha12 as a PRF, and the KDF uses the Keccak-f the model idealises). -/
theorem zeroKnowledge_unconditional [SampleableType (Fin wLayout.maskDim → K)]
    [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] (hW : C5.WiringCheck5) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ V5z.StepWT.GlueW.ζW V5z.Assemble.εOneW Q +
        (V5z.Assemble.εOneT (4 * Q + V5z.StepWT.QrTW) + V5z.StepWT.δT) + εReveal) :=
  zeroKnowledge_final hW fun _ hA ↦ V5z.StepWT.GlueW.stepW_final hW hA

/-- The padding rows' bad set is below `2^-128`: `|K|^11 / |K|^315,689`. -/
theorem εRevealBad_le : V5z.εRevealBad ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  rw [V5z.εRevealBad, padRows_eq, ← pow_mul, ← pow_mul, div_eq_mul_inv, V5z.Assemble.inv_two_pow,
    V5z.Assemble.inv_two_pow, show 64 * 315689 = (128 + 20203264) + 64 * 11 by norm_num,
    V5z.Assemble.two_pow_mul_hw']
  exact V5z.Assemble.hw_le (by norm_num)

/-- **The revealed scalars' step's bound**: `εReveal ≤ 2^-124`. -/
theorem εReveal_le : εReveal ≤ ((2 : ℝ≥0∞) ^ 124)⁻¹ := by
  unfold εReveal
  have h1 := εRevealBad_le
  have h2 := V5z.εfsSim_le
  simp only [V5z.Assemble.inv_two_pow] at h1 h2 ⊢
  calc _ ≤ V5z.Assemble.hw ^ 128 + (3 * V5z.Assemble.hw ^ 128 + 3 * V5z.Assemble.hw ^ 128 +
        V5z.Assemble.hw ^ 128 + V5z.Assemble.hw ^ 128) :=
        add_le_add h1 (add_le_add le_rfl (h2.trans (V5z.Assemble.hw_le (by norm_num))))
    _ = 9 * V5z.Assemble.hw ^ (124 + 4) := by ring
    _ ≤ V5z.Assemble.hw ^ 124 := V5z.Assemble.c_mul_hw_le 124 4 (by norm_num)

/-- **`zeroKnowledge_unconditional`'s error in closed form**: for `Q ≤ 2^64`,
`ζ Q ≤ (Q + 2^46) · 2^-119 + (Q + 2^46)² · 2^-195 + 2^-123`, about `2^-73 + Q · 2^-119`. The floor `2^-73` is the
grinding of `λ` (`PreLam`'s `(Q + 1)` factor, `2^-124` a call, four times in each step's chain) charged on the
reductions' calls after the tested table's commitment: in `T`'s step these include `W`'s opening and the index's
opening, about `2^45` calls each (mostly the proofs of work); see `formal/ZK5End/README.md`, "The theorem". -/
theorem zkBound_le (Q : ℕ) (hQ : Q ≤ 2 ^ 64) :
    V5z.StepWT.GlueW.ζW V5z.Assemble.εOneW Q + (V5z.Assemble.εOneT (4 * Q + V5z.StepWT.QrTW) + V5z.StepWT.δT) +
        εReveal ≤
      ((Q : ℝ≥0∞) + 2 ^ 46) * ((2 : ℝ≥0∞) ^ 119)⁻¹ + ((Q : ℝ≥0∞) + 2 ^ 46) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ +
        ((2 : ℝ≥0∞) ^ 123)⁻¹ := by
  have h := V5z.Assemble.steps_le Q hQ
  have hr := εReveal_le
  simp only [V5z.Assemble.inv_two_pow] at h hr ⊢
  calc _ ≤ (((Q : ℝ≥0∞) + 2 ^ 46) * V5z.Assemble.hw ^ 119 + ((Q : ℝ≥0∞) + 2 ^ 46) ^ 2 * V5z.Assemble.hw ^ 195 +
        V5z.Assemble.hw ^ 125) + V5z.Assemble.hw ^ 124 := add_le_add h hr
    _ = ((Q : ℝ≥0∞) + 2 ^ 46) * V5z.Assemble.hw ^ 119 + ((Q : ℝ≥0∞) + 2 ^ 46) ^ 2 * V5z.Assemble.hw ^ 195 +
        (V5z.Assemble.hw ^ 125 + V5z.Assemble.hw ^ 124) := by ring
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        calc V5z.Assemble.hw ^ 125 + V5z.Assemble.hw ^ 124 ≤ V5z.Assemble.hw ^ 124 + V5z.Assemble.hw ^ 124 :=
              add_le_add (V5z.Assemble.hw_le (by norm_num)) le_rfl
          _ = 2 ^ 1 * V5z.Assemble.hw ^ (123 + 1) := by ring
          _ = V5z.Assemble.hw ^ 123 := V5z.Assemble.two_pow_mul_hw' 123 1

/-- **v5z is zero knowledge over plain WHIR, given only `WiringCheck5`, the honest openings' calls counted tight**
(`zeroKnowledge_unconditional` with `V5z.StepWT.stepT_tight` and `V5z.StepWT.GlueW.stepW_tight`,
`formal/ZK5End/ZK5End/TightSteps.lean`). The reductions' own calls are counted by `ZK5End.TightCost`, each WHIR
operation charged its own blocks (a proof of work `2 nonceFuel + 2`, a commitment of height `h` `13 · 2^h + 2`, a
read or a sample `1`), not mumbai's quarters at the worst operation (`qpo`): `QrTWT = 1,066,763,062` and
`QrWTT = 1,361,150,826` (both `< 2^31`, `tightCalls`) against `QrTW`, `QrWT ≈ 2^46.7`. Within

`ζWT εOneW Q + (εOneT (4 Q + QrTWT) + δT) + εReveal`,

`ζWT ε Q = epsW ε κT (4 Q + QrWTT) + δT`, `κT Q = κW (ρW 0) (Q + 2 (qoT − qoTT))`; in closed form `zkBound_le'`,
about `2^-89 + Q · 2^-119` (119 bits as `Q/ε`). It assumes only `hW : WiringCheck5` (evaluated: `lake exe
membership-v5z-wiring-check`). The instance arguments do not occur in the conclusion; `zeroKnowledge_plainWhir` is
this theorem without them.

**Scope.** `ZeroKnowledgeWith5` is about one proof, made from an empty permutation, the distinguisher's queries all
after it: the statement and witness are quantified over all, but fixed before `π` is sampled (independent of it);
there are no queries before the proof and no second proof under the same `π` (those are `zeroKnowledge_plainWhir_pre`
and `zeroKnowledge_plainWhir_multi`; simulation-extractability is `simulationExtractable`). The model is one lazily sampled uniform permutation of Keccak-f[1600] (`π` and `π⁻¹`), which the simulator programs
(`progOracle`); the relation uses the real Keccak-256. The prover's coins (the masks and the padding rows' words) are
uniform here; the Rust derives them with ChaCha12 keyed by a Keccak-256 KDF (`Randomness::derive`), so deployed zero
knowledge is computational (ChaCha12 as a PRF, and the KDF uses the Keccak-f the model idealises). -/
theorem zeroKnowledge_unconditional' [SampleableType (Fin wLayout.maskDim → K)]
    [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] (hW : C5.WiringCheck5) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ V5z.StepWT.GlueW.ζWT V5z.Assemble.εOneW Q +
        (V5z.Assemble.εOneT (4 * Q + V5z.StepWT.QrTWT) + V5z.StepWT.δT) + εReveal) :=
  zeroKnowledge (V5z.StepWT.GlueW.stepW_tight hW V5z.Assemble.adaptOne_W) (V5z.StepWT.stepT_tight hW)

/-- **The tight reductions' calls in numbers** (`V5z.StepWT.QrTWT_eq`, `QrWTT_eq`). No hypothesis. -/
theorem tightCalls : V5z.StepWT.QrTWT = 1066763062 ∧ V5z.StepWT.QrWTT = 1361150826 :=
  ⟨V5z.StepWT.QrTWT_eq, V5z.StepWT.QrWTT_eq⟩

/-- **`zeroKnowledge_unconditional'`'s error in closed form**: for `Q ≤ 2^64`,
`ζ Q ≤ (Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123`, about `2^-89 + Q · 2^-119` (`zkBound_le` with
`2^46` in place of `2^30`). The floor is the grinding of `λ` charged on the reductions' calls, now counted tight
(`V5z.Assemble.steps_le'`). -/
theorem zkBound_le' (Q : ℕ) (hQ : Q ≤ 2 ^ 64) :
    V5z.StepWT.GlueW.ζWT V5z.Assemble.εOneW Q + (V5z.Assemble.εOneT (4 * Q + V5z.StepWT.QrTWT) + V5z.StepWT.δT) +
        εReveal ≤
      ((Q : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 119)⁻¹ + ((Q : ℝ≥0∞) + 2 ^ 30) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ +
        ((2 : ℝ≥0∞) ^ 123)⁻¹ := by
  have h := V5z.Assemble.steps_le' Q hQ
  have hr := εReveal_le
  simp only [V5z.Assemble.inv_two_pow] at h hr ⊢
  calc _ ≤ (((Q : ℝ≥0∞) + 2 ^ 30) * V5z.Assemble.hw ^ 119 + ((Q : ℝ≥0∞) + 2 ^ 30) ^ 2 * V5z.Assemble.hw ^ 195 +
        V5z.Assemble.hw ^ 125) + V5z.Assemble.hw ^ 124 := add_le_add h hr
    _ = ((Q : ℝ≥0∞) + 2 ^ 30) * V5z.Assemble.hw ^ 119 + ((Q : ℝ≥0∞) + 2 ^ 30) ^ 2 * V5z.Assemble.hw ^ 195 +
        (V5z.Assemble.hw ^ 125 + V5z.Assemble.hw ^ 124) := by ring
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        calc V5z.Assemble.hw ^ 125 + V5z.Assemble.hw ^ 124 ≤ V5z.Assemble.hw ^ 124 + V5z.Assemble.hw ^ 124 :=
              add_le_add (V5z.Assemble.hw_le (by norm_num)) le_rfl
          _ = 2 ^ 1 * V5z.Assemble.hw ^ (123 + 1) := by ring
          _ = V5z.Assemble.hw ^ 123 := V5z.Assemble.two_pow_mul_hw' 123 1

/-- **v5z is zero knowledge over plain WHIR, given only `WiringCheck5`** (`zeroKnowledge_unconditional'` with its
instance arguments supplied: the masks' samplers `instSampleableTypeFinFunc`, `Fintype Digest` from
`instFintypeVector`). The deployed prover (`realPcs`, mumbai's plain WHIR prover on the masked layouts) against
`simulator5` with its programmed oracle `progOracle`, within `ζWT εOneW Q + (εOneT (4 Q + QrTWT) + δT) + εReveal`,
in closed form `zkBound_le'`: for `Q ≤ 2^64` at most `(Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123`, about
`2^-89 + Q · 2^-119`. Its one hypothesis is `hW : WiringCheck5`, evaluated by `lake exe membership-v5z-wiring-check`
(`wiringCheck5B = true`).

**Scope.** `ZeroKnowledgeWith5` is about one proof, made from an empty permutation, the distinguisher's queries all
after it: the statement and witness are quantified over all, but fixed before `π` is sampled (independent of it);
there are no queries before the proof and no second proof under the same `π` (those are `zeroKnowledge_plainWhir_pre`
and `zeroKnowledge_plainWhir_multi`; simulation-extractability is `simulationExtractable`). The model is one lazily sampled uniform permutation of Keccak-f[1600] (`π` and `π⁻¹`), which the simulator programs
(`progOracle`); the relation uses the real Keccak-256. The prover's coins (the masks and the padding rows' words) are
uniform here; the Rust derives them with ChaCha12 keyed by a Keccak-256 KDF (`Randomness::derive`), so deployed zero
knowledge is computational (ChaCha12 as a PRF, and the KDF uses the Keccak-f the model idealises). -/
theorem zeroKnowledge_plainWhir (hW : C5.WiringCheck5) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ V5z.StepWT.GlueW.ζWT V5z.Assemble.εOneW Q +
        (V5z.Assemble.εOneT (4 * Q + V5z.StepWT.QrTWT) + V5z.StepWT.δT) + εReveal) :=
  letI : SampleableType (Fin wLayout.maskDim → K) := @instSampleableTypeFinFunc wLayout.maskDim K _
  letI : SampleableType (Fin tLayout.maskDim → K) := @instSampleableTypeFinFunc tLayout.maskDim K _
  letI : Fintype Digest := instFintypeVector UInt64 4
  zeroKnowledge_unconditional' hW

/-- **`zeroKnowledge_plainWhir` with its error in closed form** (`zkBound_le'`): given `WiringCheck5`, v5z over plain
WHIR is zero knowledge for `simulator5` and `progOracle` within some `ζ` with
`ζ Q ≤ (Q + 2^30) · 2^-119 + (Q + 2^30)² · 2^-195 + 2^-123` for every `Q ≤ 2^64`. The same scope as
`zeroKnowledge_plainWhir`. -/
theorem zeroKnowledge_plainWhir_exists (hW : C5.WiringCheck5) :
    ∃ ζ : ℕ → ℝ≥0∞,
      (∀ Q, Q ≤ 2 ^ 64 → ζ Q ≤ ((Q : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 119)⁻¹ +
        ((Q : ℝ≥0∞) + 2 ^ 30) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ + ((2 : ℝ≥0∞) ^ 123)⁻¹) ∧
      ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle ζ :=
  ⟨_, zkBound_le', zeroKnowledge_plainWhir hW⟩

/-- **v5z is zero knowledge over plain WHIR with a pre-proof phase, given only `WiringCheck5`** (`V5z.zeroKnowledge_pre`,
`formal/ZK5End/ZK5End/PreEnd.lean`, its instance arguments supplied as in `zeroKnowledge_plainWhir`). The
distinguisher first runs a pre-proof phase `A`, a computation of at most `Qpre` calls of `π`, `π⁻¹` (and coins)
returning its state, a statement and a witness chosen after those calls; the experiment checks the relation (a pair
outside it gives `false` in both worlds) and runs the deployed prover (`realPcs`, mumbai's plain WHIR on the masked
layouts) or `simulator5` (its oracle `progOracle` answering both phases); then the post-proof phase `D st`, of at most
`Q` calls, on the proof. The two verdicts are within `ζPre Qpre Q`, in closed form `zeroKnowledge_plainWhir_pre_exists`:
for `Q + Qpre ≤ 2^64`, `N = Q + Qpre`, at most `(N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-109` (the pre-proof
calls count as the post-proof ones). It contains `zeroKnowledge_plainWhir`'s statement (`zeroKnowledge_of_pre`: the
pre-proof phase that returns a fixed statement and witness).

**Scope.** One proof; the distinguisher's queries before and after it, the statement and witness chosen adaptively
after the pre-proof queries. Several proofs under one `π`: `zeroKnowledge_plainWhir_multi`, which applies this theorem
once a proof; simulation-extractability: `simulationExtractable`. The model and the
coins are as in `zeroKnowledge_plainWhir` (a lazily sampled uniform permutation of Keccak-f[1600], programmed by the
simulator; the prover's coins uniform, the Rust's from ChaCha12 under a Keccak-256 KDF, so deployed zero knowledge is
computational). -/
theorem zeroKnowledge_plainWhir_pre (hW : C5.WiringCheck5) :
    ZeroKnowledgeWith5Pre (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle ζPre :=
  letI : SampleableType (Fin wLayout.maskDim → K) := @instSampleableTypeFinFunc wLayout.maskDim K _
  letI : SampleableType (Fin tLayout.maskDim → K) := @instSampleableTypeFinFunc tLayout.maskDim K _
  letI : Fintype Digest := instFintypeVector UInt64 4
  V5z.zeroKnowledge_pre hW

/-- **`zeroKnowledge_plainWhir_pre` with its error in closed form** (`V5z.ζPre_le`): given `WiringCheck5`, v5z over
plain WHIR is zero knowledge with a pre-proof phase for `simulator5` and `progOracle` within some `ζ` with
`ζ Qpre Q ≤ (N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-109`, `N = Q + Qpre`, for every `Q + Qpre ≤ 2^64`. The
same scope as `zeroKnowledge_plainWhir_pre`. -/
theorem zeroKnowledge_plainWhir_pre_exists (hW : C5.WiringCheck5) :
    ∃ ζ : ℕ → ℕ → ℝ≥0∞,
      (∀ Qpre Q, Q + Qpre ≤ 2 ^ 64 → ζ Qpre Q ≤ (((Q + Qpre : ℕ) : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 119)⁻¹ +
        (((Q + Qpre : ℕ) : ℝ≥0∞) + 2 ^ 30) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ + ((2 : ℝ≥0∞) ^ 109)⁻¹) ∧
      ZeroKnowledgeWith5Pre (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle ζ :=
  ⟨ζPre, fun Qpre Q h ↦ V5z.ζPre_le hW Qpre Q h, zeroKnowledge_plainWhir_pre hW⟩

/-- **The pre-proof statement contains the one-proof statement** (`V5z.zeroKnowledgeWith5_of_pre`): the pre-proof
phase that makes no call and returns a fixed statement and witness of the relation. -/
theorem zeroKnowledge_of_pre {Hd : Type} {pcs : PcsOps (OracleComp RandomPermutationOracles) Hd} {S : Type}
    {s₀ : S} {sim : Statement → StateT S ProbComp (Option Proof5)}
    {simOracle : QueryImpl RandomPermutationOracles (StateT S ProbComp)} {ζ : ℕ → ℕ → ℝ≥0∞}
    (h : ZeroKnowledgeWith5Pre pcs s₀ sim simOracle ζ) : ZeroKnowledgeWith5 pcs s₀ sim simOracle (ζ 0) :=
  V5z.zeroKnowledgeWith5_of_pre h

/-- **v5z is zero knowledge over plain WHIR for several proofs under one permutation, given only `WiringCheck5`**
(`V5z.zeroKnowledge_multi`, `formal/ZK5End/ZK5End/MultiEnd.lean`, its instance arguments supplied as in
`zeroKnowledge_plainWhir`). The distinguisher is an interactive computation (`V5z.Multi.MultiAdv5`) that interleaves
its calls of `π`, `π⁻¹` (at most `Q`) with requests for proofs of statements and witnesses of its choice (at most `k`),
chosen adaptively. In the real world each request in the relation is answered by the deployed prover (`realPcs`,
fresh uniform coins), all against one lazily sampled permutation; in the ideal world by `simulator5` on the statement,
every call (the distinguisher's and the simulations') answered by `progOracle` from one shared state; a request
outside the relation is answered `none` in both. The verdicts are within `V5z.Multi.ζMulti k Q`, in closed form
`zeroKnowledge_plainWhir_multi_exists`: `k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)` with
`N = 2 Q + k · 2^32 ≤ 2^64`, about `k² · 2^-87 + k · Q · 2^-118`: meaningful for moderate `k` only (about `2^-38` at
`k = 2^20`, `Q = 2^60`), vacuous past `k = 2^32` (`ζMulti = 1` there). The 119 bits as `Q/ε` are for one proof. Proof: a hybrid over the proofs (the first `j` real, the rest simulated), each step the
pre-proof theorem `zeroKnowledge_plainWhir_pre` (the earlier proofs real, so the pre-proof phase is a computation of
the model; the later simulated proofs' programming kept privately in the post-proof phase, `V5z.Multi.emulRun`, within
`2^-111`).

**Scope.** Several proofs under one `π`, the distinguisher's queries before, between and after them; no
simulation-extractability. The model and the coins are as in `zeroKnowledge_plainWhir`. -/
theorem zeroKnowledge_plainWhir_multi (hW : C5.WiringCheck5) :
    V5z.Multi.ZeroKnowledgeMulti5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      V5z.Multi.ζMulti :=
  letI : SampleableType (Fin wLayout.maskDim → K) := @instSampleableTypeFinFunc wLayout.maskDim K _
  letI : SampleableType (Fin tLayout.maskDim → K) := @instSampleableTypeFinFunc tLayout.maskDim K _
  letI : Fintype Digest := instFintypeVector UInt64 4
  V5z.zeroKnowledge_multi hW

/-- **`zeroKnowledge_plainWhir_multi` with its error in closed form**: given `WiringCheck5`, v5z over plain WHIR is
zero knowledge for several proofs under one permutation within some `ζ` with, for `N = 2 Q + k · 2^32 ≤ 2^64`,
`ζ k Q ≤ k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)`, about `k² · 2^-87 + k · Q · 2^-118` (meaningful
for moderate `k` only; vacuous past `k = 2^32`). -/
theorem zeroKnowledge_plainWhir_multi_exists (hW : C5.WiringCheck5) :
    ∃ ζ : ℕ → ℕ → ℝ≥0∞,
      (∀ k Q, 2 * Q + k * 2 ^ 32 ≤ 2 ^ 64 → ζ k Q ≤ (k : ℝ≥0∞) *
        ((((2 * Q + k * 2 ^ 32 : ℕ) : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 119)⁻¹ +
          (((2 * Q + k * 2 ^ 32 : ℕ) : ℝ≥0∞) + 2 ^ 30) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ + ((2 : ℝ≥0∞) ^ 108)⁻¹)) ∧
      V5z.Multi.ZeroKnowledgeMulti5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle ζ :=
  ⟨V5z.Multi.ζMulti, fun k Q h ↦ by unfold V5z.Multi.ζMulti; rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')],
    zeroKnowledge_plainWhir_multi hW⟩

/-- **v5z is simulation-extractable, the challenge proof verified on the permutation's own edges**
(`V5z.SE.simulationExtractable`, `formal/SE5`), with **no hypothesis** (not even `WiringCheck5`). The adversary
(`V5z.SE.SEAdv5`) is given the index commitment and interleaves, adaptively, at most `Q` calls of `π`, `π⁻¹` with at
most `k` requests for simulated proofs of statements of its choice (true or false, no witness), answered by
`simulator5`; every call (the adversary's, the simulations', the verifier's) is answered by `progOracle` from one
state (`V5z.SE.seExperiment5`; read without its record it is the natural experiment, `seExperiment5_view`). It wins
(`V5z.SE.BreaksSE5`) if `verifier5` accepts its statement and proof, **none of the verifier's calls of `π` is
answered by a programmed edge** (`touched = false`), and the straight-line extractor `extractor5` (knowledge
soundness's) finds no witness, reading the setup's evaluations and the record of the experiment's calls of `π`,
`π⁻¹`: the adversary's, the simulator's own and the verifier's, the first of each per direction, without the calls a
programmed edge answered (it reads no programmed edge, no coin of the simulator, no fake table). No freshness is
asked: a simulated proof's `W` and `T` openings verify through their programmed leaves, so returning it does not win
(but for a programmed input called before its programming, the coupling's flag). Error
`V5z.SE.seErr k Q`: knowledge soundness's `ksBound5` at `Q + k · Csim + QV` calls, plus the private emulation's
coupling (`Qπ · k · Pmax · cInv`) and the simulated proofs' bad programming (`(Q + (Csim + Pmax) k) · βcall`).
Proof: the private emulation of the programming (`V5z.Multi.layerF`) is a knowledge-soundness adversary
(`V5z.SE.advKS`); the coupling (`V5z.Multi.close_core`) moves the experiment to it; where the challenge proof's
verification avoids the programmed edges, its verdict is replayed on the real permutation and the extractor's input
is the adversary's transcript.

**Scope.** Not covered: the fully programmable notion, where the challenge proof may verify through a programmed edge
(an opened leaf of a simulated proof reused in the challenge proof); there the reduction to knowledge soundness does
not apply and the needed extraction argument in the programmed model is not proved. Strong simulation-extractability
fails in that notion (`docs/membership/V5Z.md` §4.1). -/
theorem simulationExtractable : V5z.SE.SimulationExtractable5 V5z.SE.seErr :=
  V5z.SE.simulationExtractable

/-- **`simulationExtractable` with its error in closed form** (`V5z.SE.seErr_le`): for `Q + k · 2^32 ≤ 2^63`,
`(Q + k · 2^31 + 2^23) · 2^-126 + 2^-234` (about `2^-103` at `Q = k = 0`, `2^-63` at `Q = 2^63`). No
hypothesis. -/
theorem simulationExtractable_exists :
    ∃ ε : ℕ → ℕ → ℝ≥0∞,
      (∀ k Q, Q + k * 2 ^ 32 ≤ 2 ^ 63 → ε k Q ≤ ((Q + k * 2 ^ 31 + 2 ^ 23 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 126)⁻¹ +
        ((2 : ℝ≥0∞) ^ 234)⁻¹) ∧
      V5z.SE.SimulationExtractable5 ε :=
  ⟨V5z.SE.seErr, fun _ _ h ↦ by
    rw [V5z.Assemble.inv_two_pow, V5z.Assemble.inv_two_pow]
    exact V5z.SE.seErr_le h, simulationExtractable⟩

/-- **The simulation-extractability experiment is the natural one** (`V5z.SE.seExperiment5_view`): its statement,
proof and verdict are those of the setup, the adversary against `progOracle` and `simulator5` on one state, then
`verifier5` over `progOracle` on the same state. -/
theorem seExperiment5_view (B : V5z.SE.SEAdv5) :
    (fun z ↦ (z.1.stmt, z.1.proof, z.1.accepted)) <$> V5z.SE.seExperiment5 B = V5z.SE.seNatural B :=
  V5z.SE.seExperiment5_view B

/-- `εfsSim ≤ 2^-160` (`V5z.εfsSim_le`). -/
theorem εfsSim_le : εfsSim ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ := V5z.εfsSim_le

/-- **The v5z contract is v5z's verifier** (`Evm5.evm_accepts_iff_verifyWith`, `formal/Evm5`): on the calldata
(`321` bytes) of a statement and a proof, with the circuit's commitment `index` in storage and the deployed
Keccak-256, the contract accepts exactly when `verifyWith5` at Keccak-f[1600] does. It models what the block proves
of declared claim `k` by `Evm.pcsOpen` (the claim's bytes read back, then the opening check with the proof's opening
`k`); the bytecode computes the recorded graph `Evm5/Graph.lean` (by tests: `graph5_lean_is_current`). No other
hypothesis. -/
theorem contract_iff_verifier (index : Commitment) (stmt : Statement) (proof : Proof5) (frame : UInt8)
    (cd : List UInt8) (h : Evm5.calldata stmt proof.reduction frame = some cd) :
    Evm5.accepts (Evm.pcsOpen proof.openings) (Implementation.deployed index cd) = true ↔
      Id.run (verifyWith5 (m := Id) (fun s ↦ pure (keccakF1600 s)) 22 index stmt proof) = true :=
  Evm5.evm_accepts_iff_verifyWith index stmt proof frame cd h

/-- **(P5z) of the deployed circuit** (`Kc5Deployed.p5z_deployed`, `formal/Kc5Circuit`): the peeling of
`docs/membership/V5Z_POLES.md` reaches every gate and pin of the padded wiring, proved from the circuit's structure
(nothing evaluated). No hypothesis. -/
theorem poleCondition : Kc5Deployed.deployedParams5.P5z :=
  Kc5Deployed.p5z_deployed

/-- **The deployed circuit uses `3,878,615` rows** (`Kc5Circuit.usedR_eq_count`, a structural count in the kernel),
so the `315,689` padding rows fit in `2^22`. No hypothesis. -/
theorem rowCount : Kc5Circuit.usedR = 3878615 :=
  Kc5Circuit.usedR_eq_count

/-- **v5z's completeness** (`PcsQuotient5.completeness5_end`, `formal/Completeness5`): for every statement and
witness of the relation, the completeness experiment (the deployed index's commitment, uniform coins: the padding
rows' words and `W`'s and `T`'s masks, the honest prover `proveWith5` with `2^25` nonces a proof of work, the verifier
`verifyWith5`, all over one random permutation) rejects with probability at most `2^-166`:
`(2^24 + 4)/2^192` degenerate `α` (the labels, the `b` correction's two roots, `σ_u(0)`, `σ_v(0)`), `(5 · 2^23 + 12)/2^192`
degenerate `s`, `2^-256` (a repeated chain state), `2^-304` (the three openings' proofs of work) and `(2^48)²/2^508`
(the random permutation against two random oracles). It assumes only `WiringCheck5`, an evaluated check on the
deployed index (`lake exe membership-v5z-wiring-check` prints `wiringCheck5B = true`: `c₃ = c₄ = 0`, `c₂ ≠ 0`). -/
theorem completeness (hW : C5.WiringCheck5) : Completeness5 ((2 : ℝ≥0∞)⁻¹ ^ 166) :=
  completeness5_end hW

/-- **The completeness error in numbers** (`PcsQuotient5.deltaV5_le`): `deltaV5 ≤ 2^-166`. No hypothesis. -/
theorem completenessBound : deltaV5 ≤ (2 : ℝ≥0∞)⁻¹ ^ 166 :=
  deltaV5_le

/-- **Completeness's and zero knowledge's samplers of the coins are equal in law** (`V5z.Coins.coins_eqd`): the
first (`PcsQuotient5.sampleCoins5`) reads padding row `k`'s `X, Y, C` at raw words `3k, 3k + 1, 3k + 2`, the second
(`V5z.sampleCoins5`) draws every `X`, then every `Y`, then every `C`, then the masks; both are uniform on `Coins5`
(proved at generic sizes, `V5z.Coins.prEvent_split`, `prEvent_triZK`). They are interchangeable in every run against
the lazily sampled permutation (`V5z.Coins.sampler_swap`). No hypothesis. -/
theorem samplers_eqd :
    simulateQ PcsQuotient.EndToEnd.coinsOf PcsQuotient5.sampleCoins5 =ᵈ V5z.coinsDist5 :=
  V5z.Coins.coins_eqd

/-- **Zero knowledge's real experiment is one prover run followed by the distinguisher**
(`V5z.Coins.realExperiment5_eq`): `realProof5` draws the coins with `V5z.sampleCoins5` and runs the deployed prover
over plain WHIR (`realPcs`) on `circuit5`. No hypothesis. -/
theorem realExperiment5_eq (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    realExperiment5 stmt w D = runWithRandomPermutation (V5z.Coins.realProof5 stmt w >>= D) :=
  V5z.Coins.realExperiment5_eq stmt w D

/-- **v5z's completeness on zero knowledge's prover run** (`V5z.Coins.completeness_shared`): for every statement and
witness of the relation, the setup (the deployed index's commitment), the prover run `V5z.Coins.realProof5` (zero
knowledge's sampler `V5z.sampleCoins5` and the deployed prover over plain WHIR, as in `realExperiment5_eq`) and the
verifier `verifyWith5` reject with probability at most `2^-166`. The same hypothesis as `completeness`:
`WiringCheck5`, evaluated (`lake exe membership-v5z-wiring-check`). So completeness and zero knowledge
(`zeroKnowledge_plainWhir`) are stated for one sampler and one prover run. -/
theorem completeness_shared (hW : C5.WiringCheck5) (stmt : Statement) (w : Secret) (hrel : Relation stmt w) :
    Pr{let v ← V5z.Coins.completenessExperimentShared stmt w}[v = false] ≤ (2 : ℝ≥0∞)⁻¹ ^ 166 :=
  V5z.Coins.completeness_shared hW stmt w hrel

/-- **The deployed coins are read from the keystream at the positions `RunCoins.ofStream` names**
(`V5z.Stream.deployed_coins`): for every key, `RunCoins.ofKey key` (ChaCha12 as `rand_chacha` 0.9's `ChaCha12Rng`, the
Rust's `Randomness::derive`) at the deployed circuit's size is `RunCoins.ofStream (chachaStream key) 24 padRows`, the
keystream's 64-bit word `i` of stream `st` being `chachaWord … st i` (block `⌊i/8⌋`'s little-endian word `i mod 8`;
`PcsQuotient5.wordLE_keystreamWords`). No hypothesis. -/
theorem deployed_coins (key : List UInt8) :
    RunCoins.ofKey key circuit5.cellVars circuit5.padRows =
      RunCoins.ofStream (chachaStream key) 24 padRows :=
  V5z.Stream.deployed_coins key

/-- **The prover reads each coin at its own stream position** (`V5z.Stream.enc_injective`): coin word `j` (of
`coinWords5`, completeness's order) is read at `V5z.Stream.enc j`, and distinct coins at distinct positions. No
hypothesis. -/
theorem enc_injective (j j' : ℕ) (hj : j < coinWords5) (hj' : j' < coinWords5)
    (h : V5z.Stream.enc j = V5z.Stream.enc j') : j = j' :=
  V5z.Stream.enc_injective j j' hj hj' h

/-- **The deployed proof is the theorems' proof of the words its keystream gives at the read positions**
(`V5z.Stream.deployed_prove`): for every key and every PCS, the prover with `RunCoins.ofKey key` makes the proof the
theorems' prover makes with `RunCoins.ofCoins5 (coins5Of (readWords (chachaStream key)))`. No hypothesis. -/
theorem deployed_prove {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) {Hd : Type}
    (pcs : PcsOps m Hd) (fuel : ℕ) (stmt : Statement) (cells₀ : Array K) (key : List UInt8) :
    proveWithPcs5 F pcs fuel circuit5 stmt cells₀ (RunCoins.ofKey key circuit5.cellVars circuit5.padRows) =
      proveWithPcs5 F pcs fuel circuit5 stmt cells₀
        (RunCoins.ofCoins5 (coins5Of (V5z.Stream.readWords (chachaStream key)))) :=
  V5z.Stream.deployed_prove F pcs fuel stmt cells₀ key

/-- **The deployed prover with an ideal stream is zero knowledge over plain WHIR, given only `WiringCheck5`**
(`V5z.Stream.zeroKnowledgeStream_of` with `zeroKnowledge_plainWhir`). For every stream `S ws` that reads the model's
uniform words `ws` at the prover's positions (`ReadsAs`: word `j` at `enc j`, the positions distinct by
`enc_injective`; any words elsewhere), the deployed prover reading its coins from `S ws` as it reads its keystream
(`RunCoins.ofStream`, `deployed_coins`) is zero knowledge for `simulator5` and `progOracle` within
`zeroKnowledge_plainWhir`'s bound (`zkBound_le'`: about `2^-89 + Q · 2^-119`); its experiment is
`realExperiment5`'s in law (`V5z.Stream.streamExperiment5_eqd`). The scope is `zeroKnowledge_plainWhir`'s.

**The step left is computational**: the deployed stream is `chachaStream (kdfKey seed label cells)`. Replacing it
by an ideal one is ChaCha12's pseudorandomness as a function of its key at the fixed, distinct positions read, for a
key indistinguishable from uniform (Keccak-256 of a fresh secret seed, `kdfKey`); this is an assumption on ChaCha12
and the KDF, outside this model. -/
theorem zeroKnowledge_plainWhir_stream (hW : C5.WiringCheck5) {S : List UInt64 → UInt64 → ℕ → UInt64}
    (hS : ∀ ws, V5z.Stream.ReadsAs (S ws) ws) :
    V5z.Stream.ZeroKnowledgeStream5 S simS₀ simulator5 progOracle
      (fun Q ↦ V5z.StepWT.GlueW.ζWT V5z.Assemble.εOneW Q +
        (V5z.Assemble.εOneT (4 * Q + V5z.StepWT.QrTWT) + V5z.StepWT.δT) + εReveal) :=
  V5z.Stream.zeroKnowledgeStream_of hS (zeroKnowledge_plainWhir hW)

/-- **`zeroKnowledge_plainWhir_stream` at the ideal stream** `V5z.Stream.idealStream` (the uniform words at the
positions read, zero elsewhere): the hypothesis `ReadsAs` is met (`V5z.Stream.idealStream_reads`, by `enc`'s left
inverse `dec`), so the statement is not vacuous. Given only `WiringCheck5`. -/
theorem zeroKnowledge_idealStream (hW : C5.WiringCheck5) :
    V5z.Stream.ZeroKnowledgeStream5 V5z.Stream.idealStream simS₀ simulator5 progOracle
      (fun Q ↦ V5z.StepWT.GlueW.ζWT V5z.Assemble.εOneW Q +
        (V5z.Assemble.εOneT (4 * Q + V5z.StepWT.QrTWT) + V5z.StepWT.δT) + εReveal) :=
  zeroKnowledge_plainWhir_stream hW V5z.Stream.idealStream_reads

end V5z.End

/-- info: 'V5z.End.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.completeness

/-- info: 'V5z.End.knowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.knowledgeSoundness

/-- info: 'V5z.End.ksBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.ksBound_le

/-- info: 'V5z.End.stepReveal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.stepReveal

/-- info: 'V5z.End.εfsSim_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.εfsSim_le

/-- info: 'V5z.End.zeroKnowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge

/-- info: 'V5z.End.zeroKnowledge_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_final

/-- info: 'V5z.End.zeroKnowledge_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_unconditional

/-- info: 'V5z.End.zkBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zkBound_le

/-- info: 'V5z.End.contract_iff_verifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.contract_iff_verifier

/-- info: 'V5z.End.poleCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.poleCondition

/-- info: 'V5z.End.rowCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.rowCount

/-- info: 'V5z.End.index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.index_eq

/-- info: 'V5z.End.zeroKnowledge_unconditional'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_unconditional'

/-- info: 'V5z.End.tightCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.tightCalls

/-- info: 'V5z.End.zkBound_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zkBound_le'

/-- info: 'V5z.End.zeroKnowledge_plainWhir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_plainWhir

/-- info: 'V5z.End.zeroKnowledge_plainWhir_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_plainWhir_exists

/-- info: 'V5z.End.zeroKnowledge_plainWhir_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_plainWhir_pre

/-- info: 'V5z.End.zeroKnowledge_plainWhir_pre_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_plainWhir_pre_exists

/-- info: 'V5z.End.zeroKnowledge_of_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_of_pre

/-- info: 'V5z.End.samplers_eqd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.samplers_eqd

/-- info: 'V5z.End.realExperiment5_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.realExperiment5_eq

/-- info: 'V5z.End.completeness_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.completeness_shared

/-- info: 'V5z.End.deployed_coins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.deployed_coins

/-- info: 'V5z.End.enc_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.enc_injective

/-- info: 'V5z.End.deployed_prove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.deployed_prove

/-- info: 'V5z.End.zeroKnowledge_plainWhir_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_plainWhir_stream

/-- info: 'V5z.End.zeroKnowledge_idealStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_idealStream

/-- info: 'V5z.End.zeroKnowledge_plainWhir_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_plainWhir_multi

/-- info: 'V5z.End.zeroKnowledge_plainWhir_multi_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.zeroKnowledge_plainWhir_multi_exists

/-- info: 'V5z.End.simulationExtractable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.simulationExtractable

/-- info: 'V5z.End.simulationExtractable_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.simulationExtractable_exists

/-- info: 'V5z.End.seExperiment5_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.seExperiment5_view

/-- info: 'V5z.End.completenessBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.completenessBound

/-- info: 'V5z.End.εReveal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.εReveal_le

/-- info: 'V5z.End.εRevealBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.End.εRevealBad_le
