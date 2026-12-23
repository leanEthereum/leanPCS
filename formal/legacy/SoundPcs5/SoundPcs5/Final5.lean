-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/SoundPcs/SoundPcs/Final.lean` of this repository (`knowledgeSoundness_deployed_pcs_of`,
-- `deployedBound`) to v5c: `W` at `26` variables, the chain and rounds of `formal/ComposePcs5`.
import SoundPcs5.Trace5

/-!
# Knowledge soundness of v5c's deployed verifier of the EIP's PCS claims

**`knowledgeSoundness_deployed_pcs5_of`**: in leanerVM `mumbai`'s two-oracle model (`KeccakCalls`), the setup commits
to the index table `q₀` (`SoundPcs.setupPcs q₀`, `24` variables: `2^20` queries and `24` more); the adversary, of at
most `Q` queries, is given the index commitment and outputs a statement, two commitments (`W`, `T`), five values and
three opening proofs; the verifier (`dExp5`) runs the chain (`chainWith5`), the claims of `PcsQuotient5.claimsAt5` at
`2^22` rows, and the three openings (`pcsOpen`). For any read of the claims as F1's decision (`ClaimsMatch5`) and F1's
round counts (`ComposePcs5.RoundsSound5`) at a round error at most `2^-164`, the probability that it accepts while no
message the extractor reads off the adversary's Keccak-256 log (`W`'s Merkle word decoded by `colCode 26`) is a
witness of the statement is at most `deployedBound5 Q`:

* three opening terms, `openingBound (N₀ + k · 10150)`, `k = 0, 1, 2`, `N₀ = 2^20 + 24 + Q + 6`;
* the binding of `W`'s and `T`'s lists at their out-of-domain points, `bindTerm 26` and `bindTerm 28`
  (`δc 26 ≤ 2^-166`, `δc 28 ≤ 2^-169`);
* the chain, `N (2^-164 + 8 N / 2^256)`.

**`deployedBound5_le`**: for `N = Q + 2^21 ≤ 2^100`, `deployedBound5 Q ≤ N · 2^-126` (the three opening terms,
`2^-128` a query each, dominate: about `126.4` bits as `Q/ε`).
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open OracleSpec OracleComp NNReal
open scoped ENNReal

namespace SoundPcs5

open Compose ComposePcs ComposePcs5 SoundPcs QuotientRpm LeanVM LeanVM.Protocol
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd WhirBridge
open WhirBridge.Pcs

-- The runs are kept folded: no unification evaluates them.
attribute [local irreducible] stage DA5 SoundPcs5.e1 SoundPcs5.e2 dExp5 withSetup5 setupPcs loggedKC

/-- **v5c's deployed bound**: three opening terms, `W`'s and `T`'s binding terms, the chain. -/
noncomputable def deployedBound5 (Q : ℕ) : ℝ≥0∞ :=
  openingBound (N₀ Q) + openingBound (N₀ Q + 10150) + openingBound (N₀ Q + 10150 + 10150) +
    bindTerm 26 Q + bindTerm 28 Q +
    ((Nall Q : ℕ) : ℝ≥0∞) * (((1 / 2 ^ 164 : ℝ≥0) : ℝ≥0∞) + 8 * ((Nall Q : ℕ) : ℝ≥0∞) / 2 ^ 256)

variable {K : Type} [Field K] [DecidableEq K] [CharP K 2] [Algebra K E] {P : V5zCore.Kc5.Params K}
  (W : Wire5 P E) (hR : RoundsSound5 W) (hre : Kc5.roundError P E ≤ ((1 / 2 ^ 164 : ℝ≥0) : ℝ≥0∞))
include hR hre

/-- **Knowledge soundness of v5c's deployed verifier of the EIP's PCS claims**, for any committed index table
`q₀`, any match `M` of the claims to F1's decision and F1's round counts, in mumbai's two-oracle model, at `2^22`
rows. -/
theorem knowledgeSoundness_deployed_pcs5_of (q₀ : Column 24) (M : ClaimsMatch5 W q₀)
    (A₀ : Bytes32 × E → OracleComp KeccakCalls (RootProof5 E × Rest)) (Q : ℕ)
    (hQ : ∀ c, IsTotalQueryBound (A₀ c) Q) :
    Pr{let z ← (simulateQ randomOracle (dExp5 W pcsOpen (withSetup5 (setupPcs q₀) A₀))).run' ∅}[
        BreaksD5 W M.cW z] ≤ deployedBound5 Q := by
  have hA : IsTotalQueryBound (withSetup5 (setupPcs q₀) A₀) (2 ^ 20 + 24 + Q) :=
    isTotalQueryBound_withSetup5 _ A₀ _ Q (setupPcs_queryBound _) hQ
  -- The rest: a bad fresh query.
  have hrest : Pr{let z ← (simulateQ randomOracle (dExp5 W pcsOpen (withSetup5 (setupPcs q₀) A₀))).run' ∅}[
      BreaksD5 W M.cW z ∧ ¬ EW5 pcsOpen z ∧ ¬ Eσ5 pcsOpen z ∧ ¬ ET5 pcsOpen z ∧ ¬ EBn5 26 z ∧ ¬ EBn5 28 z] ≤
      ((Nall Q : ℕ) : ℝ≥0∞) * (((1 / 2 ^ 164 : ℝ≥0) : ℝ≥0∞) + 8 * ((Nall Q : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
    refine prEvent_randomOracle_le_of_freshBad_dep (R := KeccakCalls)
      (dExp5 W pcsOpen (withSetup5 (setupPcs q₀) A₀)) (Nall Q) (qb_dExp5 W pcsOpen _ _ hA) S₀ S₀_finite _
      (advBad5P W M.KP (withSetup5 (setupPcs q₀) A₀)) _ (fun S hS c t ht hcard => ?_)
      (fun T h => trace_dExp5 W pcsOpen M A₀ T h)
    have hS' : ∀ v : QuotientRpm.Bytes32, (Sum.inl v.toList : List UInt8 ⊕ KeccakState) ∈ S :=
      fun v => hS _ (Or.inl ⟨v, rfl⟩)
    have hSz : ∀ x, M.KP.zin x → (Sum.inl x : List UInt8 ⊕ KeccakState) ∈ S :=
      fun x hx => hS _ (Or.inr ⟨x, hx, rfl⟩)
    refine (prob_advBad5P W M.KP hR _ S hS' hSz c t ht).trans ?_
    rw [add_comm]
    gcongr
    · have h10 : 10 ≤ Nall Q := by simp only [Nall, N₀]; omega
      have : 7 * (cacheDom c).card + 8 ≤ 8 * Nall Q := by omega
      calc ((7 * (cacheDom c).card + 8 : ℕ) : ℝ≥0∞) ≤ ((8 * Nall Q : ℕ) : ℝ≥0∞) := by
            exact_mod_cast this
        _ = 8 * ((Nall Q : ℕ) : ℝ≥0∞) := by push_cast; ring
  -- The split.
  set mx := (simulateQ randomOracle (dExp5 W pcsOpen (withSetup5 (setupPcs q₀) A₀))).run' ∅ with hmx
  have hsplit : ∀ z, BreaksD5 W M.cW z → EW5 pcsOpen z ∨ Eσ5 pcsOpen z ∨ ET5 pcsOpen z ∨ EBn5 26 z ∨
      EBn5 28 z ∨ (BreaksD5 W M.cW z ∧ ¬ EW5 pcsOpen z ∧ ¬ Eσ5 pcsOpen z ∧ ¬ ET5 pcsOpen z ∧
        ¬ EBn5 26 z ∧ ¬ EBn5 28 z) := by
    intro z hb
    by_cases h1 : EW5 pcsOpen z
    · exact Or.inl h1
    by_cases h2 : Eσ5 pcsOpen z
    · exact Or.inr (Or.inl h2)
    by_cases h3 : ET5 pcsOpen z
    · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : EBn5 26 z
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    by_cases h5 : EBn5 28 z
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, h1, h2, h3, h4, h5⟩))))
  refine (prEvent_mono mx _ _ hsplit).trans ?_
  refine (prEvent_or_le _ _ _).trans ?_
  refine (add_le_add (prEvent_EW5_le W pcsOpen _ _ hA) ((prEvent_or_le _ _ _).trans
    (add_le_add (prEvent_Eσ5_le W pcsOpen _ _ hA) ((prEvent_or_le _ _ _).trans
    (add_le_add (prEvent_ET5_le W pcsOpen _ _ hA) ((prEvent_or_le _ _ _).trans
    (add_le_add (prEvent_EBn5_le W pcsOpen _ _ hA 26 adm26) ((prEvent_or_le _ _ _).trans
    (add_le_add (prEvent_EBn5_le W pcsOpen _ _ hA 28 adm28) hrest))))))))).trans (le_of_eq ?_)
  simp only [deployedBound5, bindTerm, add_assoc]
  rfl

end SoundPcs5
