-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from this repository's `formal/EndToEnd/Soundness/PcsFinal.lean` (`hcmpK`, `ksBound`,
-- `knowledgeSoundness_of`) to v5c (`formal/SoundPcs5`).
import Soundness5.Game
import Soundness5.Verifier
import Soundness5.DExp
import Soundness5.Setup
import Soundness5.VHCost
import Soundness5.VHDuplex
import SoundPcs5.Final5

/-!
# v5c's knowledge soundness, for any index and claims match

**`Soundness5.knowledgeSoundness5_of`**: for an index `I` of `Kc5Deployed.deployedParams5` whose rounds are sound
(`ComposePcs5.RoundsSound5 (pcsWire5 I)`) at round error at most `2^-164`, a match `M` of the claims with `Kc5`'s
verifier at the index table `wcol5` (`SoundPcs5.ClaimsMatch5`), and `M.readW`'s satisfied tables spelling secrets
(`StackRel5`), v5c's extractor and experiment have error at most `ksBound5 Q`:

1. the experiment breaks only where the transfer game's event holds (`prEvent_soundness5_le`, `Game.lean`);
2. the game moves to mumbai's two-oracle model, against one deterministic adversary `A'` of at most
   `2^20 + 24 + Q` queries, less `(setupPermCalls5 + Q + verifierPermCalls5)² / 2^508` (`rpm_le_romG`);
3. there it is bounded by `SoundPcs5`'s deployed run of the converted adversary (`le_dExp5`): outcome by outcome,
   the verifier is the deployed run's chain and three openings (`verifyWithH5_eq_contD5`) or rejects
   (`verifyWithH5_reject`), and `SoundPcs5`'s extractor list holds a witness only where the extraction succeeds
   (`extracts_of_mem5`) (`hcmpK5`);
4. the deployed run breaks with probability at most `SoundPcs5.deployedBound5`
   (`knowledgeSoundness_deployed_pcs5_of` at `wcol5`, whose setup is the Statement's: `setupPcs_eq5`).
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open OracleSpec OracleComp NNReal
open scoped ENNReal

namespace Soundness5

-- `SoundPcs5`'s instances (`LeanDa`'s `Fintype K`, imported here, is another).
attribute [local instance 2000] LeanVM.Parameters.instFintypeK

open QuotientRpm QuotientSecurity Compose ComposePcs ComposePcs5 LeanVM LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile WhirBridge.Pcs SoundPcs SoundPcs5 PcsKS
open PcsKS5

/-- The setup's commitment as `SoundPcs` reads it: its root's bytes and its out-of-domain answer. -/
def phiS5 (x : LeanVM.Prover.Tree × PcsQuotient.Commitment) : QuotientRpm.Bytes32 × E := (toB x.2.root, x.2.ood)

theorem run'_map5 {α β : Type} (f : α → β) (X : OracleComp KeccakCalls α) (c : KeccakCalls.QueryCache) :
    (simulateQ randomOracle (f <$> X)).run' c = f <$> (simulateQ randomOracle X).run' c := by
  rw [simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map, Functor.map_map, Functor.map_map]

theorem support_contD5 {K : Type} [Field K] [DecidableEq K] [Algebra K E] {P : V5zCore.Kc5.Params K}
    (W : Wire5 P E) (O : OpenSpec) (po : RootProof5 E × Rest) (tA : Transcript) {z : S05 × Bool}
    (hz : z ∈ support (contD5 W O po tA)) : z.1.π = po.1 ∧ z.1.tA = tA := by
  unfold contD5 at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ch, -, hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨ok, -, rfl⟩ := hz
  exact ⟨rfl, rfl⟩

/-- **`BreaksD5` on the protocol state and the verdict.** -/
def BkD5 {K : Type} [Field K] [DecidableEq K] [Algebra K E] {P : V5zCore.Kc5.Params K} (W : Wire5 P E)
    (cW : TableCode (Kc5.Msg₁ P)) (z : S05 × Bool) : Prop :=
  z.2 = true ∧ ∀ g ∈ adversaryExtractor5 cW z.1.tA z.1.π, ¬ P.Sat (W.decode z.1.π.stmt) (Kc5.cells P g.1)

variable (I : Kc5.Index Kc5Deployed.deployedParams5) (readW : Column 26 → Kc5.Msg₁ Kc5Deployed.deployedParams5)
  (hrel : StackRel5 Kc5Deployed.deployedParams5 readW)

include hrel in
/-- **The comparison, outcome by outcome**: from any cache and any transcript of it, v5c's verifier's event is at
most as likely as `BreaksD5`'s after the chain and the three openings on the converted proof. -/
theorem hcmpK5 (x : LeanVM.Prover.Tree × PcsQuotient.Commitment) (a : PcsQuotient.Statement × PcsQuotient5.Proof5)
    (c : KeccakCalls.QueryCache) (tA : Transcript) (_ : Consistent tA c) :
    Pr{let v ← (simulateQ randomOracle (verV5 x a)).run' c}[EvK5 x a v tA] ≤
      Pr{let z ← (simulateQ randomOracle (contD5 (pcsWire5 I) pcsOpen (setc5 (phiS5 x) (conv5 a)) tA)).run' c}[
        BkD5 (pcsWire5 I) (colCode 26 adm26 readW) z] := by
  by_cases hr : RootsOK5 a.2.reduction
  · obtain ⟨hW, hT⟩ := hr
    obtain ⟨rW, hW'⟩ := Option.isSome_iff_exists.mp hW
    obtain ⟨rT, hT'⟩ := Option.isSome_iff_exists.mp hT
    have hv : verV5 x a = Prod.snd <$> contD5 (pcsWire5 I) pcsOpen
        (rootProofOf5 x.2 a.1 a.2.reduction, restOf5 a.2) tA :=
      verifyWithH5_eq_contD5 I x.2 a.1 a.2 rW rT hW' hT' tA
    rw [hv, run'_map5, prEvent_map]
    show _ ≤ Pr{let z ← (simulateQ randomOracle (contD5 (pcsWire5 I) pcsOpen
      (rootProofOf5 x.2 a.1 a.2.reduction, restOf5 a.2) tA)).run' c}[BkD5 (pcsWire5 I) (colCode 26 adm26 readW) z]
    refine prEvent_mono_of_support _ _ _ fun z hz hev => ?_
    obtain ⟨hπ, htA⟩ := support_contD5 _ _ _ _ (support_simulateQ_run'_subset _ _ _ hz)
    refine ⟨hev.1, fun g hg hs => hev.2 ?_⟩
    rw [htA, hπ] at hg
    rw [hπ] at hs
    have hrW : (rootProofOf5 x.2 a.1 a.2.reduction).rW = toB rW := by
      simp [rootProofOf5, hW']
    unfold adversaryExtractor5 at hg
    rw [hrW] at hg
    have hs' : Kc5Deployed.deployedParams5.Sat (Kc5Deployed.stmtOf a.1) (Kc5.cells _ g.1) := by
      have e : (pcsWire5 I).decode (rootProofOf5 x.2 a.1 a.2.reduction).stmt = Kc5Deployed.stmtOf a.1 := by
        show Kc5Deployed.stmtOf (SoundPcs.stmtOf (a.1.y ++ a.1.root)) = _
        rw [PcsKS.stmtOf_bytes]
      rw [← e]
      exact hs
    exact extracts_of_mem5 readW hrel a tA rW hW' g hg hs'
  · have h0 : Pr{let v ← (simulateQ randomOracle (verV5 x a)).run' c}[EvK5 x a v tA] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun v hv hev => by
        have := verifyWithH5_reject x.2 a.1 a.2 hr v (support_simulateQ_run'_subset _ _ _ hv)
        rw [this] at hev
        exact Bool.false_ne_true hev.1
    rw [h0]
    exact bot_le

/-- The setup's Keccak-256 queries: the tree's `2^20` and the out-of-domain point's `24`. -/
def setupQueries5 : ℕ := 2 ^ 20 + 24

/-- The setup's calls of `π` (`comCost 24`: `5 · 2^19` for the tree, `24` for the point). -/
def setupPermCalls5 : ℕ := VH.Cost.comCost 24

/-- **v5c's knowledge-soundness error** for an adversary of `Q` calls of `π`, `π⁻¹`: `SoundPcs5`'s bound for the
transfer's deterministic adversary (`2^20 + 24 + Q` queries: it recomputes the public setup), and the transfer's
term. -/
noncomputable def ksBound5 (Q : ℕ) : ℝ≥0∞ :=
  deployedBound5 (setupQueries5 + Q) +
    ((setupPermCalls5 + Q + PcsKS5.VH.verifierPermCalls5 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 508

/-- **v5c's knowledge soundness in the random-permutation model, for any index and claims match.** -/
theorem knowledgeSoundness5_of (hR : RoundsSound5 (pcsWire5 I))
    (hre : Kc5.roundError Kc5Deployed.deployedParams5 E ≤ ((1 / 2 ^ 164 : ℝ≥0) : ℝ≥0∞))
    (M : ClaimsMatch5 (pcsWire5 I) wcol5) (hrel : StackRel5 Kc5Deployed.deployedParams5 M.readW) :
    PcsQuotient5.KnowledgeSoundness5 ksBound5 := by
  intro A Q hQ
  have hSQ : IsTotalQueryBound setupS5 setupQueries5 := by
    have h := setupPcs_queryBound wcol5
    rw [setupPcs_eq5] at h
    exact (isQueryBound_map_iff _ _ _ _ _).mp h
  have hSπ : Common.QueryCostAtMost setupS5 LeanVM.Rpm.hashBlocks setupPermCalls5 :=
    PcsKS5.VH.qc_setupWithH5
  obtain ⟨A', hA', hle⟩ := rpm_le_romG EvK5 lookInv_EvK5 setupS5 PcsKS5.VH.hOnly_setupWithH5
    setupQueries5 setupPermCalls5 hSQ hSπ (advS5 A) Q (fun s => hQ s.2) verV5
    (fun s a => (LeanVM.Rpm.duplexVm_iff_duplexP _ _).mpr
      (PcsKS5.VH.disc_verifyWithH5 22 s.2 a.1 a.2 []))
    PcsKS5.VH.verifierPermCalls5 (fun s a => PcsKS5.VH.cost_verifyWithH5 22 s.2 a.1 a.2)
  refine (prEvent_soundness5_le A).trans (hle.trans (add_le_add ?_ le_rfl))
  refine (le_dExp5 (pcsWire5 I) pcsOpen (BkD5 (pcsWire5 I) M.cW) setupS5 phiS5 wcol5 setupPcs_eq5 conv5 A' verV5
    EvK5 (hcmpK5 I M.readW hrel)).trans ?_
  have hks := knowledgeSoundness_deployed_pcs5_of (pcsWire5 I) hR hre wcol5 M (fun _ => conv5 <$> A')
    (setupQueries5 + Q) (fun _ => (isQueryBound_map_iff _ _ _ _ _).mpr hA')
  exact hks

end Soundness5

/-- info: 'Soundness5.knowledgeSoundness5_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Soundness5.knowledgeSoundness5_of
