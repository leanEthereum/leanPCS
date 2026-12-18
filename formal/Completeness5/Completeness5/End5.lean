-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsEnd.lean` (today's protocol's staged experiment) to v5z's two challenges
-- (`stagedV`); leanerVM (https://github.com/Verified-zkEVM/leanerVM, branch `mumbai`, commit 6175f1a0, MIT OR
-- Apache-2.0): the two calls and their random-permutation model, `rpmError`, the duplex discipline `DuplexVm` and the
-- block cost `hashBlocks`.
import Completeness5.HashLen5
import E2ECompleteness.Transfer
import E2ECompleteness.End

/-!
# `Completeness5`, from the staged two-call experiment

**`completeness5_of_stagedV`**: if v5z's completeness experiment is, in distribution, coins then a two-call
computation of the shape `stagedV` (`StagedV5`, `StagedV5.Holds`), whose degenerate challenges (`α ∈ Aset`, or
`s ∈ S α` with `|S α| ≤ Bnd`) have density at most `εbad`, then `Completeness5 (εbad + 1 / 2^256 + εpow + rpmError N)`:

* `rpmError N = N² / 2^508`: the random permutation is two random oracles to an honest computation of at most `N`
  block calls following the duplex discipline (`rpm_le_rom`);
* `εbad + 1 / 2^256`: the challenges `(α, s)` are degenerate with probability at most `|Aset| / 2^192 + Bnd / 2^192`,
  plus the repeated-input event `s₁ = s₀` (`prEvent_stagedV_le`);
* `εpow`: the honest proof is rejected at non-degenerate challenges (the proofs of work).

**`deployed5`**, **`deployed5_holds`**: the instance of the deployed stages (`stagedRun5`), its hash lengths
discharged (`hashOK_stageA5`, `hashOK_stageB5`).
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.KeccakHash
open PcsQuotient
open E2ECompleteness (ro HashOK)
open scoped ENNReal

set_option autoImplicit false

-- The membership circuit is a closed term of `2^22` rows: never evaluate it.
attribute [local irreducible] PcsQuotient.membershipBuilder

namespace PcsQuotient5

/-- **The experiment's stages**: the coins, and for each draw the honest run as a two-call computation of the shape
`stagedV`, with the draw's degenerate `α` (`Aset`) and `s` (`S α`, at most `Bnd` each). -/
structure StagedV5 where
  Coins : Type
  α : Type
  β : Type
  coins : ProbComp Coins
  A : Coins → OracleComp KeccakCalls (α × Digest × CommitmentScalars)
  B : Coins → α → Digest → OracleComp KeccakCalls (Option (β × CommitmentScalars))
  C : Coins → α → β → Digest → Digest → OracleComp KeccakCalls Bool
  Aset : Coins → Finset E
  S : Coins → E → Finset E
  Bnd : ℕ

/-- The two-call run of a draw. -/
def StagedV5.run (S : StagedV5) (c : S.Coins) : OracleComp KeccakCalls (Bool × (E × Option E)) :=
  stagedV Transcript.challengeOf (S.A c) (S.B c) (S.C c)

/-- **The code-level bridge** of v5z's experiment for `(stmt, w)`. -/
structure StagedV5.Holds (S : StagedV5) (stmt : Statement) (w : Secret) (N : ℕ) (εbad εpow : ℝ≥0∞) : Prop where
  experiment : completenessExperiment5 stmt w =ᵈ
    (S.coins >>= fun c ↦ (fun z ↦ z.1) <$>
      (simulateQ keccakCallsOverRandomPermutation (S.run c)).run' [])
  duplex : ∀ c, DuplexVm (S.run c) []
  cost : ∀ c, Common.QueryCostAtMost (S.run c) hashBlocks N
  hashA : ∀ c, HashOK Good5 (S.A c)
  hashB : ∀ c a s₁, HashOK Good5 (S.B c a s₁)
  bnd : ∀ c a, (S.S c a).card ≤ S.Bnd
  density : ∀ c, ((S.Aset c).card : ℝ≥0∞) / 2 ^ 192 + (S.Bnd : ℝ≥0∞) / 2 ^ 192 ≤ εbad
  rejectGood : ∀ c,
    Pr{let z ← (simulateQ ro (S.run c)).run' ∅}[z.1 = false ∧ ¬ BadV (S.Aset c) (S.S c) z.2] ≤ εpow

theorem prEvent_runV_false_le (S : StagedV5) {stmt : Statement} {w : Secret} {N : ℕ} {εbad εpow : ℝ≥0∞}
    (h : S.Holds stmt w N εbad εpow) (c : S.Coins) :
    Pr{let z ← (simulateQ keccakCallsOverRandomPermutation (S.run c)).run' []}[z.1 = false] ≤
      (εbad + 1 / 2 ^ 256 + εpow) + rpmError N := by
  refine E2ECompleteness.rpm_le_rom (S.run c) (h.duplex c) (h.cost c) (fun z ↦ z.1 = false) ?_
  refine (prEvent_le_prEvent_add_prEvent_and_not _ _
    (fun z : Bool × (E × Option E) ↦ BadV (S.Aset c) (S.S c) z.2)).trans ?_
  refine add_le_add ?_ (h.rejectGood c)
  have hc : Pr{let z ← (simulateQ ro (S.run c)).run' ∅}[BadV (S.Aset c) (S.S c) z.2] =
      Pr{let z ← (simulateQ ro (S.run c)).run ∅}[BadV (S.Aset c) (S.S c) z.1.2] := by
    rw [StateT.run'_eq, prEvent_map]
  rw [hc]
  refine (prEvent_stagedV_le _ E2ECompleteness.challengeOf_regular (S.Aset c) (S.S c) S.Bnd (h.bnd c) _ _ _
    (h.hashA c) (h.hashB c) ∅ fun m hm ↦ absurd rfl hm).trans ?_
  exact add_le_add (h.density c) le_rfl

/-- **v5z's completeness in the random-permutation model, from the staged experiment.** -/
theorem completeness5_of_stagedV {N : ℕ} {εbad εpow : ℝ≥0∞}
    (hS : ∀ stmt w, Relation stmt w → ∃ S : StagedV5, S.Holds stmt w N εbad εpow) :
    Completeness5 (εbad + 1 / 2 ^ 256 + εpow + rpmError N) := by
  intro stmt w hrel
  obtain ⟨S, h⟩ := hS stmt w hrel
  rw [h.experiment.prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun c ↦ ?_
  rw [prEvent_map]
  exact prEvent_runV_false_le S h c

/-! ## The deployed stages -/

/-- **The deployed stages** (`stageA5`, `stageB5`, `stageC5`), for a distribution of the coins and the degenerate
challenges. -/
def deployed5 (stmt : Statement) (w : Secret) (coins : ProbComp V5zCore.Coins5) (Aset : Finset E)
    (S : E → Finset E) (Bnd : ℕ) : StagedV5 where
  Coins := V5zCore.Coins5
  α := AuxA5
  β := AuxB5
  coins := coins
  A := stageA5 stmt w
  B := stageB5 stmt w
  C := stageC5 stmt w
  Aset := fun _ ↦ Aset
  S := fun _ ↦ S
  Bnd := Bnd

theorem deployed5_run (stmt : Statement) (w : Secret) (coins : ProbComp V5zCore.Coins5) (Aset : Finset E)
    (S : E → Finset E) (Bnd : ℕ) (c : V5zCore.Coins5) :
    (deployed5 stmt w coins Aset S Bnd).run c = stagedRun5 stmt w c := rfl

/-- **The deployed stages' bridge**, the hash lengths discharged: the experiment, the duplex discipline, the cost,
the bound on `S`, the density and the rejection off the degenerate challenges, all of `stagedRun5`. -/
theorem deployed5_holds {stmt : Statement} {w : Secret} {coins : ProbComp V5zCore.Coins5} {Aset : Finset E}
    {S : E → Finset E} {Bnd N : ℕ} {εbad εpow : ℝ≥0∞}
    (experiment : completenessExperiment5 stmt w =ᵈ
      (coins >>= fun c ↦ (fun z ↦ z.1) <$>
        (simulateQ keccakCallsOverRandomPermutation (stagedRun5 stmt w c)).run' []))
    (duplex : ∀ c, DuplexVm (stagedRun5 stmt w c) [])
    (cost : ∀ c, Common.QueryCostAtMost (stagedRun5 stmt w c) hashBlocks N)
    (bnd : ∀ a, (S a).card ≤ Bnd)
    (density : (Aset.card : ℝ≥0∞) / 2 ^ 192 + (Bnd : ℝ≥0∞) / 2 ^ 192 ≤ εbad)
    (rejectGood : ∀ c,
      Pr{let z ← (simulateQ ro (stagedRun5 stmt w c)).run' ∅}[z.1 = false ∧ ¬ BadV Aset S z.2] ≤ εpow) :
    (deployed5 stmt w coins Aset S Bnd).Holds stmt w N εbad εpow where
  experiment := experiment
  duplex := duplex
  cost := cost
  hashA := hashOK_stageA5 stmt w
  hashB := hashOK_stageB5 stmt w
  bnd := fun _ ↦ bnd
  density := fun _ ↦ density
  rejectGood := rejectGood

/-- info: 'PcsQuotient5.completeness5_of_stagedV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completeness5_of_stagedV

/-- info: 'PcsQuotient5.deployed5_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deployed5_holds

end PcsQuotient5
