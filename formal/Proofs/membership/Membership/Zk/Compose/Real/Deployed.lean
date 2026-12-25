-- New here: the deployed prover's step split into a coupling at every fixed permutation and its bad runs.
module

public import Membership.Zk.Compose.Real.Cost
public import Membership.Zk.Compose.Coupling.Deployed

/-!
# The deployed prover's step: a coupling and its bad runs

The deployed prover (`proveCellsH`) and `hybW1`'s masked prover (`maskedProverWith`) make the same proof except on
runs where the deployed one meets a degenerate challenge. `proveCellsHF` is the deployed prover that also reports
those runs (`true`):

* `W`'s or `T`'s commitment has an out-of-domain point with a coordinate in `K` (the masked prover refuses that
  attempt and draws new masks);
* `W`'s or `T`'s opening is made and its point does not hide the data (`wHides`), or the verifier's run on it gives no
  fold values or a fold challenge of level `0` in `K` (the stopped opening gives none there);
* `T`'s data is degenerate (`tableData` none: the masked prover commits `T` all the same), or a commitment is not
  made.

With `deployedGameF` the deployed game reporting them:

* **`DeployedCoupled`**: at every fixed permutation, the deployed game is the reporting one's first output in law,
  and the reporting game and the masked game (`maskedGame`) are coupled with the same bit off the reported runs;
* **`DeployedBad`**: the reported runs have probability at most `gapError N` in the random-permutation model;
* **`deployedClose_of`**: `DeployedClose` from them (eager sampling of the permutation,
  `Common.prEvent_runWithRandomPermutation_eq_avg`, and the coupling's bounds, `prEvent_le_of_relTriple`);
  **`realClosePre_of_parts`**: `RealClosePre` from them.
-/

@[expose] public section

-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanVM.Prover (grindTries)
open Membership.Zk.W (wHides)
open scoped ENNReal

section With

variable {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
  (draw : UInt64 → Nat → m (List K))

/-- **A commitment's out-of-domain point has a coordinate in `K`.** -/
def oodBad {shape : LeanPcs.Shape} (committed : Prover.Committed shape) : m Bool := do
  let z ← oodPointWith π shape committed.commitment.root
  return !(z.all fun x ↦ !inK x)

/-- **An opening made where the stopped opening gives none**: its point does not hide the data, or the verifier's
run on it gives no fold values or a fold challenge of level `0` in `K`. -/
def openBad {shape : LeanPcs.Shape} {k : Nat} (committed : Prover.Committed shape) (point : Vector E shape.n)
    (dataPoint : Vector E k) (proof : Spec.Bytes) : m Bool := do
  let folds ← verifyFoldsH H π shape committed.commitment (committed.claimAt point) proof
  return !wHides dataPoint || match folds with
    | none => true
    | some folds => !((folds.take Whir.initialFold).all fun x ↦ !inK x)

/-- **The reporting prover's openings** (`proveCellsHFG`'s last step): `W`'s, the index's and `T`'s at the verifier's
claims, with the transcript into the proof; `true` where `openBad` holds of `W`'s or `T`'s opening. -/
def openingsHFG {nI nW nT : Nat} (indexCommitted : Prover.Committed ⟨nI, Spec.Frame.logInvRate⟩)
    (wCommitted : Prover.Committed ⟨nW, Spec.Frame.logInvRate⟩)
    (tCommitted : Prover.Committed ⟨nT, Spec.Frame.logInvRate⟩) (commitments : Commitments) (claims : Claims)
    (transcript : Spec.Bytes) : m (Option Proof × Bool) := do
  let some wOpening ← LeanPcs.Prover.proveH H π wCommitted (toPoint _ claims.witness.point) grindTries
    | return (none, false)
  let wOpenBad ← openBad H π wCommitted (toPoint _ claims.witness.point) (wPointOf claims.witness.point) wOpening
  (fun r ↦ (r.1, wOpenBad || r.2)) <$> do
  let some iOpening ← LeanPcs.Prover.proveH H π indexCommitted (toPoint _ claims.wiring.point) grindTries
    | return (none, false)
  let some tOpening ← LeanPcs.Prover.proveH H π tCommitted (toPoint _ claims.copy.point) grindTries
    | return (none, false)
  let tOpenBad ← openBad H π tCommitted (toPoint _ claims.copy.point) (tPointOf claims.copy.point) tOpening
  return (some ⟨transcript, (claims.pcsClaims indexCommitted.commitment commitments).zip
    [wOpening, iOpening, tOpening]⟩, tOpenBad)

/-- **The deployed prover reporting its degenerate runs**, its sizes from `mv`, its tables drawn by `wTbl`, `tTbl`
(`proveCellsH` at `mv = index.vars` and the prover's draws, `proveCellsHFAt`):
`true` where `oodBad` or `openBad` holds of `W`'s or `T`'s commitment or opening, or where `T`'s data is degenerate
(`tableData` none) or a commitment is not made. Each report is kept to the end (`fun r ↦ (r.1, b || r.2)`). -/
def proveCellsHFG (wTbl : Array K → m (Array K)) (tTbl : TData → m (Array K)) (mv : Nat) (index : Index)
    (statement : Statement) (cells : Array K) : m (Option Proof × Bool) := do
  let np := 2 ^ (mv - 1)
  let logRows := index.circuit.logRows
  let some indexCommitted ← LeanPcs.Prover.commitH H π ⟨index.vars, Spec.Frame.logInvRate⟩
      (toWords index.vars index.table) | return (none, true)
  let indexCom := indexCommitted.commitment
  let padding := (← draw Spec.Chacha.streamPadding (3 * (2 ^ logRows - index.circuit.usedRows))).toArray
  let (u, v) := columnsOf index cells padding
  let (uC, vC) := (coefficients (mv - 1) 0 u, coefficients (mv - 1) 0 v)
  let wWords ← wTbl (uC ++ vC)
  let some wCommitted ← LeanPcs.Prover.commitH H π ⟨mv + 2, Spec.Frame.logInvRate⟩ (toWords (mv + 2) wWords)
    | return (none, true)
  let wBad ← oodBad π wCommitted
  (fun r ↦ (r.1, wBad || r.2)) <$> do
  let wRoot := LeanPcs.digestBytes wCommitted.commitment.root
  let wOod := wCommitted.commitment.oodValue
  let chain ← Chain.initWith π (label indexCom statement)
  let (alpha, chain) ← (chain.absorbAll [(rootHalves wRoot).1, (rootHalves wRoot).2, wOod]).sampleWith π
  let hC := hCoefficients index u v alpha
  let (qC, ddC) := quotientCoefficients index statement.words uC vC hC alpha
  let some data := tableData np qC ddC hC (index.sigmaU.getD (np - 1) 0 * index.sigmaV.getD (np - 1) 0)
    | return (none, true)
  let tWords ← tTbl data
  let some tCommitted ← LeanPcs.Prover.commitH H π ⟨mv + 4, Spec.Frame.logInvRate⟩ (toWords (mv + 4) tWords)
    | return (none, true)
  let tBad ← oodBad π tCommitted
  (fun r ↦ (r.1, tBad || r.2)) <$> do
  let tRoot := LeanPcs.digestBytes tCommitted.commitment.root
  let tOod := tCommitted.commitment.oodValue
  let (s, _) ← (chain.absorbAll [(rootHalves tRoot).1, (rootHalves tRoot).2, tOod]).sampleWith π
  let revealed := revealedAt index uC vC s
  let stream := [(rootHalves wRoot).1, (rootHalves wRoot).2, wOod, (rootHalves tRoot).1, (rootHalves tRoot).2,
    tOod] ++ revealed
  let some (commitments, claims) ← verifyWith π indexCom statement stream logRows | return (none, false)
  openingsHFG H π indexCommitted wCommitted tCommitted commitments claims
    (wRoot ++ tRoot ++ ([wOod, tOod] ++ revealed).flatMap elementBytes)

/-- **The deployed prover's tables**: `W`'s, `wTable` of the data and of its mask runs drawn (`wMasksWith`). -/
def deployedWTbl (mv : Nat) (data : Array K) : m (Array K) :=
  (fun mk : Array (Array K) × Array (Array K) ↦ wTable (mv + 2) data (mk.1.getD · #[]) (mk.2.getD · #[])) <$>
    wMasksWith draw (mv + 2)

/-- `T`'s, `tTable` of the data and of its mask chunks drawn (`tMasksWith`). -/
def deployedTTbl (mv : Nat) (data : TData) : m (Array K) :=
  (fun tMasks : Array (Array K) ↦
    tTable mv data fun lane c ↦ tMasks.getD (lane * (2 ^ kernelBits mv / maskChunk mv) + c) #[]) <$>
    tMasksWith draw mv

/-- **The deployed prover reporting its degenerate runs**, its sizes from `mv`, its masks drawn as the prover does. -/
def proveCellsHFAt (mv : Nat) (index : Index) (statement : Statement) (cells : Array K) : m (Option Proof × Bool) :=
  proveCellsHFG H π draw (deployedWTbl draw mv) (deployedTTbl draw mv) mv index statement cells

/-- **The deployed prover reporting its degenerate runs** (`proveCellsHFAt` at `index.vars`). -/
def proveCellsHF (index : Index) (statement : Statement) (cells : Array K) : m (Option Proof × Bool) :=
  proveCellsHFAt H π draw index.vars index statement cells

end With

/-- **The deployed prover reporting its degenerate runs**, in the random-permutation model. -/
def deployedF (statement : Statement) (witness : Witness) : Rpm.Comp (Option Proof × Bool) :=
  proveCellsHF (LeanPcs.shake256_320With Rpm.queryPermutation) Rpm.queryPermutation Security.Membership.uniformDraw
    deployedIndex statement (cells deployedIndex.circuit witness)

section Games

variable {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness))
  (dec : γ → Option Proof → Rpm.Comp Bool)

/-- **The deployed game reporting the degenerate runs**: its bit, and whether the run is reported. -/
def deployedGameF : Rpm.Comp (Bool × Bool) :=
  pre >>= fun c ↦ match sel c with
    | none => pure (false, false)
    | some (st, w) => deployedF st w >>= fun pb ↦ (fun b ↦ (b, pb.2)) <$> dec c pb.1

end Games

/-- A game of the model at a permutation fixed from the start. -/
noncomputable def atPerm {α : Type} (σ : Equiv.Perm KeccakState) (game : Rpm.Comp α) : ProbComp α :=
  simulateQ (Common.fixedPermutationOracles σ) (Rpm.toOracleComp game)

/-- **The deployed prover's coupling**: at every permutation fixed from the start, the deployed game outputs `true`
with the probability its reporting form does, and the reporting form and the masked game are coupled with the same
bit off the reported runs. -/
def DeployedCoupled : Prop :=
  ∀ {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) (dec : γ → Option Proof → Rpm.Comp Bool)
    (σ : Equiv.Perm KeccakState),
    Pr{let z ← atPerm σ (deployedGameF pre sel dec)}[z.1 = true] =
        Pr{let b ← atPerm σ (deployedGame pre sel dec)}[b = true] ∧
      RelTriple (atPerm σ (deployedGameF pre sel dec)) (atPerm σ (maskedGame pre sel dec))
        fun z b ↦ z.2 = true ∨ z.1 = b

/-- **The deployed prover's bad runs are rare**: for a first phase and a decision of at most `N` calls, and statements
well-formed, the reported runs have probability at most `gapError N`. -/
def DeployedBad : Prop :=
  ∀ {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) (dec : γ → Option Proof → Rpm.Comp Bool)
    (N : Nat),
    pre.QueryCostWithin Rpm.permutationCallCost N
        (fun c rest ↦ ∀ proof, (dec c proof).QueryCostAtMost Rpm.permutationCallCost rest) →
      (∀ c st w, sel c = some (st, w) → st.wellFormed = true) →
      Rpm.Pr (Rpm.run (deployedGameF pre sel dec)) (fun z ↦ z.2 = true) ≤ gapError N

/-- The probability of an event of a game of the model is the mean over the fixed permutations. -/
theorem Pr_run_eq_avg {α : Type} (game : Rpm.Comp α) (p : α → Prop) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run game) p) =
      (∑ σ : Equiv.Perm KeccakState, Pr{let a ← atPerm σ game}[p a]) /
        (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞) := by
  rw [Rpm.Pr_run, Common.prEvent_runWithRandomPermutation_eq_avg]
  rfl

/-- Means over the fixed permutations keep a bound by a sum. -/
theorem avg_le_add {f g h : Equiv.Perm KeccakState → ℝ≥0∞} (hle : ∀ σ, f σ ≤ g σ + h σ) :
    (∑ σ, f σ) / (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞) ≤
      (∑ σ, g σ) / (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞) +
        (∑ σ, h σ) / (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞) := by
  rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun σ _ ↦ hle σ) _

/-- **The deployed prover's step from its coupling and its bad runs.** -/
theorem deployedClose_of (hc : DeployedCoupled) (hb : DeployedBad) : DeployedClose := by
  intro γ pre sel dec N hN hst
  set DF := deployedGameF pre sel dec
  set D := deployedGame pre sel dec
  set M := maskedGame pre sel dec
  have h1 : ∀ σ, Pr{let b ← atPerm σ D}[b = true] ≤
      Pr{let b ← atPerm σ M}[b = true] + Pr{let z ← atPerm σ DF}[z.2 = true] := fun σ ↦ by
    obtain ⟨he, hr⟩ := hc pre sel dec σ
    rw [← he]
    calc Pr{let z ← atPerm σ DF}[z.1 = true]
        ≤ Pr{let z ← atPerm σ DF}[(z.1 = true ∧ z.2 = false) ∨ z.2 = true] :=
          prEvent_mono _ _ _ fun z hz ↦ by
            obtain ⟨a, c⟩ := z
            cases c <;> simp_all
      _ ≤ Pr{let z ← atPerm σ DF}[z.1 = true ∧ z.2 = false] + Pr{let z ← atPerm σ DF}[z.2 = true] :=
          prEvent_or_le _ _ _
      _ ≤ _ := by
          gcongr
          exact prEvent_le_of_relTriple hr fun z b h hz ↦ by
            rcases h with h | h
            · simp_all
            · rw [← h]; exact hz.1
  have h2 : ∀ σ, Pr{let b ← atPerm σ M}[b = true] ≤
      Pr{let b ← atPerm σ D}[b = true] + Pr{let z ← atPerm σ DF}[z.2 = true] := fun σ ↦ by
    obtain ⟨he, hr⟩ := hc pre sel dec σ
    rw [← he]
    calc Pr{let b ← atPerm σ M}[b = true]
        ≤ Pr{let z ← atPerm σ DF}[z.1 = true ∨ z.2 = true] :=
          prEvent_le_of_relTriple (relTriple_symm hr) fun b z h hb ↦ by
            rcases h with h | h
            · exact Or.inr h
            · exact Or.inl (h ▸ hb)
      _ ≤ _ := prEvent_or_le _ _ _
  have hD := Pr_run_eq_avg D (· = true)
  have hM := Pr_run_eq_avg M (· = true)
  have hF := Pr_run_eq_avg DF (fun z ↦ z.2 = true)
  have hbad := hb pre sel dec N hN hst
  have hd0 := Rpm.Pr_nonneg (Rpm.run D) (· = true)
  have hm0 := Rpm.Pr_nonneg (Rpm.run M) (· = true)
  have hf0 := Rpm.Pr_nonneg (Rpm.run DF) (fun z ↦ z.2 = true)
  have e1 : ENNReal.ofReal (Rpm.Pr (Rpm.run D) (· = true) : ℝ) ≤
      ENNReal.ofReal ((Rpm.Pr (Rpm.run M) (· = true) + Rpm.Pr (Rpm.run DF) (fun z ↦ z.2 = true) : Rat) : ℝ) := by
    rw [← ofReal_add_rat hm0 hf0, hD, hM, hF]
    exact avg_le_add h1
  have e2 : ENNReal.ofReal (Rpm.Pr (Rpm.run M) (· = true) : ℝ) ≤
      ENNReal.ofReal ((Rpm.Pr (Rpm.run D) (· = true) + Rpm.Pr (Rpm.run DF) (fun z ↦ z.2 = true) : Rat) : ℝ) := by
    rw [← ofReal_add_rat hd0 hf0, hD, hM, hF]
    exact avg_le_add h2
  have r1 := (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast add_nonneg hm0 hf0)).1 e1
  have r2 := (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast add_nonneg hd0 hf0)).1 e2
  have r1' : Rpm.Pr (Rpm.run D) (· = true) ≤ Rpm.Pr (Rpm.run M) (· = true) +
      Rpm.Pr (Rpm.run DF) (fun z ↦ z.2 = true) := by exact_mod_cast r1
  have r2' : Rpm.Pr (Rpm.run M) (· = true) ≤ Rpm.Pr (Rpm.run D) (· = true) +
      Rpm.Pr (Rpm.run DF) (fun z ↦ z.2 = true) := by exact_mod_cast r2
  constructor <;> linarith

/-- **The first step, from the deployed prover's coupling and its bad runs**: `RealClosePre`. -/
theorem realClosePre_of_parts (hc : DeployedCoupled) (hb : DeployedBad) : RealClosePre :=
  realClosePre_of (deployedClose_of hc hb) maskedCost_holds

/-- info: 'Membership.Zk.Compose.realClosePre_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms realClosePre_of_parts

/-- info: 'Membership.Zk.Compose.deployedClose_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deployedClose_of

end Membership.Zk.Compose

end
