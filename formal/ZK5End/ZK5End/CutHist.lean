-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): WP-H's history sets (`formal/MerkleHide`'s `HistFamily`) for a frozen table
-- game, from classes on the reachable masks (after `PlainZkTable.histOfClasses`, `PrefixView.histAt_freeze`,
-- `PrefixHist.lean`).
import ZK5End.CutGame

/-!
# History sets of a frozen game from classes on the reachable masks (`FreezeView`)

`PlainZkTable`'s prefix views ask every class of every good state to be unpredictable. A **`FreezeView`** of a
table game `Γ` at the data `D` asks it only of the classes of the masks that **reach** the state (`Reach`, a function
of the class): at a state where the honest opening has output, the masks whose opening is still running form their
own classes, and their leaves need not be hidden there. The fields: classes `κ` with the prefix congruence (`cong`),
the reachable masks (`Reach`, kept by a mask's own step, a union of classes), good states kept by every step but the
bad ones, unpredictability `pU` on the reachable classes of the good states, and the revealed rows shown by the
answers of the steps that are not bad.

**`FreezeView.histAt`**: the frozen game `Γ.freeze bad` has WP-H's history sets at `pU` (`Game.HistAt`), the start
state's set the whole mask space.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open V5zCore V5zCore.PlainZkTable
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.CutHist

noncomputable section

variable {L : Layout} (Γ : TGame L) (p : Fin L.dv → E) (D : Fin L.dataDim → K) (μ : (Fin L.maskDim → K) → ℝ≥0∞)
  (pU : ℝ≥0∞)

/-- **A view of a table game for its frozen game's history sets**, at the data `D`, weights `μ`, unpredictability
`pU`. -/
structure FreezeView where
  V : Type
  κ : Γ.DS → (Fin L.maskDim → K) → V
  Reach : Γ.DS → (Fin L.maskDim → K) → Prop
  good : Γ.DS → Prop
  bad : Γ.DS → Γ.DQ → Prop
  good₀ : good Γ.d₀
  reach₀ : ∀ ω, Reach Γ.d₀ ω
  revealed₀ : Γ.revealed p Γ.d₀ = ∅
  good_step : ∀ ω ds d, good ds → Reach ds ω → ¬ bad ds d → good (Γ.step p (L.table D ω) ds d).2
  reach_step : ∀ ω ds d, Reach ds ω → Reach (Γ.step p (L.table D ω) ds d).2 ω
  reach_κ : ∀ ds ω ω', κ ds ω' = κ ds ω → Reach ds ω → Reach ds ω'
  cong : ∀ ω ω' ds d, κ (Γ.step p (L.table D ω) ds d).2 ω' = κ (Γ.step p (L.table D ω) ds d).2 ω →
    κ ds ω' = κ ds ω ∧ Γ.step p (L.table D ω') ds d = Γ.step p (L.table D ω) ds d
  rows : ∀ ω ω' ds d, ¬ bad ds d → Γ.step p (L.table D ω') ds d = Γ.step p (L.table D ω) ds d →
    ∀ i ∈ Γ.revealed p (Γ.step p (L.table D ω) ds d).2, i ∉ Γ.revealed p ds → rowOf L D ω' i = rowOf L D ω i
  mono : ∀ ω ds d, Γ.revealed p ds ⊆ Γ.revealed p (Γ.step p (L.table D ω) ds d).2
  unpred : ∀ ds, good ds → ∀ i ∉ Γ.revealed p ds, ∀ ω₀, Reach ds ω₀ → ∀ x : KeccakState,
    (letI := Classical.decEq V; letI := Classical.decEq KeccakState
     ∑ ω with κ ds ω = κ ds ω₀ ∧ keccakChain.start (rowOf L D ω i) = x, μ ω) ≤
      pU * (letI := Classical.decEq V; ∑ ω with κ ds ω = κ ds ω₀, μ ω)

namespace FreezeView

variable {Γ p D μ pU} (F : FreezeView Γ p D μ pU)

/-- The frozen game. -/
abbrev Γf : TGame L := Γ.freeze fun _ ↦ F.bad

theorem step_none_bad (t : Table L.n) (ds : Γ.DS) (d : Γ.DQ) (hb : F.bad ds d) :
    F.Γf.step p t (ds, none) d = ((Γ.step p 0 ds d).1, ((Γ.step p 0 ds d).2, some ds)) := by
  simp [Γf, TGame.freeze, hb]

theorem step_none_good (t : Table L.n) (ds : Γ.DS) (d : Γ.DQ) (hb : ¬ F.bad ds d) :
    F.Γf.step p t (ds, none) d = ((Γ.step p t ds d).1, ((Γ.step p t ds d).2, none)) := by
  simp [Γf, TGame.freeze, hb]

theorem step_some (t : Table L.n) (ds df : Γ.DS) (d : Γ.DQ) :
    F.Γf.step p t (ds, some df) d = ((Γ.step p 0 ds d).1, ((Γ.step p 0 ds d).2, some df)) := by
  simp [Γf, TGame.freeze]

theorem revealedF (s : Γ.DS × Option Γ.DS) : F.Γf.revealed p s = Γ.revealed p (TGame.frozenAt s) := by
  rcases s with ⟨ds, _ | df⟩ <;> rfl

theorem revealedG (s : Γ.DS × Option Γ.DS) :
    (F.Γf.toGame.setup D p).data.revealed s = Γ.revealed p (TGame.frozenAt s) := F.revealedF s

theorem frozenAt_none (x : Γ.DS) : TGame.frozenAt ((x, none) : Γ.DS × Option Γ.DS) = x := rfl

theorem frozenAt_some (x y : Γ.DS) : TGame.frozenAt ((x, some y) : Γ.DS × Option Γ.DS) = y := rfl

theorem stepG_none_bad (ω : Fin L.maskDim → K) (ds : Γ.DS) (d : Γ.DQ) (hb : F.bad ds d) :
    (F.Γf.toGame.setup D p).data.step ω (ds, none) d = ((Γ.step p 0 ds d).1, ((Γ.step p 0 ds d).2, some ds)) :=
  F.step_none_bad (L.table D ω) ds d hb

theorem stepG_none_good (ω : Fin L.maskDim → K) (ds : Γ.DS) (d : Γ.DQ) (hb : ¬ F.bad ds d) :
    (F.Γf.toGame.setup D p).data.step ω (ds, none) d =
      ((Γ.step p (L.table D ω) ds d).1, ((Γ.step p (L.table D ω) ds d).2, none)) :=
  F.step_none_good (L.table D ω) ds d hb

theorem stepG_some (ω : Fin L.maskDim → K) (ds df : Γ.DS) (d : Γ.DQ) :
    (F.Γf.toGame.setup D p).data.step ω (ds, some df) d = ((Γ.step p 0 ds d).1, ((Γ.step p 0 ds d).2, some df)) :=
  F.step_some (L.table D ω) ds df d

/-- **The history sets**: at a good state, reachable masks closed under the classes, the revealed rows constant. -/
def Hist (H : Finset (Fin L.maskDim → K)) (s : Γ.DS × Option Γ.DS) : Prop :=
  F.good (TGame.frozenAt s) ∧ (∀ ω ∈ H, F.Reach (TGame.frozenAt s) ω) ∧
    (∀ ω ∈ H, ∀ ω', F.κ (TGame.frozenAt s) ω' = F.κ (TGame.frozenAt s) ω → ω' ∈ H) ∧
    ∀ i ∈ Γ.revealed p (TGame.frozenAt s), ∀ ω ∈ H, ∀ ω' ∈ H, rowOf L D ω i = rowOf L D ω' i

/-- **The frozen game's history sets.** -/
def histFamily [DecidableEq F.Γf.toGame.DS] [DecidableEq F.Γf.toGame.DA] [DecidableEq KeccakState] :
    HistFamily (F.Γf.toGame.setup D p) μ pU where
  Hist := F.Hist
  step := by
    classical
    rintro H ⟨ds, _ | df⟩ hH d ω hω
    · by_cases hb : F.bad ds d
      · have hfil : H.filter (fun ω' ↦ (F.Γf.toGame.setup D p).data.step ω' (ds, none) d =
            (F.Γf.toGame.setup D p).data.step ω (ds, none) d) = H := by
          ext ω'
          rw [Finset.mem_filter, F.stepG_none_bad ω' ds d hb, F.stepG_none_bad ω ds d hb]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
        rw [hfil, F.stepG_none_bad ω ds d hb]
        exact hH
      · have e' : ∀ ω', (F.Γf.toGame.setup D p).data.step ω' (ds, none) d =
            (F.Γf.toGame.setup D p).data.step ω (ds, none) d ↔
              Γ.step p (L.table D ω') ds d = Γ.step p (L.table D ω) ds d := by
          intro ω'
          rw [F.stepG_none_good ω' ds d hb, F.stepG_none_good ω ds d hb]
          constructor
          · intro h
            have h1 := congrArg Prod.fst h
            have h2 := congrArg (fun z ↦ z.2.1) h
            exact Prod.ext h1 h2
          · intro h
            rw [h]
        obtain ⟨h1, h2, h3, h4⟩ := hH
        rw [frozenAt_none] at h1 h2 h3 h4
        have hfil : H.filter (fun ω' ↦ (F.Γf.toGame.setup D p).data.step ω' (ds, none) d =
            (F.Γf.toGame.setup D p).data.step ω (ds, none) d) =
            H.filter (fun ω' ↦ Γ.step p (L.table D ω') ds d = Γ.step p (L.table D ω) ds d) := by
          ext ω'
          simp only [Finset.mem_filter, e']
        rw [hfil, F.stepG_none_good ω ds d hb]
        refine ⟨F.good_step ω ds d h1 (h2 ω hω) hb, fun ω' hω' ↦ ?_, fun ω₁ hω₁ ω₂ he ↦ ?_,
          fun i hi ω₁ hω₁ ω₂ hω₂ ↦ ?_⟩
        · rw [Finset.mem_filter] at hω'
          rw [frozenAt_none, ← hω'.2]
          exact F.reach_step ω' ds d (h2 ω' hω'.1)
        · rw [Finset.mem_filter] at hω₁ ⊢
          rw [frozenAt_none, ← hω₁.2] at he
          obtain ⟨hk, hs⟩ := F.cong ω₁ ω₂ ds d he
          exact ⟨h3 ω₁ hω₁.1 ω₂ hk, hs.trans hω₁.2⟩
        · rw [Finset.mem_filter] at hω₁ hω₂
          rw [frozenAt_none] at hi
          by_cases hi' : i ∈ Γ.revealed p ds
          · exact h4 i hi' ω₁ hω₁.1 ω₂ hω₂.1
          · rw [F.rows ω ω₁ ds d hb hω₁.2 i hi hi', F.rows ω ω₂ ds d hb hω₂.2 i hi hi']
    · have hfil : H.filter (fun ω' ↦ (F.Γf.toGame.setup D p).data.step ω' (ds, some df) d =
          (F.Γf.toGame.setup D p).data.step ω (ds, some df) d) = H := by
        ext ω'
        rw [Finset.mem_filter, F.stepG_some ω' ds df d, F.stepG_some ω ds df d]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
      rw [hfil, F.stepG_some ω ds df d]
      exact hH
  rows := fun H s h i hi ↦ h.2.2.2 i ((F.revealedG s) ▸ hi)
  mono := by
    rintro ω ⟨ds, _ | df⟩ d
    · by_cases hb : F.bad ds d
      · rw [F.stepG_none_bad ω ds d hb, F.revealedG, F.revealedG]
        exact le_rfl
      · rw [F.stepG_none_good ω ds d hb, F.revealedG, F.revealedG]
        exact F.mono ω ds d
    · rw [F.stepG_some ω ds df d, F.revealedG, F.revealedG]
      exact le_rfl
  unpred := by
    classical
    rintro H s ⟨h1, h2, h3, -⟩ i hi x
    have hi' : i ∉ Γ.revealed p (TGame.frozenAt s) := (F.revealedG s) ▸ hi
    change ∑ ω ∈ H with keccakChain.start (rowOf L D ω i) = x, μ ω ≤ pU * ∑ ω ∈ H, μ ω
    have hH := V5zCore.PlainZkTable.sum_closed_fiber (F.κ (TGame.frozenAt s)) H h3
      (fun ω ↦ keccakChain.start (rowOf L D ω i) = x) μ
    have hH' := V5zCore.PlainZkTable.sum_closed_fiber (F.κ (TGame.frozenAt s)) H h3 (fun _ ↦ True) μ
    simp only [Finset.filter_true, and_true] at hH'
    rw [hH, hH', Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    obtain ⟨ω₀, hω₀, rfl⟩ := Finset.mem_image.1 hv
    have := F.unpred _ h1 i hi' ω₀ (h2 ω₀ hω₀) x
    convert this using 2
    ext ω
    simp only [Finset.mem_filter]

theorem hist_full (H : Finset (Fin L.maskDim → K)) (hH : ∀ ω, ω ∈ H) : F.Hist H (Γ.d₀, none) := by
  refine ⟨F.good₀, fun ω _ ↦ F.reach₀ ω, fun _ _ ω' _ ↦ hH ω', fun i hi ↦ ?_⟩
  rw [frozenAt_none, F.revealed₀] at hi
  exact absurd hi (Finset.notMem_empty i)

/-- **The frozen game's history sets at `pU`**, the start state's set the whole mask space. -/
theorem histAt [SampleableType (Fin L.maskDim → K)]
    (hμ : μ = fun ω ↦ Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω]) :
    F.Γf.toGame.HistAt ($ᵗ (Fin L.maskDim → K)) pU D p := by
  subst hμ
  let _ := F.Γf.toGame.decDS
  let _ := F.Γf.toGame.decDA
  refine ⟨FreezeView.histFamily F, ?_⟩
  apply F.hist_full
  intro ω
  simp

end FreezeView

end

end V5z.CutHist
