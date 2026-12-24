-- New here: membership's `openingGame_le` with the shape chosen by the run.
module

public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Chain
public import PcsUse.Honest
import Base.Facts

/-!
# An honest opening whose shape the run chooses

Membership's `openingGame_le` opens a commitment of one shape. π1's commitments have shapes that the run fixes
(the trace's shape for `C1`, `C2`'s data for `C2`), and its honest run makes every opening, whatever the earlier ones
gave, before it stops. So here, on `PcsUse.honestOpeningD_accepted` (an honest opening whose shape `pre`'s value
fixes is rejected, or none made, with probability at most `completenessBound (Qpre + Qmid)`):

* **`openingGameD`**: a staged game with one honest opening (membership's `openingGame`) whose shape `pre`'s value
  fixes, and whose continuation `rest` takes the opening or its absence (`Option`); an event of no stop but the
  refused opening's has probability at most `completenessBound (Qpre + Qmid)` (**`openingGameD_le`**).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Pi1.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Always queryCostWithin_bind_pure queryCostAtMost_mono honestOpeningGameD honestOpeningD_accepted)
open LeanPcs.Complete (lazy_bind_le lazy_evalK ext_of_support Ext gOf gOf_agrees evalK
  evalK_commit evalK_proveLog evalK_verifyWith qc_simulate fwdOnly_simulate)
open PcsUse.Honest (AlwaysE mergeE someOr run_someOr_bind always_and Pr_runFrom_bind_mono_always
  Pr_runFrom_eq_zero_of_always)

/-! ## The staged game -/

section Game

variable {B Γ Out : Type} (shape : B → LeanPcs.Shape) (pre : ExceptT Out Rpm.Comp B)
  (words : ∀ b, Vector K (2 ^ (shape b).n))
  (mid : ∀ b, LeanPcs.Commitment → ExceptT Out Rpm.Comp (Γ × Vector E (shape b).n)) (z2 : B → Out)
  (rest : ∀ b, LeanPcs.Prover.Committed (shape b) → Γ × Vector E (shape b).n → Option Spec.Bytes →
    ExceptT Out Rpm.Comp Out)

/-- **A staged game with one honest opening, its shape `pre`'s choice**: `pre`; the honest commitment to `words b`,
or the stop `z2 b`; `mid`, from the commitment, gives a value and the point; the honest opening there, made or not;
`rest`. -/
def openingGameD : ExceptT Out Rpm.Comp Out := do
  let b ← pre
  let c ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (shape b) (words b)) (z2 b)
  let p ← mid b c.commitment
  let o ← (LeanPcs.Prover.prove Rpm.queryPermutation c p.2 : Rpm.Comp _)
  rest b c p o

variable (d : LeanPcs.Shape)

/-- `honestOpeningGameD`'s shape (`d` after a stop). -/
def shapeH (b : Except Out B) : LeanPcs.Shape :=
  match b with
  | .ok b => shape b
  | .error _ => d

/-- `honestOpeningGameD`'s words. -/
def wordsH : ∀ b : Except Out B, Vector K (2 ^ (shapeH shape d b).n)
  | .ok b => words b
  | .error _ => Vector.replicate _ 0

open Classical in
/-- `honestOpeningGameD`'s `mid`: `mid` at the values `pre` can return (`P`). -/
noncomputable def midH (P : B → Prop) :
    ∀ b : Except Out B, LeanPcs.Commitment → Rpm.Comp (Unit × Vector E (shapeH shape d b).n)
  | .ok b, c => if P b then (fun r ↦ match r with
      | .ok p => ((), p.2)
      | .error _ => ((), Vector.replicate _ 0)) <$> (mid b c).run else pure ((), Vector.replicate _ 0)
  | .error _, _ => pure ((), Vector.replicate _ 0)

/-- **The opening of a staged game is rejected no more often than in `honestOpeningGameD`.** -/
theorem openingGameD_le_honest (E : Out → Prop) (P : B → Prop) (hpre : AlwaysE pre fun z ↦ ¬ E z)
    (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p (some o)).run fun r ↦ ¬ E (mergeE r)) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGameD shape pre words mid z2 rest).run)) E ≤
      Rpm.Pr (Rpm.run (honestOpeningGameD (shapeH shape d) pre.run (wordsH shape words d) (midH shape mid d P)
        (fun _ _ _ ↦ (pure () : Rpm.Comp Unit)) (fun _ _ _ _ ↦ (pure () : Rpm.Comp Unit))))
        PcsUse.OpeningRejected := by
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold openingGameD honestOpeningGameD
  rw [ExceptT.run_bind, map_bind]
  have hboth : Always pre.run fun r ↦ (∀ e, r = .error e → ¬ E e) ∧ ∀ b, r = .ok b → P b :=
    always_and hpre hP
  refine Pr_runFrom_bind_mono_always _ _ _ hboth _ _ (fun r hr E₁ ↦ ?_) []
  rcases r with z | b
  · exact le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₁ (hr.1 z rfl)) zero_le
  have hPb := hr.2 b rfl
  dsimp only
  rw [run_someOr_bind, map_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun o E₂ ↦ ?_) E₁
  rcases o with _ | c
  · exact le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₂ (hz2 b)) zero_le
  dsimp only [midH]
  simp only [hPb, ↓reduceIte]
  rw [ExceptT.run_bind, map_bind, bind_map_left]
  refine Pr_runFrom_bind_mono_always _ _ _ (hmid b c.commitment) _ _ (fun x hx E₃ ↦ ?_) E₂
  rcases x with z | p
  · exact le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₃ (hx z rfl)) zero_le
  dsimp only
  rw [Base.run_lift_bind, map_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun o E₄ ↦ ?_) E₃
  rcases o with _ | a
  · refine (prEvent_le_one _).trans (le_of_eq (Eq.symm ?_))
    simp only [PcsUse.honestVerdict, pure_bind]
    exact PcsUse.Pr_runFrom_pure_of E₄ rfl
  · rw [PcsUse.Pr_runFrom_map]
    exact le_of_eq_of_le (Pr_runFrom_eq_zero_of_always (hrest b c p a) _ (fun _ h ↦ h) E₄) zero_le

/-- **A staged game's honest opening, its shape `pre`'s choice, is refused with probability at most leanPCS's
completeness bound** of the calls before the commitment and between it and the point: an event that no stop of `pre`
or `mid`, no missing commitment and no outcome of `rest` after an opening made has. -/
theorem openingGameD_le (E : Out → Prop) (P : B → Prop) (hd : d.Valid) (hvP : ∀ b, P b → (shape b).Valid)
    (hpre : AlwaysE pre fun z ↦ ¬ E z)
    (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p (some o)).run fun r ↦ ¬ E (mergeE r)) {Qpre Qmid : ℕ}
    (cpre : pre.run.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (cmid : ∀ b, P b → ∀ c, (mid b c).run.QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hQ : Qpre + Qmid < 2 ^ 250) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGameD shape pre words mid z2 rest).run)) E ≤
      LeanPcs.completenessBound (Qpre + Qmid) := by
  refine (openingGameD_le_honest shape pre words mid z2 rest d E P hpre hP hz2 hmid hrest).trans ?_
  refine honestOpeningD_accepted (shapeH shape d) pre.run (wordsH shape words d) (midH shape mid d P) _ _
    (hP.mono fun r hr ↦ by rcases r with z | b; exacts [hd, hvP b (hr b rfl)])
    (Qpost := 0) cpre (fun r c ↦ ?_) (fun _ _ _ ↦ trivial) (by omega)
  rcases r with z | b
  · exact trivial
  · dsimp only [midH]
    split_ifs with hb
    · exact PcsUse.Chain.cost_map _ (cmid b hb c)
    · exact trivial

end Game

end Pi1.Complete

end

/-- info: 'Pi1.Complete.openingGameD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.openingGameD_le
