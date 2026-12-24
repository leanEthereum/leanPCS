module

public import Pi1.Complete.Opening

/-!
# One honest opening whose shape the run chooses, in a staged game that stops without it

`Membership.Completeness.openingGame_le` fixes the commitment's shape. π2's commitments take theirs from the circuit,
which π1's setup commitment, a random value of the run, fixes. Here the shape is a function of what the run holds
before the commitment, and the game stops when the opening is not made (`openingGameD`): **`openingGameD_le`**, the
same bound, by π1's `Pi1.Complete.honestOpeningD_accepted`, which leanPCS's own completeness adversary gives
(`LeanPcs.CompletenessChoice.shape`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Recursion.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Always honestVerdict OpeningRejected)
open Membership.Completeness (someOr mergeE AlwaysE exists_subtype_of_always always_and
  Pr_runFrom_bind_mono_always Pr_runFrom_eq_zero_of_always run_someOr_bind)
open Pi1.Complete (honestOpeningGameD honestOpeningD_accepted)

section Game

variable {B Out : Type} {Γ : B → Type} (shape : B → LeanPcs.Shape) (pre : ExceptT Out Rpm.Comp B)
  (words : (b : B) → Vector K (2 ^ (shape b).n))
  (mid : (b : B) → LeanPcs.Commitment → ExceptT Out Rpm.Comp (Γ b × Vector E (shape b).n)) (z2 : B → Out)
  (zf : (b : B) → Γ b → Out)
  (rest : (b : B) → LeanPcs.Prover.Committed (shape b) → Γ b × Vector E (shape b).n → List UInt8 →
    ExceptT Out Rpm.Comp Out)

/-- **`Membership.Completeness.openingGame`, the shape and `mid`'s value's type chosen by `pre`'s value.** -/
def openingGameD : ExceptT Out Rpm.Comp Out := do
  let b ← pre
  let c ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (shape b) (words b)) (z2 b)
  let p ← mid b c.commitment
  let o ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation c p.2) (zf b p.1)
  rest b c p o

/-- A valid shape for the comparison game's stopped runs. -/
def shape0 : LeanPcs.Shape := ⟨16, 1⟩

theorem shape0_valid : shape0.Valid := by decide

/-- The comparison game's shape: `pre`'s value's, `shape0` on a stop. -/
def shapeH : Except Out B → LeanPcs.Shape
  | .ok b => shape b
  | .error _ => shape0

/-- The comparison game's words. -/
def wordsH : (r : Except Out B) → Vector K (2 ^ (shapeH shape r).n)
  | .ok b => words b
  | .error _ => Vector.replicate _ 0

/-- The comparison game's point. -/
def pointH (b : B) : Except Out (Γ b × Vector E (shape b).n) → Unit × Vector E (shape b).n
  | .ok p => ((), p.2)
  | .error _ => ((), Vector.replicate _ 0)

open Classical in
/-- The comparison game's `mid`: `mid` at the values `pre` can return (`P`). -/
noncomputable def midH (P : B → Prop) :
    (r : Except Out B) → LeanPcs.Commitment → Rpm.Comp (Unit × Vector E (shapeH shape r).n)
  | .ok b, c => if P b then pointH shape b <$> (mid b c).run else pure ((), Vector.replicate _ 0)
  | .error _, _ => pure ((), Vector.replicate _ 0)

/-- **The opening of a staged game is rejected no more often than in `honestOpeningGameD`.** -/
theorem openingGameD_le_honest (E : Out → Prop) (P : B → Prop) (hpre : AlwaysE pre fun z ↦ ¬ E z)
    (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p o).run fun r ↦ ¬ E (mergeE r)) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGameD shape pre words mid z2 zf rest).run)) E ≤
      Rpm.Pr (Rpm.run (honestOpeningGameD (shapeH shape) pre.run (wordsH shape words) (midH shape mid P)
        (fun _ _ _ ↦ (pure () : Rpm.Comp Unit)) (fun _ _ _ _ ↦ (pure () : Rpm.Comp Unit))))
        OpeningRejected := by
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold openingGameD honestOpeningGameD
  rw [ExceptT.run_bind, map_bind]
  have hboth : Always pre.run fun r ↦ (∀ e, r = .error e → ¬ E e) ∧ ∀ b, r = .ok b → P b :=
    always_and hpre hP
  refine Pr_runFrom_bind_mono_always _ _ _ hboth _ _ (fun r hr E₁ ↦ ?_) []
  rcases r with z | b
  · refine le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₁ (hr.1 z rfl)) zero_le
  have hPb := hr.2 b rfl
  dsimp only
  rw [run_someOr_bind, map_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun o E₂ ↦ ?_) E₁
  rcases o with _ | c
  · exact le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₂ (hz2 b)) zero_le
  have hm : midH shape mid P (.ok b) c.commitment = pointH shape b <$> (mid b c.commitment).run := by
    simp only [midH, hPb, ↓reduceIte]
    rfl
  dsimp only
  rw [hm, ExceptT.run_bind, map_bind]
  dsimp only [shapeH]
  rw [bind_map_left]
  refine Pr_runFrom_bind_mono_always _ _ _ (hmid b c.commitment) _ _ (fun x hx E₃ ↦ ?_) E₂
  rcases x with z | p
  · exact le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₃ (hx z rfl)) zero_le
  dsimp only [pointH]
  rw [run_someOr_bind, map_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun o E₄ ↦ ?_) E₃
  rcases o with _ | a
  · refine (prEvent_le_one _).trans (le_of_eq (Eq.symm ?_))
    simp only [honestVerdict, pure_bind]
    exact PcsUse.Pr_runFrom_pure_of E₄ rfl
  · dsimp only
    rw [PcsUse.Pr_runFrom_map]
    exact le_of_eq_of_le (Pr_runFrom_eq_zero_of_always (hrest b c p a) _ (fun _ h ↦ h) E₄) zero_le

/-- **A staged game's honest opening, its shape chosen by the run, is refused with probability at most leanPCS's
completeness bound** of the calls before the commitment and between it and the point: an event that no stop of
`pre` or `mid`, no missing commitment and no outcome of `rest` has; every shape `pre` can reach (`P`) valid. -/
theorem openingGameD_le (E : Out → Prop) (P : B → Prop) (hv : ∀ b, P b → (shape b).Valid)
    (hpre : AlwaysE pre fun z ↦ ¬ E z) (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p o).run fun r ↦ ¬ E (mergeE r)) {Qpre Qmid : ℕ}
    (cpre : pre.run.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (cmid : ∀ b, P b → ∀ c, (mid b c).run.QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hQ : Qpre + Qmid < 2 ^ 250) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGameD shape pre words mid z2 zf rest).run)) E ≤
      LeanPcs.completenessBound (Qpre + Qmid) := by
  refine (openingGameD_le_honest shape pre words mid z2 zf rest E P hpre hP hz2 hmid hrest).trans ?_
  have hvA : Always pre.run fun r ↦ (shapeH shape r).Valid :=
    PcsUse.Always.mono (fun r hr ↦ by
      rcases r with z | b
      · exact shape0_valid
      · exact hv b (hr b rfl)) hP
  refine honestOpeningD_accepted _ pre.run _ _ _ _ hvA (Qpost := 0) cpre (fun r c ↦ ?_)
    (fun _ _ _ ↦ trivial) (by omega)
  rcases r with z | b
  · exact trivial
  · dsimp only [midH]
    split_ifs with hPb
    · exact Membership.Soundness.cost_map _ (cmid b hPb c)
    · exact trivial

end Game

end Recursion.Complete

/-- info: 'Recursion.Complete.openingGameD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.openingGameD_le

end
