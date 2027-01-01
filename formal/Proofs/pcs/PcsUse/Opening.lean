-- New here: a staged game with one honest opening, its opening refused no more often than in leanPCS's
-- completeness experiment (`PcsUse.honestOpeningD_accepted`); the games of membership, π1 and the recursion.
module

public import PcsUse.Complete
public import PcsUse.Honest
import Base.Facts

/-!
# One honest opening in a staged game

A staged game (`ExceptT` over the model) that, after `pre`, commits honestly to `words b` in the shape `shape b` that
`pre`'s value `b` fixes, goes on (`mid`, from the commitment to a value and a point), opens the commitment honestly at
the point and ends (`rest`):

* **`openingGameD`**: `rest` takes the opening or its absence;
* **`openingGame`**: the game stops with `zf b g` when the opening is not made (`openingGame_eq`: an `openingGameD`).

An event that no stop of `pre` or `mid`, no missing commitment and no outcome of `rest` after an opening has (so only
the refused opening's) has probability at most leanPCS's `completenessBound (Qpre + Qmid)` (**`openingGameD_le`**,
**`openingGame_le`**): the game is compared, step by step on the lazily sampled permutation
(`Pr_runFrom_bind_mono_always`), with `PcsUse.honestOpeningGameD` on the same parts, where a refused opening is
rejected.
-/

@[expose] public section

open Security

namespace PcsUse.Opening

open OracleComp OracleSpec
open LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open PcsUse.Honest (AlwaysE mergeE someOr run_someOr_bind always_and Pr_runFrom_bind_mono_always
  Pr_runFrom_eq_zero_of_always)

section Game

variable {B Out : Type} {Γ : B → Type} (shape : B → Spec.LeanPcs.Shape) (pre : ExceptT Out Rpm.Comp B)
  (words : ∀ b, Vector K (2 ^ (shape b).n))
  (mid : ∀ b, Spec.LeanPcs.Commitment → ExceptT Out Rpm.Comp (Γ b × Vector E (shape b).n)) (z2 : B → Out)

/-- **A staged game with one honest opening, its shape `pre`'s choice**: `pre`; the honest commitment to `words b`,
or the stop `z2 b`; `mid`, from the commitment, gives a value and the point; the honest opening there, made or not;
`rest`. -/
def openingGameD
    (rest : ∀ b, Spec.LeanPcs.Prover.Committed (shape b) → Γ b × Vector E (shape b).n → Option Spec.Bytes →
      ExceptT Out Rpm.Comp Out) : ExceptT Out Rpm.Comp Out := do
  let b ← pre
  let c ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (shape b) (words b)) (z2 b)
  let p ← mid b c.commitment
  let o ← (Spec.LeanPcs.Prover.prove Rpm.queryPermutation c p.2 : Rpm.Comp _)
  rest b c p o

/-- **`openingGameD` stopping with `zf b g` when the opening is not made.** -/
def openingGame (zf : ∀ b, Γ b → Out)
    (rest : ∀ b, Spec.LeanPcs.Prover.Committed (shape b) → Γ b × Vector E (shape b).n → Spec.Bytes →
      ExceptT Out Rpm.Comp Out) : ExceptT Out Rpm.Comp Out := do
  let b ← pre
  let c ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (shape b) (words b)) (z2 b)
  let p ← mid b c.commitment
  let o ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation c p.2) (zf b p.1)
  rest b c p o

/-- `openingGame` is `openingGameD` whose `rest` stops without the opening. -/
theorem openingGame_eq (zf : ∀ b, Γ b → Out)
    (rest : ∀ b, Spec.LeanPcs.Prover.Committed (shape b) → Γ b × Vector E (shape b).n → Spec.Bytes →
      ExceptT Out Rpm.Comp Out) :
    openingGame shape pre words mid z2 zf rest = openingGameD shape pre words mid z2 fun b c p o ↦
      match o with
      | some a => rest b c p a
      | none => throw (zf b p.1) := by
  unfold openingGame openingGameD
  refine bind_congr fun b ↦ bind_congr fun c ↦ bind_congr fun p ↦ ?_
  unfold someOr
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | a
  · exact Base.throw_bind' _ _
  · exact pure_bind _ _

/-- A valid shape for the comparison game's stopped runs. -/
def shape0 : Spec.LeanPcs.Shape := ⟨16, 1⟩

theorem shape0_valid : shape0.Valid := by decide

/-- The comparison game's shape: `pre`'s value's, `shape0` on a stop. -/
def shapeH : Except Out B → Spec.LeanPcs.Shape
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
    (r : Except Out B) → Spec.LeanPcs.Commitment → Rpm.Comp (Unit × Vector E (shapeH shape r).n)
  | .ok b, c => if P b then pointH shape b <$> (mid b c).run else pure ((), Vector.replicate _ 0)
  | .error _, _ => pure ((), Vector.replicate _ 0)

variable (rest : ∀ b, Spec.LeanPcs.Prover.Committed (shape b) → Γ b × Vector E (shape b).n → Option Spec.Bytes →
  ExceptT Out Rpm.Comp Out)

/-- **The opening of a staged game is rejected no more often than in `honestOpeningGameD`.** -/
theorem openingGameD_le_honest (E : Out → Prop) (P : B → Prop) (hpre : AlwaysE pre fun z ↦ ¬ E z)
    (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p (some o)).run fun r ↦ ¬ E (mergeE r)) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGameD shape pre words mid z2 rest).run)) E ≤
      Rpm.Pr (Rpm.run (honestOpeningGameD (shapeH shape) pre.run (wordsH shape words) (midH shape mid P)
        (fun _ _ _ ↦ (pure () : Rpm.Comp Unit)) (fun _ _ _ _ ↦ (pure () : Rpm.Comp Unit))))
        OpeningRejected := by
  refine Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold openingGameD honestOpeningGameD
  rw [ExceptT.run_bind, map_bind]
  have hboth : Always pre.run fun r ↦ (∀ e, r = .error e → ¬ E e) ∧ ∀ b, r = .ok b → P b :=
    always_and hpre hP
  refine Pr_runFrom_bind_mono_always _ _ _ hboth _ _ (fun r hr E₁ ↦ ?_) []
  rcases r with z | b
  · exact le_of_eq_of_le (Pr_runFrom_pure_of_not E₁ (hr.1 z rfl)) zero_le
  have hPb := hr.2 b rfl
  dsimp only
  rw [run_someOr_bind, map_bind]
  refine Pr_runFrom_bind_mono _ _ _ _ _ (fun o E₂ ↦ ?_) E₁
  rcases o with _ | c
  · exact le_of_eq_of_le (Pr_runFrom_pure_of_not E₂ (hz2 b)) zero_le
  have hm : midH shape mid P (.ok b) c.commitment = pointH shape b <$> (mid b c.commitment).run := by
    simp only [midH, hPb, ↓reduceIte]
    rfl
  dsimp only
  rw [hm, ExceptT.run_bind, map_bind]
  dsimp only [shapeH]
  rw [bind_map_left]
  refine Pr_runFrom_bind_mono_always _ _ _ (hmid b c.commitment) _ _ (fun x hx E₃ ↦ ?_) E₂
  rcases x with z | p
  · exact le_of_eq_of_le (Pr_runFrom_pure_of_not E₃ (hx z rfl)) zero_le
  dsimp only [pointH]
  rw [Base.run_lift_bind, map_bind]
  refine Pr_runFrom_bind_mono _ _ _ _ _ (fun o E₄ ↦ ?_) E₃
  rcases o with _ | a
  · refine (prEvent_le_one _).trans (le_of_eq (Eq.symm ?_))
    simp only [honestVerdict, pure_bind]
    exact Pr_runFrom_pure_of E₄ rfl
  · rw [Pr_runFrom_map]
    exact le_of_eq_of_le (Pr_runFrom_eq_zero_of_always (hrest b c p a) _ (fun _ h ↦ h) E₄) zero_le

/-- **A staged game's honest opening, its shape `pre`'s choice, is refused with probability at most leanPCS's
completeness bound** of the calls before the commitment and between it and the point: an event that no stop of `pre`
or `mid`, no missing commitment and no outcome of `rest` after an opening has; every shape `pre` can reach (`P`)
valid. -/
theorem openingGameD_le (E : Out → Prop) (P : B → Prop) (hv : ∀ b, P b → (shape b).Valid)
    (hpre : AlwaysE pre fun z ↦ ¬ E z) (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p (some o)).run fun r ↦ ¬ E (mergeE r)) {Qpre Qmid : ℕ}
    (cpre : pre.run.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (cmid : ∀ b, P b → ∀ c, (mid b c).run.QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hQ : Qpre + Qmid < 2 ^ 250) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGameD shape pre words mid z2 rest).run)) E ≤
      Security.LeanPcs.completenessBound (Qpre + Qmid) := by
  refine (openingGameD_le_honest shape pre words mid z2 rest E P hpre hP hz2 hmid hrest).trans ?_
  have hvA : Always pre.run fun r ↦ (shapeH shape r).Valid :=
    Always.mono (fun r hr ↦ by
      rcases r with z | b
      · exact shape0_valid
      · exact hv b (hr b rfl)) hP
  refine honestOpeningD_accepted _ pre.run _ _ _ _ hvA (Qpost := 0) cpre (fun r c ↦ ?_)
    (fun _ _ _ ↦ trivial) (by omega)
  rcases r with z | b
  · exact trivial
  · dsimp only [midH]
    split_ifs with hPb
    · exact Chain.cost_map _ (cmid b hPb c)
    · exact trivial

/-- **`openingGameD_le` for the game that stops without the opening.** -/
theorem openingGame_le (zf : ∀ b, Γ b → Out)
    (rest : ∀ b, Spec.LeanPcs.Prover.Committed (shape b) → Γ b × Vector E (shape b).n → Spec.Bytes →
      ExceptT Out Rpm.Comp Out)
    (E : Out → Prop) (P : B → Prop) (hv : ∀ b, P b → (shape b).Valid)
    (hpre : AlwaysE pre fun z ↦ ¬ E z) (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p o).run fun r ↦ ¬ E (mergeE r)) {Qpre Qmid : ℕ}
    (cpre : pre.run.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (cmid : ∀ b, P b → ∀ c, (mid b c).run.QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hQ : Qpre + Qmid < 2 ^ 250) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGame shape pre words mid z2 zf rest).run)) E ≤
      Security.LeanPcs.completenessBound (Qpre + Qmid) := by
  rw [openingGame_eq]
  exact openingGameD_le shape pre words mid z2 _ E P hv hpre hP hz2 hmid hrest cpre cmid hQ

end Game

end PcsUse.Opening

end
