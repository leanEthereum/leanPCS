-- New here: a game with one honest opening, its opening refused no more often than in leanPCS's completeness
-- experiment (`PcsUse.honestOpening_accepted`).
module

public import Membership.Completeness.Staged
public import PcsUse.Complete
public import PcsUse.Honest

/-!
# One honest opening in a staged game

**`openingGame`**: a staged game (`ExceptT` over the model) that, after `pre`, commits honestly to `words b`, goes on
(`mid`, from the commitment to a value and a point), opens the commitment honestly at the point, and ends (`rest`).
**`openingGame_le`**: an event that no stop of `pre` or `mid`, no missing commitment and no outcome of `rest` has
(so only the refused opening's stop) has probability at most leanPCS's `completenessBound (Qpre + Qmid)`: the game is
compared, step by step on the lazily sampled permutation (`Pr_runFrom_bind_mono_always`), with
`PcsUse.honestOpeningGame` on the same parts, where a refused opening is rejected.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Completeness

open PcsUse.Honest

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics Spec Spec.Membership
open PcsUse (Always)

/-! ## Comparing runs on the values a computation can return -/

/-! ## `someOr` -/

section SomeOr

variable {m : Type → Type} [Monad m] [LawfulMonad m] {ε α β : Type}

end SomeOr

/-! ## The game -/

section Game

variable {B Γ Out : Type} (shape : LeanPcs.Shape) (pre : ExceptT Out Rpm.Comp B)
  (words : B → Vector K (2 ^ shape.n))
  (mid : B → LeanPcs.Commitment → ExceptT Out Rpm.Comp (Γ × Vector E shape.n)) (z2 : B → Out) (zf : B → Γ → Out)
  (rest : B → LeanPcs.Prover.Committed shape → Γ × Vector E shape.n → Bytes → ExceptT Out Rpm.Comp Out)

/-- **A staged game with one honest opening**: `pre`; the honest commitment to `words b`, or the stop `z2 b`; `mid`,
from the commitment, gives a value and the point; the honest opening there, or the stop `zf b`; `rest`. -/
def openingGame : ExceptT Out Rpm.Comp Out := do
  let b ← pre
  let c ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation shape (words b)) (z2 b)
  let p ← mid b c.commitment
  let o ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation c p.2) (zf b p.1)
  rest b c p o

/-- The zero vector. -/
abbrev zeroVec (n : ℕ) {F : Type} [Zero F] : Vector F n := Vector.replicate n 0

/-- `PcsUse.honestOpeningGame`'s words. -/
def wordsH : Except Out B → Vector K (2 ^ shape.n)
  | .ok b => words b
  | .error _ => zeroVec _

/-- The point of `mid`'s result. -/
def pointH : Except Out (Γ × Vector E shape.n) → Unit × Vector E shape.n
  | .ok p => ((), p.2)
  | .error _ => ((), zeroVec _)

open Classical in
/-- `PcsUse.honestOpeningGame`'s `mid`: `mid` at the values `pre` can return (`P`). -/
noncomputable def midH (P : B → Prop) : Except Out B → LeanPcs.Commitment → Rpm.Comp (Unit × Vector E shape.n)
  | .ok b, c => if P b then pointH shape <$> (mid b c).run else pure ((), zeroVec _)
  | .error _, _ => pure ((), zeroVec _)

/-- **The opening of a staged game is rejected no more often than in `PcsUse.honestOpeningGame`.** -/
theorem openingGame_le_honest (E : Out → Prop) (P : B → Prop) (hpre : AlwaysE pre fun z ↦ ¬ E z)
    (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p o).run fun r ↦ ¬ E (mergeE r)) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGame shape pre words mid z2 zf rest).run)) E ≤
      Rpm.Pr (Rpm.run (PcsUse.honestOpeningGame shape pre.run (wordsH shape words) (midH shape mid P)
        (fun _ _ _ ↦ (pure () : Rpm.Comp Unit)) (fun _ _ _ _ ↦ (pure () : Rpm.Comp Unit))))
        PcsUse.OpeningRejected := by
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold openingGame PcsUse.honestOpeningGame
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
  dsimp only [midH]
  rw [ite_eq_left hPb, ExceptT.run_bind, map_bind, bind_map_left]
  refine Pr_runFrom_bind_mono_always _ _ _ (hmid b c.commitment) _ _ (fun x hx E₃ ↦ ?_) E₂
  rcases x with z | p
  · exact le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₃ (hx z rfl)) zero_le
  dsimp only [pointH]
  rw [run_someOr_bind, map_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun o E₄ ↦ ?_) E₃
  rcases o with _ | a
  · refine (prEvent_le_one _).trans (le_of_eq (Eq.symm ?_))
    simp only [PcsUse.honestVerdict, pure_bind]
    exact PcsUse.Pr_runFrom_pure_of E₄ rfl
  · dsimp only
    rw [PcsUse.Pr_runFrom_map]
    exact le_of_eq_of_le (Pr_runFrom_eq_zero_of_always (hrest b c p a) _ (fun _ h ↦ h) E₄) zero_le

/-- **A staged game's honest opening is refused with probability at most leanPCS's completeness bound** of the
calls before the commitment and between it and the point: an event that no stop of `pre` or `mid`, no missing
commitment and no outcome of `rest` has, so only the refused opening's stop. -/
theorem openingGame_le (hv : shape.Valid) (E : Out → Prop) (P : B → Prop) (hpre : AlwaysE pre fun z ↦ ¬ E z)
    (hP : Always pre.run fun r ↦ ∀ b, r = .ok b → P b) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p o).run fun r ↦ ¬ E (mergeE r)) {Qpre Qmid : ℕ}
    (cpre : pre.run.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (cmid : ∀ b, P b → ∀ c, (mid b c).run.QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hQ : Qpre + Qmid < 2 ^ 250) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGame shape pre words mid z2 zf rest).run)) E ≤
      LeanPcs.completenessBound (Qpre + Qmid) := by
  refine (openingGame_le_honest shape pre words mid z2 zf rest E P hpre hP hz2 hmid hrest).trans ?_
  refine PcsUse.honestOpening_accepted shape pre.run (wordsH shape words) (midH shape mid P) _ _ hv (Qpost := 0) cpre
    (fun r c ↦ ?_) (fun _ _ _ ↦ trivial) (by omega)
  rcases r with z | b
  · exact trivial
  · dsimp only [midH]
    split_ifs with hb
    · exact PcsUse.Chain.cost_map _ (cmid b hb c)
    · exact trivial

end Game

end Membership.Completeness

/-- info: 'Membership.Completeness.openingGame_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.openingGame_le

end
