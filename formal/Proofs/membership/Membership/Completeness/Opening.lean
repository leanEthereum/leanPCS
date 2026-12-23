-- New here: a game with one honest opening, its opening refused no more often than in leanPCS's completeness
-- experiment (`PcsUse.honestOpening_accepted`).
module

public import Membership.Completeness.Staged
public import PcsUse.Complete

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

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics Spec Spec.Membership
open PcsUse (Always)

/-! ## Comparing runs on the values a computation can return -/

/-- **A computation whose every path ends in `P`** is a computation of `{a // P a}`. -/
theorem exists_subtype_of_always {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Comp α}, Always c P → ∃ c' : Rpm.Comp {a // P a}, Subtype.val <$> c' = c
  | .pure a, h => ⟨pure ⟨a, h⟩, rfl⟩
  | .query q k, h => by
    choose k' hk' using fun r ↦ exists_subtype_of_always (c := k r) (h r)
    refine ⟨.query q k', ?_⟩
    show Rpm.Free.query q (fun r ↦ Subtype.val <$> k' r) = _
    congr 1
    funext r
    exact hk' r

/-- **Games that start alike compare by their continuations at the values the start can return.** -/
theorem Pr_runFrom_bind_mono_always {α β γ : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) (g : α → Rpm.Comp γ)
    {P : α → Prop} (hc : Always c P) (p : β → Prop) (q : γ → Prop)
    (h : ∀ a, P a → ∀ E, Pr{let y ← PcsUse.runFrom (f a) E}[p y] ≤ Pr{let y ← PcsUse.runFrom (g a) E}[q y])
    (E : PcsUse.Edges) :
    Pr{let y ← PcsUse.runFrom (c >>= f) E}[p y] ≤ Pr{let y ← PcsUse.runFrom (c >>= g) E}[q y] := by
  obtain ⟨c', rfl⟩ := exists_subtype_of_always hc
  rw [bind_map_left, bind_map_left]
  exact PcsUse.Pr_runFrom_bind_mono c' _ _ p q (fun a E' ↦ h a.1 a.2 E') E

/-- **An event no path ends in** has probability zero, from any edges. -/
theorem Pr_runFrom_eq_zero_of_always {α : Type} {c : Rpm.Comp α} {P : α → Prop} (hc : Always c P)
    (p : α → Prop) (h : ∀ a, P a → ¬ p a) (E : PcsUse.Edges) : Pr{let y ← PcsUse.runFrom c E}[p y] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hp ↦
    h y (PcsUse.mem_support_of_always hc y (support_simulateQ_run'_subset _ _ _ hy)) hp

/-! ## `someOr` -/

section SomeOr

variable {m : Type → Type} [Monad m] [LawfulMonad m] {ε α β : Type}

theorem run_someOr_bind (x : m (Option α)) (e : ε) (k : α → ExceptT ε m β) :
    (someOr x e >>= k).run = x >>= fun o ↦ match o with
      | some a => (k a).run
      | none => pure (.error e) := by
  unfold someOr
  rw [bind_assoc, run_lift_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | a
  · simp only [throw_bind', ExceptT.run_throw]
  · simp only [pure_bind]

theorem alwaysE_someOr (x : Rpm.Comp (Option α)) {e : ε} {P : ε → Prop} (h : P e) : AlwaysE (someOr x e) P := by
  unfold someOr
  refine alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_
  rcases o with _ | a
  · exact alwaysE_throw h
  · exact alwaysE_pure _ _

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

/-- `PcsUse.honestOpeningGame`'s `mid`. -/
def midH : Except Out B → LeanPcs.Commitment → Rpm.Comp (Unit × Vector E shape.n)
  | .ok b, c => pointH shape <$> (mid b c).run
  | .error _, _ => pure ((), zeroVec _)

/-- **The opening of a staged game is rejected no more often than in `PcsUse.honestOpeningGame`.** -/
theorem openingGame_le_honest (E : Out → Prop) (hpre : AlwaysE pre fun z ↦ ¬ E z) (hz2 : ∀ b, ¬ E (z2 b))
    (hmid : ∀ b c, AlwaysE (mid b c) fun z ↦ ¬ E z)
    (hrest : ∀ b c p o, Always (rest b c p o).run fun r ↦ ¬ E (mergeE r)) :
    Rpm.Pr (Rpm.run (mergeE <$> (openingGame shape pre words mid z2 zf rest).run)) E ≤
      Rpm.Pr (Rpm.run (PcsUse.honestOpeningGame shape pre.run (wordsH shape words) (midH shape mid)
        (fun _ _ _ ↦ (pure () : Rpm.Comp Unit)) (fun _ _ _ _ ↦ (pure () : Rpm.Comp Unit))))
        PcsUse.OpeningRejected := by
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold openingGame PcsUse.honestOpeningGame
  rw [ExceptT.run_bind, map_bind]
  refine Pr_runFrom_bind_mono_always _ _ _ hpre _ _ (fun r hr E₁ ↦ ?_) []
  rcases r with z | b
  · refine le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₁ (hr z rfl)) zero_le
  dsimp only
  rw [run_someOr_bind, map_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun o E₂ ↦ ?_) E₁
  rcases o with _ | c
  · exact le_of_eq_of_le (PcsUse.Pr_runFrom_pure_of_not E₂ (hz2 b)) zero_le
  dsimp only [midH]
  rw [ExceptT.run_bind, map_bind, bind_map_left]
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

end Game

end Membership.Completeness

end
