module

public import VerifierCircuit.Proof.StackUBusReplay

/-! # The fit of the bus selectors at each point

Each run of the bus selectors keeps the fit of the placements at points of `n` coordinates, at a point of any length
(`busSelectors_fit`). The reading of the selectors (`selectorReads`) thus holds with the invariant of their replay
(`selectorReadsFit`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout buildLayout)

/-- A `mapM` relates each input to its output by the relation that each step returns. -/
private theorem BuildReturns.forall₂ {α β : Type} {f : α → Build β} {R : α → β → Prop} (xs : List α)
    (each : ∀ x, BuildReturns (f x) (R x)) : BuildReturns (xs.mapM f) (List.Forall₂ R xs) := by
  induction xs with
  | nil => exact BuildReturns.pure .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (each x).bind fun _ h => ih.bind fun _ hs => BuildReturns.pure (.cons h hs)

/-- The selectors of side `side` from the places keep the fit of the placements, where the condition `c` of keeping
them holds only on the push side. -/
private theorem selectors_fit {P : Placements} {n : Nat} (fit : SelectorsFit P n) (side : Nat) (point : List Val)
    (c : Prop) [Decidable c] (push : c → side = 0) :
    BuildReturns ((do
      let cube ← liftM [1, 1, 2][side]?
      let shared ← liftM (P.atCube cube point)
      let sides ← liftM P.sides[side]?
      let selectors ← Vector.mapM (fun x => List.mapM (fun x => liftM (P.weight x shared)) x) sides
      if c then do
        set { P with pushed := some (point, selectors) }
        pure selectors
      else pure selectors : StateT Placements Build (Vector (List Val) 2)).run P)
      (fun r => SelectorsFit r.2 n) := by
  simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift, bind_assoc, pure_bind]
  refine BuildReturns.skip _ fun cube => BuildReturns.skip _ fun shared => ?_
  have found : BuildReturns (liftM P.sides[side]? : Build _) (fun sides => P.sides[side]? = some sides) :=
    ⟨fun run => by
      cases e : P.sides[side]? with
      | none => rw [e] at run; cases run
      | some x => rw [e] at run; cases run; rfl⟩
  refine found.bind fun sides sidesFound => ?_
  simp only [listMapM_lift]
  have lengths := BuildReturns.forall₂ sides.toList
    (f := fun part => part.mapM fun place => P.weight place shared) (R := fun part out => out.length = part.length)
    fun part => ⟨fun run => mapM_run_length _ part run⟩
  refine BuildReturns.bind (P := fun r => r.2 = P ∧ List.Forall₂ (fun part out => out.length = part.length)
    sides.toList r.1.toList) ⟨fun run => let list := stateVector_run sides P run; ⟨list.2, lengths.run list.1⟩⟩
    fun r ⟨same, rel⟩ => ?_
  split
  · rename_i pushing
    obtain rfl := push pushing
    have count : r.1[0].length = 4 := (forall₂_vector rel 0).trans (fit.framework 0 sides sidesFound)
    exact BuildReturns.pure ⟨⟨fit.push.1, fit.push.2, fit.push.3⟩, ⟨fit.count.1, fit.count.2, fit.count.3⟩,
      fit.places, fit.framework, fun pt sels e => by cases e; exact count⟩
  · exact BuildReturns.pure (same ▸ fit)

/-- Each run of the bus selectors at a point of any length keeps the fit of the placements at points of `n`
coordinates. -/
theorem busSelectors_fit {P : Placements} {n : Nat} (fit : SelectorsFit P n) (side : Nat) (point : List Val) :
    BuildReturns ((Placements.busSelectors side point).run P) (fun r => SelectorsFit r.2 n) := by
  unfold Placements.busSelectors
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · split
    · exact BuildReturns.pure fit
    · exact selectors_fit fit side point _ fun h => h.1
  · exact selectors_fit fit side point _ fun h => h.1

/-- The bus selectors of bounded placements whose lookups succeed at points of `n` coordinates read as the selectors
of the stock sides of `lc` where the placements read as those of `lc`. -/
theorem selectorReadsFit {code : List K} {m : Nat} {rows : List Nat} (lc : Layout)
    (built : buildLayout code m rows = some lc) (n : Nat) :
    SelectorReads (fun P s => PlacementsBound P s ∧ SelectorsFit P n)
      (fun w P => ∃ value, PlacementsReads w value P lc) lc where
  checked side point hside hs hinv hp :=
    ⟨fun run =>
      let ⟨ht, st, ⟨h₀, h₁, bound⟩, r⟩ := ((selectorReads lc built).checked side point hside hs hinv.1 hp).check run
      ⟨ht, st, ⟨h₀, h₁, bound, (busSelectors_fit hinv.2 side point).run run⟩, r⟩⟩
  grow h g := ⟨h.1.grow g, h.2⟩

end VerifierCircuit.Proof
