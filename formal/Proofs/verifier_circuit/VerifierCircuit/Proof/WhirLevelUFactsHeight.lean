module

public import VerifierCircuit.Proof.WhirLevelU
public import VerifierCircuit.Proof.WhirLevelULadderTable
public import VerifierCircuit.Proof.SizesUAnnounced
public import VerifierCircuit.Proof.WalkOffsets
import VerifierCircuit.Proof.WalkOffsetRounds
import VerifierCircuit.Proof.SizesUStacking
import VerifierCircuit.Proof.WhirLevelULadderLevel

/-! # The tree height hints of the ladder

The tree height hint of each level of `Ladder.new` is the tree height of the level in the ladder of the largest stack
log, shifted by the hints of the stack log and the rate. In `ladderOf` each config is the stock ladder of its stack log
and rate, so where the hints lie in their one-hots, the tree height hint of each level of the stock ladder of the
hints is its stock tree height (`ladderOf_heights`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder)

/-- A run of a lifted optional value returns the value. -/
theorem liftM_returns {α : Type} (o : Option α) : BuildReturns (liftM o : Build α) (fun a => o = some a) :=
  ⟨fun run => liftM_run run⟩

theorem mapM_returns₂ {α β : Type} {f : α → Build β} {R : α → β → Prop} (xs : List α)
    (each : ∀ x, BuildReturns (f x) (R x)) : BuildReturns (xs.mapM f) (List.Forall₂ R xs) := by
  induction xs with
  | nil => exact BuildReturns.pure .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (each x).bind fun _ h => ih.bind fun _ hs => BuildReturns.pure (.cons h hs)

private theorem level_value (ladder : Ladder) (i : Nat) (heights : List Val) :
    BuildReturns (ladder.level i heights) (fun slot => ∀ top, ladder.top = some top →
      slot.height.value = classHeight top i + ladder.stack.low + ladder.rate.low -
        (top.logN + top.logInvRates[0]!) + ladder.stack.value - ladder.stack.low + ladder.rate.value -
        ladder.rate.low) := by
  unfold Ladder.level
  dsimp only
  refine (liftM_returns _).bind fun top htop => ?_
  repeat refine BuildReturns.skip _ fun _ => ?_
  exact BuildReturns.pure fun top' htop' => by
    obtain rfl := Option.some.inj (htop'.symm.trans htop)
    rfl

/-- Each run of `Ladder.new` keeps its one-hots and configs. The tree height hint of each level is the tree height of
the level in the ladder of the largest stack log, shifted by the hints of the stack log and the rate. -/
theorem Ladder.new_heights (stack rate lanes : OneHot) (configs : List (List Config)) :
    BuildReturns (Ladder.new stack rate lanes configs) (fun ladder => ladder.stack = stack ∧ ladder.rate = rate ∧
      ladder.lanes = lanes ∧ ladder.configs = configs ∧
      ∀ i slot, ladder.levels[i]? = some slot → ∀ top, ladder.top = some top →
        slot.height.value = classHeight top i + stack.low + rate.low - (top.logN + top.logInvRates[0]!) +
          stack.value - stack.low + rate.value - rate.low) := by
  unfold Ladder.new
  dsimp only
  refine BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    BuildReturns.skip _ fun heights => BuildReturns.skip _ fun _ => ?_
  refine (mapM_returns₂ _ fun i => level_value _ i heights).bind fun levels hlevels =>
    BuildReturns.skip _ fun _ => BuildReturns.pure ⟨rfl, rfl, rfl, rfl, fun i slot hslot top htop => ?_⟩
  obtain ⟨j, hj, value⟩ := forall₂_getElem? hlevels.flip hslot
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  simpa using value top htop

/-- Each run of `ladderOf` keeps its one-hots. Where the hints of the stack log and the rate lie in their one-hots,
the tree height hint of each level of the stock ladder of the hints is its stock tree height. -/
theorem ladderOf_heights (stack rate lanes : OneHot) :
    BuildReturns (ladderOf stack rate lanes) (fun ladder =>
      ladder.stack = stack ∧ ladder.rate = rate ∧ ladder.lanes = lanes ∧
      (stack.low ≤ stack.value → stack.value ≤ stack.high → rate.low ≤ rate.value → rate.value ≤ rate.high →
        ∀ levels, LeanVM.Parameters.Whir.ladder stack.value rate.value = some levels →
        ∀ i slot, ladder.levels[i]? = some slot → i < levels.length →
          slot.height.value = classHeight ⟨stack.value, levels⟩ i)) := by
  unfold ladderOf
  refine (mapM_returns₂ _ fun k => mapM_returns₂ (R := fun r (c : Config) =>
      c.logN = k ∧ LeanVM.Parameters.Whir.ladder k r = some c.levels) _ fun r =>
    (liftM_returns _).bind fun levels h => BuildReturns.pure ⟨rfl, h⟩).bind fun configs grid => ?_
  refine (Ladder.new_heights stack rate lanes configs).imp fun ladder ⟨hstack, hrate, hlanes, hconfigs, hvalue⟩ =>
    ⟨hstack, hrate, hlanes, ?_⟩
  intro sl sh rl rh levels hlevels i slot hslot hi
  have ns : 0 < stack.high + 1 - stack.low := by omega
  have nr : 0 < rate.high + 1 - rate.low := by omega
  have configsLen : configs.length = stack.high + 1 - stack.low := by simpa using grid.length_eq.symm
  obtain ⟨row₀, hrow₀, cells₀⟩ := forall₂_getElem? grid (List.getElem?_range' ns)
  obtain ⟨c₀, -, -, low⟩ := forall₂_getElem? cells₀ (List.getElem?_range' nr)
  have lows := admissible_of_ladder low
  obtain ⟨row, hrow, cells⟩ := forall₂_getElem? grid (List.getElem?_range' (show stack.high - stack.low < _ by omega))
  have rowLen : row.length = rate.high + 1 - rate.low := by simpa using cells.length_eq.symm
  obtain ⟨top, htopAt, htlogN, htop⟩ :=
    forall₂_getElem? cells (List.getElem?_range' (show rate.high - rate.low < _ by omega))
  have topAt : ladder.top = some top := by
    unfold Ladder.top
    rw [hconfigs, List.getLast?_eq_getElem?, configsLen, show stack.high + 1 - stack.low - 1 = stack.high - stack.low
      by omega, hrow]
    change row.getLast? = some top
    rw [List.getLast?_eq_getElem?, rowLen, show rate.high + 1 - rate.low - 1 = rate.high - rate.low by omega, htopAt]
  obtain ⟨logN, topLevels⟩ := top
  simp only at htlogN htop
  rw [show stack.low + 1 * (stack.high - stack.low) = stack.high by omega] at htlogN htop
  rw [show rate.low + 1 * (rate.high - rate.low) = rate.high by omega] at htop
  subst htlogN
  obtain ⟨isPrefix, below⟩ := ladder_stockBelow sh hlevels htop
  have hi' : i < topLevels.length := by
    have := (List.isPrefixOf_iff_prefix.mp isPrefix).length_le
    simp only [List.length_map] at this
    omega
  obtain ⟨head, -, facts⟩ := ladder_stock htop
  have stockTop := (facts i hi').2.2.1
  have shift := below i hi
  have rate₀ : (Config.logInvRates ⟨stack.high, topLevels⟩)[0]! = rate.high := getElem!_zero_of_head? head
  have value := hvalue i slot hslot _ topAt
  rw [rate₀] at value
  unfold LeanVM.Parameters.Whir.Admissible LeanVM.Parameters.Whir.minLogStack at lows
  change slot.height.value = stack.value - ((levels.map (·.fold)).take (i + 1)).sum +
    (levels.map (·.logInvRate))[i]!
  change slot.height.value = stack.high - ((topLevels.map (·.fold)).take (i + 1)).sum +
    (topLevels.map (·.logInvRate))[i]! + stack.low + rate.low - (stack.high + rate.high) + stack.value - stack.low +
    rate.value - rate.low at value
  omega

end VerifierCircuit.Proof
