module

public import VerifierCircuit.Proof.WhirLevelU
public import VerifierCircuit.Proof.WalkOffsetRounds
import VerifierCircuit.Proof.SizesULogReplay
import Batteries.Control.Lemmas

/-! # The bounds of the hints of the WHIR ladder

The level-0 lanes of each run of `Universal.lanes` are at most `2^initialFold` (`lanes_value_le`), and the ladder of
the largest stack log starts with the fold `initialFold` (`LadderShape.top_fold`). So the row of level 0 fits its leaf
(`LadderShape.lanes_fits`). The stack log of each run of `logSize` lies in its one-hot where the total is at least its
least value (`logSize_bounds`). The largest tree height of each level is below 64 (`LadderShape.height_high_lt`), and
where the stack log and the rate lie in their one-hots, the tree height hint of each level is below 64 too
(`LadderShape.height_value_lt`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder)
open LeanVM.Parameters.Whir (initialFold)

private theorem guard_returns {p : Prop} [Decidable p] {α : Type} (g : Unit → Build α) :
    BuildReturns (guard p >>= g) (fun _ => p) :=
  ⟨fun {s b x} run => by
    by_contra h
    simp [guard, h, StateT.run_failure] at run⟩

private theorem exponentBits_lt (power : Val) (exponent start stop : Nat) :
    BuildReturns (Universal.exponentBits power exponent start stop) (fun _ => exponent < 2 ^ stop) := by
  unfold Universal.exponentBits Universal.hints
  refine BuildReturns.skip _ fun _ => ?_
  split
  · exact BuildReturns.skip _ fun _ => (guard_returns _).imp fun _ h => h.1
  · simp only [bind_assoc]
    exact (guard_returns _).imp fun _ h => h.1

private theorem foldlM_length {α γ : Type} {f : List γ × Val → α → Build (List γ × Val)}
    (step : ∀ v x, BuildReturns (f v x) (fun r => r.1.length = v.1.length + 1)) (xs : List α) (a : List γ × Val) :
    BuildReturns (xs.foldlM f a) (fun r => r.1.length = a.1.length + xs.length) := by
  induction xs generalizing a with
  | nil => exact BuildReturns.pure rfl
  | cons x xs ih =>
    exact (step a x).bind fun r hr => (ih r).imp fun _ h => by simp only [List.length_cons] at h ⊢; omega

/-- The level-0 lanes of each run of `Universal.lanes` are at most `2^initialFold`. -/
theorem lanes_value_le (stack : OneHot) (bits : List Val) (total : Universal.Total) :
    BuildReturns (Universal.lanes stack bits total) (fun o => o.value ≤ 2 ^ initialFold) := by
  unfold Universal.lanes
  dsimp only
  refine BuildReturns.skip _ fun least => BuildReturns.skip _ fun most => ?_
  split
  · exact ⟨fun run => (OneHot.new_bounds run).2.2.2.1 ▸ lanes_le _⟩
  · exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
      BuildReturns.pure (lanes_le _)

/-- The stack log of each run of `logSize` is at most the largest value of its one-hot, and at least its least value
where the total is at least its least value. -/
theorem logSize_bounds (total : Universal.Total) (floor : Nat) :
    BuildReturns (Universal.logSize total floor)
      (fun p => (total.low ≤ total.value → p.1.low ≤ p.1.value) ∧ p.1.value ≤ p.1.high) := by
  have mono : ∀ {a b : Nat}, a ≤ b → log2Ceil a ≤ log2Ceil b := fun h =>
    (log2Ceil_le _ _).mpr (h.trans ((log2Ceil_le _ _).mp (Nat.le_refl _)))
  unfold Universal.logSize
  dsimp only
  refine BuildReturns.skip _ fun _ => (exponentBits_lt _ _ _ _).bind fun _ fits => ?_
  refine (foldlM_length (fun _ _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    BuildReturns.skip _ fun _ => BuildReturns.pure (by simp)) _ _).bind fun ⟨below, _⟩ length => ?_
  refine BuildReturns.skip _ fun first => ⟨fun {s b} {x} run => ?_⟩
  obtain ⟨⟨entries, c⟩, mapped, rest⟩ := Option.bind_eq_some_iff.mp run
  cases rest
  have entriesLength := mapM_run_length _ _ mapped
  simp only [List.length_zip, List.length_tail, List.length_append, List.length_singleton,
    List.length_reverse, List.length_range',
    List.length_nil] at length entriesLength
  have below : total.value ≤ 2 ^ max floor (log2Ceil total.high) := by omega
  have value := (log2Ceil_le _ _).mpr below
  refine ⟨fun low => max_le_max_left _ (mono low), ?_⟩
  simp only [OneHot.high, List.length_cons]
  omega

/-- The ladder of the largest stack log starts with the fold `initialFold`. -/
theorem LadderShape.top_fold {ladder : Ladder} (shape : LadderShape ladder) {top : Config}
    (htop : ladder.top = some top) : top.folds[0]! = initialFold := by
  have mem : top ∈ ladder.configs.flatten := by
    obtain ⟨row, hrow, htop⟩ := Option.bind_eq_some_iff.mp htop
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getLast? hrow, List.mem_of_getLast? htop⟩
  obtain ⟨r, -, hladder⟩ := shape.stock top mem
  unfold Whir.ladder at hladder
  split_ifs at hladder
  dsimp only at hladder
  split_ifs at hladder with equal
  have levels := Option.some.inj hladder
  revert equal levels
  generalize (Whir.queryTable.getD (r - 1) []).getD (top.logN - Whir.minLogStack) [] = queries
  intro equal levels
  cases queries with
  | nil => simp [Whir.ladderShape] at equal
  | cons q qs => simp [← levels, Config.folds, Whir.ladderShape]

/-- The level-0 lanes fit the leaf of level 0 of the ladder of the largest stack log. -/
theorem LadderShape.lanes_fits {ladder : Ladder} (shape : LadderShape ladder)
    (lanes : ladder.lanes.value ≤ 2 ^ initialFold) :
    ∀ top, ladder.top = some top → ladder.lanes.value ≤ 2 ^ top.folds[0]! :=
  fun _ htop => (shape.top_fold htop).symm ▸ lanes

end VerifierCircuit.Proof
