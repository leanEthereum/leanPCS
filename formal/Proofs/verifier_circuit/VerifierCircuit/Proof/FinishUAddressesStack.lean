module

public import VerifierCircuit.Proof.WalkOffsets
public import VerifierCircuit.Proof.KeccakClaims
public import Spec.VerifierCircuit.Universal.Counts

/-! # The least values of the one-hots of the walk of a range

Each run of `Universal.readAnnounced` gives a stack one-hot whose least value is at least
`LeanVM.Parameters.Whir.minLogStack` (`readAnnouncedU_stackLow`), and one table one-hot for each table, whose least
    value is
the height of the table in `r.low` and which has an entry (`readAnnouncedU_heights`, `HeightsOf.positive`). The least
value of `logSize` is the log of the least total, at least the floor (`logSize_low`), and `Stacking.new` takes the
stack one-hot from `logSize` at the floor `minLogStack`. So the mask of the stack starts with a constant one, which the
out-of-domain sample needs.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables)
open LeanVM.Parameters.Whir (minLogStack)

/-- The least value of the one-hot of each run of `logSize` is the log of the least total, at least the floor. -/
theorem logSize_low (total : Universal.Total) (floor : Nat) :
    BuildReturns (Universal.logSize total floor) (fun p => p.1.low = max floor (log2Ceil total.low)) := by
  unfold Universal.logSize
  dsimp only
  exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.pure rfl

/-- The stack one-hot of each run of `Stacking.new` has its least value at least `minLogStack`. -/
theorem Stacking.new_stackLow (memory : OneHot) (heights : List OneHot) (l : Layout) :
    BuildReturns (Universal.Stacking.new memory heights l) (fun st => minLogStack ≤ st.stack.low) := by
  unfold Universal.Stacking.new
  dsimp only
  exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    (logSize_low _ _).bind fun _ low => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
      BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
        BuildReturns.skip _ fun _ => BuildReturns.pure (low ▸ le_max_left _ _)

/-- The stack one-hot of each run of `Counts.new` has its least value at least `minLogStack`. -/
theorem Counts.new_stackLow (memory : OneHot) (heights : List OneHot) (rate : OneHot) (l : Layout) :
    BuildReturns (Universal.Counts.new memory heights rate l) (fun c => minLogStack ≤ c.stacking.stack.low) := by
  unfold Universal.Counts.new
  exact (Stacking.new_stackLow _ _ _).bind fun _ low => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    BuildReturns.pure low

/-- The one-hot of each run of `OneHot.new` has the least value `low` and an entry. -/
theorem OneHot.new_shape (low high value : Nat) :
    BuildReturns (OneHot.new low high value) (fun o => o.low = low ∧ o.entries ≠ []) := by
  unfold OneHot.new
  dsimp only
  exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    BuildReturns.bind ⟨fun run => eqKernel_size _ run⟩ fun entries size => BuildReturns.skip _ fun _ =>
      BuildReturns.pure ⟨rfl, by rw [Ne, List.take_eq_nil_iff, ← List.length_eq_zero_iff, size]; simp⟩

/-- The table one-hots of the range. The one-hot of each table has its height in `r.low` as its least value, and an
entry. -/
abbrev HeightsOf (r : Universal.Range) (heights : List OneHot) : Prop :=
  List.Forall₂ (fun t (o : OneHot) => o.low = r.low.tableLogHeights[t]! ∧ o.entries ≠ []) (List.range tables.length)
    heights

/-- A table whose height in `r.low` is positive gives a table one-hot with a positive least value and an entry. -/
theorem HeightsOf.positive {r : Universal.Range} {heights : List OneHot} (h : HeightsOf r heights) {t : Nat}
    (ht : t < tables.length) (pos : 0 < r.low.tableLogHeights[t]!) :
    ∃ o ∈ heights, 0 < o.low ∧ 0 < o.entries.length := by
  have len : t < heights.length := h.length_eq ▸ (List.length_range ▸ ht)
  obtain ⟨low, entries⟩ := h.get (by simpa using ht) len
  refine ⟨_, List.get_mem heights ⟨t,len⟩, ?_, List.length_pos_iff.mpr entries⟩
  rw [low]
  simpa using pos

private theorem mapM_forall₂ {α β : Type} {f : α → Walk β} {R : α → β → Prop} (xs : List α)
    (each : ∀ x, WalkReturns (f x) (R x)) : WalkReturns (xs.mapM f) (List.Forall₂ R xs) := by
  induction xs with
  | nil => exact WalkReturns.pure .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (each x).bind fun _ h => ih.bind fun _ hs => WalkReturns.pure (.cons h hs)

/-- `readAnnounced` returns the counts of `Counts.new` at the table one-hots of the range, on both branches. -/
private theorem announced_counts (l : Layout) (r : Universal.Range) {Q : Universal.Counts → Prop}
    (counts : ∀ memory heights rate, HeightsOf r heights →
      BuildReturns (Universal.Counts.new memory heights rate l) Q) :
    WalkReturns (Universal.readAnnounced l r) (fun x => Q x.1) := by
  unfold Universal.readAnnounced
  refine WalkReturns.skip _ fun _ => WalkReturns.skip _ fun found => ?_
  split
  rotate_left
  refine WalkReturns.skip _ fun _ => ?_
  all_goals refine WalkReturns.skip _ fun _ => WalkReturns.skip _ fun memory => WalkReturns.skip _ fun rate => ?_
  all_goals exact (mapM_forall₂ _ fun _ => (OneHot.new_shape _ _ _).liftWalk).bind fun heights h =>
    WalkReturns.skip _ fun _ => (counts memory heights rate h).liftWalk.bind fun _ hx => WalkReturns.pure hx

/-- The stack one-hot of each run of `readAnnounced` has its least value at least `minLogStack`. -/
theorem readAnnouncedU_stackLow (l : Layout) (r : Universal.Range) :
    WalkReturns (Universal.readAnnounced l r) (fun x => minLogStack ≤ x.1.stacking.stack.low) :=
  announced_counts l r fun _ _ _ _ => Counts.new_stackLow _ _ _ _

/-- Each run of `readAnnounced` gives one table one-hot for each table, whose least value is the height of the table in
`r.low` and which has an entry. -/
theorem readAnnouncedU_heights (l : Layout) (r : Universal.Range) :
    WalkReturns (Universal.readAnnounced l r) (fun x => HeightsOf r x.1.heights) := by
  refine announced_counts l r (Q := fun c => HeightsOf r c.heights) fun memory heights rate h => ?_
  unfold Universal.Counts.new
  exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.pure h

end VerifierCircuit.Proof
