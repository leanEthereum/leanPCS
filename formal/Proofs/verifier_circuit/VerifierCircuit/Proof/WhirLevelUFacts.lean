module

public import VerifierCircuit.Proof.WhirLevelUFactsHeight
public import VerifierCircuit.Proof.WhirLevelULadderOf
import VerifierCircuit.Proof.WhirLevelUHints
import VerifierCircuit.Proof.SizesULogReplay

/-! # The ladder facts of the size gadget

Each run of the size gadget `Universal.readAnnounced` gives a ladder with the one-hots of the stacking and the rate,
a rate hint in its one-hot, a stack log hint at most its largest value and level-0 lanes of at most `2^initialFold`
words, for any hints (`readAnnouncedU_ladder`). With the bounds and the shape of the ladder from
`readAnnouncedU_stock`, these are the ladder facts that the records of WHIR on the pool take
(`readAnnouncedU_recordable`). The bounds of the cells hold in each larger builder (`LadderCells.grow`). Where the stack
log hint is at least its least value, the tree height hint of each level of the stock ladder of the hints is its stock
tree height, which holds at the honest run (`readAnnouncedU_levelHeights`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open LeanVM.Parameters.Whir (initialFold)
open Spec.VerifierCircuit.Universal (Range)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder)

/-- The facts of the ladder of the counts that each run of the size gadget gives for any hints. Where the stack log
hint is at least its least value, the tree height hint of each level of the stock ladder of the hints is its stock tree
height. -/
structure CountsLadder (counts : Universal.Counts) : Prop where
  stack : counts.ladder.stack = counts.stacking.stack
  rate : counts.ladder.rate = counts.rate
  lanes : counts.ladder.lanes = counts.stacking.lanes
  rateHint : counts.rate.low ≤ counts.rate.value ∧ counts.rate.value ≤ counts.rate.high
  stackHint : counts.stacking.stack.value ≤ counts.stacking.stack.high
  lanesHint : counts.stacking.lanes.high ≤ 2 ^ initialFold ∧ counts.stacking.lanes.value ≤ 2 ^ initialFold
  heights : counts.stacking.stack.low ≤ counts.stacking.stack.value →
    ∀ levels, LeanVM.Parameters.Whir.ladder counts.stacking.stack.value counts.rate.value = some levels →
    ∀ i slot, counts.ladder.levels[i]? = some slot → i < levels.length →
      slot.height.value = classHeight ⟨counts.stacking.stack.value, levels⟩ i

/-- The largest value of the one-hot of the level-0 lanes of each run of `Universal.lanes` is at most
`2^initialFold`. -/
theorem lanes_high_le (stack : OneHot) (bits : List Val) (total : Universal.Total) :
    BuildReturns (Universal.lanes stack bits total) (fun o => o.high ≤ 2 ^ initialFold) := by
  unfold Universal.lanes
  dsimp only
  refine (liftM_returns _).bind fun least hleast => (liftM_returns _).bind fun most hmost => ?_
  have leastLe : least ≤ 2 ^ initialFold := by
    have mem := List.min?_mem hleast
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨_, _, rfl⟩ | rfl <;> exact lanes_le _
  have mostLe : most ≤ 2 ^ initialFold := by
    have mem := List.max?_mem hmost
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨_, _, rfl⟩ | rfl <;> exact lanes_le _
  split
  · exact ⟨fun run => (OneHot.new_high run).symm ▸ leastLe⟩
  · refine BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
      BuildReturns.pure ?_
    simp only [OneHot.high, List.length_take, List.length_drop]
    omega

private theorem stacking_returns (memory : OneHot) (heights : List OneHot) (l : Layout) :
    BuildReturns (Universal.Stacking.new memory heights l) (fun st => st.stack.value ≤ st.stack.high ∧
      st.lanes.high ≤ 2 ^ initialFold ∧ st.lanes.value ≤ 2 ^ initialFold) := by
  unfold Universal.Stacking.new
  dsimp only
  exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    (logSize_bounds _ _).bind fun _ stack => BuildReturns.bind (P := fun o => o.high ≤ 2 ^ initialFold ∧
      o.value ≤ 2 ^ initialFold) ⟨fun run => ⟨(lanes_high_le _ _ _).run run, (lanes_value_le _ _ _).run run⟩⟩
      fun _ lanes =>
        BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
          BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.pure ⟨stack.2, lanes⟩

private theorem announcedSize_returns (low high value : Nat) (announced : Val) :
    BuildReturns (announcedSize low high value announced) (fun o => o.low ≤ o.value ∧ o.value ≤ o.high) := by
  unfold announcedSize
  refine BuildReturns.bind ⟨fun run => ?_⟩ fun o h =>
    BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.pure h
  obtain ⟨lowValue, valueHigh, hlow, hvalue, -⟩ := OneHot.new_bounds run
  rw [OneHot.new_high run, hlow, hvalue]
  exact ⟨lowValue, valueHigh⟩

private theorem sizesOf_returns (l : Layout) (r : Range) (announced : List Val) (c : Shape) :
    BuildReturns (sizesOf l r announced c) (fun x => CountsLadder x.1) := by
  unfold sizesOf
  refine BuildReturns.skip _ fun _ => (announcedSize_returns _ _ _ _).bind fun rate hrate =>
    BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => ?_
  simp only [counts_form, bind_assoc, pure_bind]
  refine (stacking_returns _ _ _).bind fun st hst => (ladderOf_heights _ _ _).bind
    fun ladder ⟨hstack, hrateEq, hlanes, hheights⟩ => BuildReturns.pure ⟨hstack, hrateEq, hlanes, hrate, hst.1,
      hst.2, fun low => hheights low hst.1 hrate.1 hrate.2⟩

/-- Each run of the size gadget gives the facts of `CountsLadder` for any hints. -/
theorem readAnnouncedU_ladder (l : Layout) (r : Range) :
    WalkReturns (Universal.readAnnounced l r) (fun x => CountsLadder x.1) := by
  rw [readAnnouncedU_form]
  exact WalkReturns.skip _ fun announced => WalkReturns.skip _ fun c => (sizesOf_returns l r announced c).liftWalk

/-- A ladder with the facts of `LadderShape` has a level. -/
theorem LadderShape.levels_ne {ladder : Ladder} (shape : LadderShape ladder) : ladder.levels ≠ [] := by
  obtain ⟨top, htop, len, -⟩ := shape.top
  have mem : top ∈ ladder.configs.flatten := by
    obtain ⟨row, hrow, htop⟩ := Option.bind_eq_some_iff.mp htop
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getLast? hrow, List.mem_of_getLast? htop⟩
  obtain ⟨r, head, -⟩ := shape.stock top mem
  intro e
  rw [e] at len
  cases h : top.levels with
  | nil => simp [Config.logInvRates, h] at head
  | cons => simp [Config.folds, h] at len

/-- The bounds of the cells of the ladder hold in each larger builder. -/
theorem LadderCells.grow {ladder : Ladder} {b c : Builder} (h : LadderCells ladder b)
    (size : b.values.size ≤ c.values.size) : LadderCells ladder c :=
  ⟨h.1.grow size, h.2.1.grow size, h.2.2.1.grow size, fun slot hs => (h.2.2.2.1 slot hs).grow size,
    listBound_grow h.2.2.2.2 size⟩

/-- The ladder facts that the records of WHIR on the pool take (`OpeningRecordable`) at the end of each run of the size
gadget, for any hints. The premises `lanesPositive` and `inK` are facts of each run of the size gadget, `stackLow` is
the sum bound of `Order.layOut` from the bounds of the kappas, and `active` is the activity of the levels of
`Ladder.new`. -/
theorem readAnnouncedU_recordable {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s b : Builder} {t u : Transcript} (alloc : Allocated s) (ready : Ready t s) {counts : Universal.Counts}
    {rows : List (List Val)} (run : ((Universal.readAnnounced l r).run t).run s = some (((counts, rows), u), b))
    (lanesPositive : 0 < counts.ladder.lanes.high)
    (active : ∀ slot ∈ counts.ladder.levels, slot.active ≠ .constant 0)
    (inK : ∀ slot ∈ counts.ladder.levels, LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x)
    (stackLow : counts.stacking.stack.low ≤ counts.stacking.stack.value) :
    LadderCells counts.ladder b ∧ LadderShape counts.ladder ∧ counts.ladder.levels ≠ [] ∧
      (0 < counts.ladder.lanes.high ∧ counts.ladder.lanes.high ≤ 2 ^ initialFold ∧
        counts.ladder.lanes.value ≤ 2 ^ initialFold) ∧
      (∀ slot ∈ counts.ladder.levels, slot.active ≠ .constant 0) ∧
      (∀ slot ∈ counts.ladder.levels, LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x) ∧
      (counts.ladder.stack.low ≤ counts.ladder.stack.value ∧ counts.ladder.stack.value ≤ counts.ladder.stack.high) ∧
      (counts.ladder.rate.low ≤ counts.ladder.rate.value ∧ counts.ladder.rate.value ≤ counts.ladder.rate.high) := by
  obtain ⟨-, -, -, -, ⟨cells, shape⟩, -⟩ := readAnnouncedU_stock ladderOf_ladderChecked hr alloc ready run
  obtain ⟨hstack, hrate, hlanes, rateHint, stackHint, lanesHint, -⟩ : CountsLadder counts :=
    (readAnnouncedU_ladder l r).run run
  rw [hlanes] at lanesPositive
  rw [hstack, hrate, hlanes]
  exact ⟨cells, shape, shape.levels_ne, ⟨lanesPositive, lanesHint⟩, active, inK, ⟨stackLow, stackHint⟩, rateHint⟩

end VerifierCircuit.Proof
