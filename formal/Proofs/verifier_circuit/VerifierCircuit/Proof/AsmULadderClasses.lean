module

public import VerifierCircuit.Proof.FinishWhirUClassesLevel
public import VerifierCircuit.Proof.WhirLevelUFactsHeight
import VerifierCircuit.Proof.WhirLevelULadderLevel
import VerifierCircuit.Proof.ComposePinsWhirBase

/-! # The copy class facts of the ladder of the size gadget

The tree height of each level of a stock ladder is at least `logN + rate - 15`, and its folds are positive. A kernel
table over the admissible window proves it (`ladder_depth`). The least tree height of level `i` of `Ladder.new` is the
tree height of level `i` of the ladder of the largest stack log, shifted by the least stack log and rate. Each config
has level 0, so the selector of level 0 is the constant one. The least stack log is at least 16 and the least rate is
at least 1. So each run of the size gadget gives a ladder whose level 0 has a fold round with the constant one as its
selector and whose levels have a least tree height of at least 2 (`readAnnouncedU_ladderClasses`), the facts that
`verifyWhirU_classes` takes.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open Spec.VerifierCircuit.Universal (Range)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder bit)

private theorem window_depth : ∀ logN < 31, ∀ rate < 5, ∀ levels ∈ (LeanVM.Parameters.Whir.ladder logN rate).toList,
    ∀ i < levels.length, 0 < (levels.map (·.fold))[i]! ∧
      logN + rate ≤ logN - ((levels.map (·.fold)).take (i + 1)).sum + (levels.map (·.logInvRate))[i]! + 15 := by
  decide +kernel

/-- Each fold of a stock ladder is positive, and the tree height of each level is at least `logN + rate - 15`. -/
theorem ladder_depth {logN rate : Nat} {levels : List LeanVM.Parameters.Whir.Level} (h : LeanVM.Parameters.Whir.ladder
                                                                                      logN rate = some levels) : ∀ i <
                                                                                          levels.length, 0 <
                                                                                              (levels.map (·.fold))[i]!
                                                                                                  ∧
      logN + rate ≤ logN - ((levels.map (·.fold)).take (i + 1)).sum + (levels.map (·.logInvRate))[i]! + 15 := by
  have admissible := admissible_of_ladder h
  unfold LeanVM.Parameters.Whir.Admissible LeanVM.Parameters.Whir.maxLogStack at admissible
  exact window_depth logN (by omega) rate (by omega) levels (by simp [h])

/-- A pick of a value that all configs share is that value. -/
private theorem pick_shared {ladder : Ladder} {value : Config → Val} {v : Val}
    (same : ∀ c ∈ ladder.configs.flatten, value c = v) : BuildReturns (ladder.pick value) (· = v) := by
  refine ⟨fun {s b x} run => ?_⟩
  unfold Universal.Whir.Ladder.pick at run
  obtain ⟨st, u, loop, final⟩ := Pins.Front.build_bind run
  have inv := (Pins.Whir.Ends.loop ladder.configs ([], #[]) _
    (fun _ (st : List (List Val × Val) × Array Val) _ => (∀ q ∈ st.1, q.2 = v) ∧ ∀ y ∈ st.2.toList, y = v)
    ⟨by simp, by simp⟩ ?step).run loop
  case step =>
    rintro pre row rest ⟨rows, atStack⟩ q split ⟨hrows, hat⟩
    have shared : ∀ y ∈ row.map value, y = v := fun y my => by
      obtain ⟨c, mc, rfl⟩ := List.mem_map.mp my
      exact same c (List.mem_flatten.mpr ⟨row, by rw [split]; simp, mc⟩)
    dsimp only
    split
    · rename_i fst selected found
      refine Pins.Whir.Ends.pure ⟨_, rfl, hrows, fun y my => ?_⟩
      rw [Array.toList_push] at my
      rcases List.mem_append.mp my with my | my
      · exact hat y my
      · rw [List.mem_singleton.mp my]
        exact hrows _ (List.mem_of_find?_eq_some found)
    · refine Pins.Whir.Ends.bind (P := fun selected _ => selected = v)
        ⟨fun hrun => OneHot.select_same hrun shared⟩ fun selected _ hsel => Pins.Whir.Ends.pure ⟨_, rfl, ?_, ?_⟩
      · intro q' mq'
        rcases List.mem_append.mp mq' with mq' | mq'
        · exact hrows q' mq'
        · rw [List.mem_singleton.mp mq']
          exact hsel
      · intro y my
        rw [Array.toList_push] at my
        rcases List.mem_append.mp my with my | my
        · exact hat y my
        · rw [List.mem_singleton.mp my]
          exact hsel
  exact OneHot.select_same final inv.2

/-- A level that each config has is active, and its least tree height is the tree height of the level in the ladder
of the largest stack log, shifted by the least stack log and rate. -/
private theorem level_classes (ladder : Ladder) (i : Nat) (heights : List Val) :
    BuildReturns (ladder.level i heights) (fun slot =>
      ((∀ c ∈ ladder.configs.flatten, i < c.folds.length) → slot.active = .constant 1) ∧
      ∀ top, ladder.top = some top → slot.height.low =
        classHeight top i + ladder.stack.low + ladder.rate.low - (top.logN + top.logInvRates[0]!)) := by
  unfold Ladder.level
  dsimp only
  refine (liftM_returns _).bind fun top htop => BuildReturns.skip _ fun _ => ?_
  refine BuildReturns.bind (P := fun active =>
    (∀ c ∈ ladder.configs.flatten, i < c.folds.length) → active = .constant 1) ?_ fun active hactive => ?_
  · by_cases has : ∀ c ∈ ladder.configs.flatten, i < c.folds.length
    · exact (pick_shared fun c hc => by simp [bit, has c hc]).imp fun _ h _ => h
    · exact ⟨fun _ h => absurd h has⟩
  repeat refine BuildReturns.skip _ fun _ => ?_
  exact BuildReturns.pure ⟨hactive, fun top' htop' => by
    obtain rfl := Option.some.inj (htop'.symm.trans htop)
    rfl⟩

/-- Each run of `Ladder.new` keeps its configs and has the top config. A level that each config has is active, and
the least tree height of each level is that of `level_classes`. -/
private theorem new_classes (stack rate lanes : OneHot) (configs : List (List Config)) :
    BuildReturns (Ladder.new stack rate lanes configs) (fun ladder => ladder.configs = configs ∧
      ∃ top, ladder.top = some top ∧ ladder.levels.length = top.folds.length ∧ ∀ i slot,
        ladder.levels[i]? = some slot → ((∀ c ∈ configs.flatten, i < c.folds.length) → slot.active = .constant 1) ∧
          slot.height.low = classHeight top i + stack.low + rate.low - (top.logN + top.logInvRates[0]!)) := by
  unfold Ladder.new
  dsimp only
  refine BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    BuildReturns.skip _ fun heights => (liftM_returns _).bind fun top htop => ?_
  refine (mapM_returns₂ _ fun i => level_classes _ i heights).bind fun levels hlevels =>
    BuildReturns.skip _ fun _ => BuildReturns.pure ⟨rfl, top, htop, by simpa using hlevels.length_eq.symm,
      fun i slot hslot => ?_⟩
  obtain ⟨j, hj, facts⟩ := forall₂_getElem? hlevels.flip hslot
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem_range] at facts
  exact ⟨facts.1, facts.2 top htop⟩

/-- Each run of `ladderOf` gives a ladder whose level 0 has a fold round with the constant one as its selector, and
whose levels have the least tree height at least 2. -/
private theorem ladderOf_classes (stack rate lanes : OneHot) :
    BuildReturns (ladderOf stack rate lanes)
      (fun ladder => FoldsAt ladder 0 ∧ ∀ slot ∈ ladder.levels, 2 ≤ slot.height.low) := by
  unfold ladderOf
  refine (mapM_returns₂ _ fun k => mapM_returns₂ (R := fun r (c : Config) =>
      c.logN = k ∧ LeanVM.Parameters.Whir.ladder k r = some c.levels) _ fun r =>
    (liftM_returns _).bind fun levels h => BuildReturns.pure ⟨rfl, h⟩).bind fun configs grid => ?_
  refine (new_classes stack rate lanes configs).imp fun ladder ⟨hconfigs, top, htop, hlen, hlevels⟩ => ?_
  have stock : ∀ c ∈ configs.flatten, ∃ r, LeanVM.Parameters.Whir.ladder c.logN r = some c.levels := by
    intro c hc
    obtain ⟨row, hrow, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨k, -, cells⟩ := forall₂_mem grid hrow
    obtain ⟨r, -, hlogN, hl⟩ := forall₂_mem cells hc
    exact ⟨r, hlogN ▸ hl⟩
  obtain ⟨row, hrow, topRow⟩ := Option.bind_eq_some_iff.mp htop
  rw [hconfigs] at hrow
  have rowMem := List.mem_of_getLast? hrow
  have topMem := List.mem_of_getLast? topRow
  obtain ⟨k, -, cells⟩ := forall₂_mem grid rowMem
  have stackPos : 0 < stack.high + 1 - stack.low := by
    have := grid.length_eq
    have := List.length_pos_of_mem rowMem
    simp only [List.length_range'] at *
    omega
  have ratePos : 0 < rate.high + 1 - rate.low := by
    have := cells.length_eq
    have := List.length_pos_of_mem topMem
    simp only [List.length_range'] at *
    omega
  obtain ⟨row₀, -, cells₀⟩ := forall₂_getElem? grid (List.getElem?_range' stackPos)
  obtain ⟨c₀, -, -, low₀⟩ := forall₂_getElem? cells₀ (List.getElem?_range' ratePos)
  have lows := admissible_of_ladder low₀
  unfold LeanVM.Parameters.Whir.Admissible LeanVM.Parameters.Whir.minLogStack at lows
  obtain ⟨R, hR⟩ := stock top (List.mem_flatten.mpr ⟨row, rowMem, topMem⟩)
  have depth := ladder_depth hR
  have rate₀ : top.logInvRates[0]! = R := getElem!_zero_of_head? (ladder_stock hR).1
  refine ⟨⟨fun slot hslot => (hlevels 0 slot hslot).1 fun c hc => ?_, fun top' htop' count hcount => ?_⟩,
    fun slot hslot => ?_⟩
  · obtain ⟨r, hr⟩ := stock c hc
    have head := (ladder_stock hr).1
    cases e : c.levels with
    | nil => simp [e] at head
    | cons => simp [Config.folds, e]
  · rw [Option.some.inj (htop'.symm.trans htop)] at hcount
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hcount
    have pos := (depth 0 (by simpa [Config.folds] using lt)).1
    change 0 < top.folds[0]! at pos
    rwa [getElem!_pos top.folds 0 lt] at pos
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hslot
    have lt : i < top.levels.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simpa [hlen, Config.folds] using this
    have height := (depth i lt).2
    have low := (hlevels i slot hi).2
    have e : classHeight top i = top.logN - ((top.levels.map (·.fold)).take (i + 1)).sum +
      (top.levels.map (·.logInvRate))[i]! := rfl
    rw [rate₀, e] at low
    omega

/-- Each run of the size gadget gives a ladder whose level 0 has a fold round with the constant one as its selector,
and whose levels have one tree height or a least tree height of at least 2, for any hints. -/
theorem readAnnouncedU_ladderClasses (l : Layout) (r : Range) :
    WalkReturns (Universal.readAnnounced l r) (fun x => FoldsAt x.1.ladder 0 ∧
      ∀ slot ∈ x.1.ladder.levels, slot.counts.length ≤ 1 ∨ 2 ≤ slot.height.low) := by
  rw [readAnnouncedU_form]
  refine WalkReturns.skip _ fun announced => WalkReturns.skip _ fun c => BuildReturns.liftWalk ?_
  unfold sizesOf
  refine BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ =>
    BuildReturns.skip _ fun _ => ?_
  simp only [counts_form, bind_assoc, pure_bind]
  exact BuildReturns.skip _ fun _ => (ladderOf_classes _ _ _).bind fun _ h =>
    BuildReturns.pure ⟨h.1, fun slot m => .inr (h.2 slot m)⟩

end VerifierCircuit.Proof
