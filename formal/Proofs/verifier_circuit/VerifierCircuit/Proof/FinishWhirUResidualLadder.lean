module

public import VerifierCircuit.Proof.WhirLevelULadderOf
import VerifierCircuit.Proof.WhirLevelULadderActive
import VerifierCircuit.Proof.WhirLadderUPins
import Batteries.Control.Lemmas

/-! # The level of the ladder that writes the whole residual

A mask of `Ladder.masks` picks `bit (j < count c)` below the largest count, which is the count of some config. So each
mask is 1 at that config and, by a stack one-hot of separate cells, not the constant 0 (`masks_nonzero`). The round
masks of `Ladder.new` count the final variables of the config with the most, and the last selector of the last level of
that config is 1 at it (`Ladder.new_residual`). With the facts of `LadderShape`, that level has a last selector that is
not the constant 0, block masks that are not the constant 0 and a block for each four residual entries
(`readAnnouncedU_residualLevel`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open Spec.VerifierCircuit.Universal (Range)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level bit)

/-- Each mask of `Ladder.masks` is not the constant 0, where the configs of a row have one count and the stack one-hot
has separate cells. -/
private theorem masks_nonzero {ladder : Ladder} {count : Config → Option Nat} {s t : Builder} {xs : List Val}
    (run : (ladder.masks count).run s = some (xs, t)) (size : s.parent.size = s.values.size)
    (cells : OneHot.SeparateCells ladder.stack) (bound : OneHotBound ladder.stack s)
    (rows : ∀ row ∈ ladder.configs, ∀ c ∈ row, ∀ c' ∈ row, count c = count c') : ∀ x ∈ xs, x ≠ .constant 0 := by
  unfold Universal.Whir.Ladder.masks at run
  dsimp only at run
  generalize hL : (ladder.configs.flatten.filterMap count).max?.getD 0 = L at run
  refine mapM_each (s₀ := s) (P := fun x : Val => x ≠ .constant 0) (fun _ => Pins.Whir.Ladder.pick_quiet _ _)
    (fun j mj {u y v} hrun usize ule => ?_) run size (Nat.le_refl _)
  have pos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le j) (List.mem_range.mp mj)
  obtain ⟨c, mc, hc⟩ : ∃ c ∈ ladder.configs.flatten, count c = some L := by
    cases hm : (ladder.configs.flatten.filterMap count).max? with
    | none => rw [hm] at hL; simp at hL; omega
    | some m =>
      rw [hm, Option.getD_some] at hL
      subst hL
      exact List.mem_filterMap.mp (List.max?_mem hm)
  obtain ⟨row, mrow, mc⟩ := List.mem_flatten.mp mc
  rcases Ladder.pick_bits hrun usize cells (bound.grow ule)
      (fun row mrow c mc c' mc' => by rw [rows row mrow c mc c' mc'])
      (fun _ _ _ _ => bit_constant_cases _) ⟨row, mrow, c, mc, by simp [bit, hc, List.mem_range.mp mj]⟩ with h | h <;>
    intro e <;> rw [e] at h
  · exact zero_ne_one (Val.mk.inj h).2
  · simp [Val.constant] at h

/-- The number of masks of `Ladder.masks` is the largest count. -/
private theorem masks_length {ladder : Ladder} {count : Config → Option Nat} {s t : Builder} {xs : List Val}
    (run : (ladder.masks count).run s = some (xs, t)) (size : s.parent.size = s.values.size) :
    xs.length = (ladder.configs.flatten.filterMap count).max?.getD 0 := by
  unfold Universal.Whir.Ladder.masks at run
  dsimp only at run
  have h := mapM_forall₂_quiet (s₀ := s) (R := fun _ _ => True) (fun _ => Pins.Whir.Ladder.pick_quiet _ _)
    (fun _ _ {_ _ _} _ _ _ => trivial) run size (Nat.le_refl _)
  simpa using h.length_eq.symm

/-- The block masks of a level are not the constant 0, and its last selector is not the constant 0 where it is the
last level of some config, by a stack one-hot of separate cells and rows of one stack log and one folds list. -/
private theorem Ladder.level_residual {ladder : Ladder} {i : Nat} {heights : List Val} {s t : Builder} {slot : Level}
    (run : (ladder.level i heights).run s = some (slot, t)) (size : s.parent.size = s.values.size)
    (cells : OneHot.SeparateCells ladder.stack) (bound : OneHotBound ladder.stack s)
    (rows : ∀ row ∈ ladder.configs, ∀ c ∈ row, ∀ c' ∈ row, c.logN = c'.logN ∧ c.folds = c'.folds) :
    (∀ x ∈ slot.blocks, x ≠ .constant 0) ∧
      ((∃ c ∈ ladder.configs.flatten, i + 1 = c.folds.length) → slot.last ≠ .constant 0) := by
  unfold Universal.Whir.Ladder.level at run
  dsimp only at run
  obtain ⟨_, u1, h1, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u2, h2, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u3, h3, run⟩ := Pins.Front.build_bind run
  obtain ⟨lastBit, u4, h4, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u5, h5, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u6, h6, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u7, h7, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u8, h8, run⟩ := Pins.Front.build_bind run
  obtain ⟨blocks, u9, h9, run⟩ := Pins.Front.build_bind run
  cases run
  obtain ⟨size1, le1⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h1 size) size
  obtain ⟨size2, le2⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h2 size1) size1
  obtain ⟨size3, le3⟩ := quiet_values (Pins.Whir.Ladder.pick_quiet _ _ h3 size2) size2
  obtain ⟨size4, le4⟩ := quiet_values (Pins.Whir.Ladder.pick_quiet _ _ h4 size3) size3
  obtain ⟨size5, le5⟩ := quiet_values (Pins.Whir.Ladder.pick_quiet _ _ h5 size4) size4
  obtain ⟨size6, le6⟩ := quiet_values (Pins.Whir.Ladder.masks_quiet _ _ h6 size5) size5
  obtain ⟨size7, le7⟩ := quiet_values (Pins.Whir.Ladder.masks_quiet _ _ h7 size6) size6
  obtain ⟨size8, le8⟩ := quiet_values (Pins.Whir.Ladder.masks_quiet _ _ h8 size7) size7
  have le := le1.trans (le2.trans (le3.trans (le4.trans (le5.trans (le6.trans (le7.trans le8))))))
  refine ⟨masks_nonzero h9 size8 cells (bound.grow le) fun row mrow c mc c' mc' => ?_,
    fun ⟨c, mc, hc⟩ (e : lastBit = .constant 0) => ?_⟩
  · obtain ⟨e1, e2⟩ := rows row mrow c mc c' mc'
    simp only [e1, e2]
  · obtain ⟨row, mrow, mc⟩ := List.mem_flatten.mp mc
    rcases Ladder.pick_bits h4 size3 cells (bound.grow (le1.trans (le2.trans le3)))
        (fun row mrow c mc c' mc' => by rw [(rows row mrow c mc c' mc').2])
        (fun _ _ _ _ => bit_constant_cases _) ⟨row, mrow, c, mc, by simp [bit, hc]⟩ with h | h <;> rw [e] at h
    · exact zero_ne_one (Val.mk.inj h).2
    · simp [Val.constant] at h

/-- The block masks of each level of `Ladder.new` are not the constant 0, and some config has as many final variables
as there are round masks, where the last selector of its last level is not the constant 0. The stack one-hot has
separate cells. -/
private theorem Ladder.new_residual {stack rate lanes : OneHot} {configs : List (List Config)} {s t : Builder}
    {ladder : Ladder} (run : (Universal.Whir.Ladder.new stack rate lanes configs).run s = some (ladder, t))
    (size : s.parent.size = s.values.size) (cells : OneHot.SeparateCells stack) (bound : OneHotBound stack s) :
    (∀ slot ∈ ladder.levels, ∀ x ∈ slot.blocks, x ≠ .constant 0) ∧ ∃ c ∈ ladder.configs.flatten,
      ladder.rounds.length = c.logN - c.folds.sum ∧
        ∀ i slot, ladder.levels[i]? = some slot → i + 1 = c.folds.length → slot.last ≠ .constant 0 := by
  unfold Universal.Whir.Ladder.new at run
  dsimp only at run
  obtain ⟨_, u1, h1, run⟩ := Pins.Front.build_bind run
  obtain ⟨top, u2, h2, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u3, h3, run⟩ := Pins.Front.build_bind run
  obtain ⟨heights, u4, h4, run⟩ := Pins.Front.build_bind run
  obtain ⟨last, u5, h5, run⟩ := Pins.Front.build_bind run
  obtain ⟨levels, u6, h6, run⟩ := Pins.Front.build_bind run
  obtain ⟨rounds, u7, h7, run⟩ := Pins.Front.build_bind run
  cases run
  obtain ⟨size1, le1⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h1 size) size
  obtain ⟨size2, le2⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h2 size1) size1
  obtain ⟨size3, le3⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h3 size2) size2
  obtain ⟨size4, le4⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h4 size3) size3
  obtain ⟨size5, le5⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h5 size4) size4
  obtain ⟨size6, -⟩ := quiet_values
    (Pins.Quietly.list _ (fun _ => Pins.Whir.Ladder.level_quiet _ _ _) h6 size5) size5
  have le5' := le1.trans (le2.trans (le3.trans (le4.trans le5)))
  -- The guards give one stack log and one folds list for each row.
  have inv := (Pins.Whir.Ends.loop ((List.range' stack.low configs.length).zip configs) PUnit.unit _
    (fun pre _ _ => ∀ kr ∈ pre, ∀ c ∈ kr.2, c.logN = kr.1 ∧ some c.folds = kr.2.head?.map Config.folds)
    (by simp) ?outer).run h3
  case outer =>
    rintro pre ⟨k, row⟩ rest _ q - hpre
    dsimp only
    refine Pins.Whir.Ends.bind (P := fun _ _ => True) ⟨fun _ => trivial⟩ fun _ v _ => ?_
    refine Pins.Whir.Ends.bind
      (P := fun _ _ => ∀ c ∈ row, c.logN = k ∧ some c.folds = row.head?.map Config.folds)
      ⟨fun {y w} hin => ?_⟩ fun _ _ hrow => Pins.Whir.Ends.pure ⟨_, rfl, fun kr m c mc => ?_⟩
    · have inner := (Pins.Whir.Ends.loop ((List.range' rate.low row.length).zip row) PUnit.unit _
        (fun pre' _ _ => ∀ rc ∈ pre', rc.2.logN = k ∧ some rc.2.folds = row.head?.map Config.folds)
        (by simp) ?inner).run hin
      case inner =>
        rintro pre' ⟨r, c⟩ rest' _ q' - hpre'
        dsimp only
        refine Pins.Whir.Ends.bind (P := fun _ _ => c.logN = k) ⟨fun g => (guard_run g).1.1⟩ fun _ _ hk => ?_
        refine Pins.Whir.Ends.bind (P := fun h _ => row.head? = some h) ⟨fun {y w} hh => ?_⟩
          fun h _ hh => Pins.Whir.Ends.bind (P := fun _ _ => c.folds = h.folds) ⟨fun g => (guard_run g).1⟩
            fun _ _ hc => Pins.Whir.Ends.pure ⟨_, rfl, fun rc m => ?_⟩
        · revert hh; cases row.head? <;> intro hh <;> cases hh; rfl
        · rcases List.mem_append.mp m with m | m
          · exact hpre' rc m
          · rw [List.mem_singleton.mp m, hh]; exact ⟨hk, by simp [hc]⟩
      intro c mc
      obtain ⟨r, mr⟩ := mem_zip_range' rate.low mc
      exact inner (r, c) mr
    · rcases List.mem_append.mp m with m | m
      · exact hpre kr m c mc
      · rw [List.mem_singleton.mp m] at mc ⊢; exact hrow c mc
  have rows : ∀ row ∈ configs, ∀ c ∈ row, ∀ c' ∈ row, c.logN = c'.logN ∧ c.folds = c'.folds := by
    intro row mrow c mc c' mc'
    obtain ⟨k, mk⟩ := mem_zip_range' stack.low mrow
    obtain ⟨e1, e2⟩ := inv (k, row) mk c mc
    obtain ⟨e1', e2'⟩ := inv (k, row) mk c' mc'
    exact ⟨e1.trans e1'.symm, Option.some.inj (e2.trans e2'.symm)⟩
  have lastIn : last ∈ configs.flatten := by
    have e : (configs.getLast? >>= List.getLast?) = some last := by
      revert h5; unfold Universal.Whir.Ladder.top; cases (configs.getLast? >>= List.getLast?) <;> intro h5 <;>
        cases h5; rfl
    obtain ⟨row, hrow, hlast⟩ := Option.bind_eq_some_iff.mp e
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getLast? hrow, List.mem_of_getLast? hlast⟩
  have slots := mapM_forall₂_quiet (s₀ := s) (fun _ => Pins.Whir.Ladder.level_quiet _ _ _)
    (R := fun i (slot : Level) => (∀ x ∈ slot.blocks, x ≠ .constant 0) ∧
      ((∃ c ∈ configs.flatten, i + 1 = c.folds.length) → slot.last ≠ .constant 0))
    (fun _ _ {_ _ _} hrun usize ule => Ladder.level_residual hrun usize cells (bound.grow ule) rows) h6 size5 le5'
  rw [List.range_eq_range'] at slots
  have len := masks_length h7 size6
  dsimp only at len
  obtain ⟨c, mc, hc⟩ : ∃ c ∈ configs.flatten, rounds.length = c.logN - c.folds.sum := by
    cases hm : (configs.flatten.filterMap fun c => some (c.logN - c.folds.sum)).max? with
    | none =>
      have := List.filterMap_eq_nil_iff.mp (List.max?_eq_none_iff.mp hm) last lastIn
      simp at this
    | some m =>
      rw [hm, Option.getD_some] at len
      obtain ⟨c, mc, e⟩ := List.mem_filterMap.mp (List.max?_mem hm)
      exact ⟨c, mc, len.trans (Option.some.inj e).symm⟩
  refine ⟨fun slot ms => ?_, c, mc, hc, fun i slot hi last => (forall₂_range slots hi).2 ⟨c, mc, by omega⟩⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ms
  exact (forall₂_range slots hi).1

private theorem ladderOf_ladderCheckedResidual : LadderChecked (fun ladder b => LadderOfBound ladder b ∧
    (OneHot.SeparateCells ladder.stack → (∀ slot ∈ ladder.levels, ∀ x ∈ slot.blocks, x ≠ .constant 0) ∧
      ∃ c ∈ ladder.configs.flatten, ladder.rounds.length = c.logN - c.folds.sum ∧
        ∀ i slot, ladder.levels[i]? = some slot → i + 1 = c.folds.length → slot.last ≠ .constant 0))
    LadderOfReads := by
  refine ⟨fun {s} hs {stack rate lanes} hst hra hla => ⟨fun {ladder t} run => ?_⟩⟩
  obtain ⟨ht, le, bound, reads⟩ := (ladderOf_checked hs hst hra hla).check run
  refine ⟨ht, le, ⟨bound, fun cells => ?_⟩, reads⟩
  rw [((ladderOf_heights stack rate lanes).run run).1] at cells
  unfold ladderOf at run
  obtain ⟨configs, u, h, run⟩ := Pins.Front.build_bind run
  obtain ⟨usize, ule⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h hs.size) hs.size
  exact Ladder.new_residual run usize cells (hst.grow ule)

/-- Some level of the ladder of a run of the size gadget has a last selector that is not the constant 0, block masks
that are not the constant 0 and a block for each four residual entries. The premise `constantStack` is that of
`readAnnouncedU_levelsActive`. -/
theorem readAnnouncedU_residualLevel {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s t : Builder} {tr u : Transcript} (alloc : Allocated s) (ready : Ready tr s) {counts : Universal.Counts}
    {rows : List (List Val)} (run : ((Universal.readAnnounced l r).run tr).run s = some (((counts, rows), u), t))
    (constantStack : (∀ x ∈ counts.stacking.stack.entries, x.cells = none) →
      counts.stacking.stack.entries.length = 1) :
    ∃ (k : Nat) (slot : Level), counts.ladder.levels[k]? = some slot ∧ slot.last ≠ .constant 0 ∧
      (∀ x ∈ slot.blocks, x ≠ .constant 0) ∧ 2 ^ counts.ladder.rounds.length ≤ 4 * slot.blocks.length := by
  obtain ⟨same, sep⟩ := (readAnnouncedU_stackCells l r).run run
  obtain ⟨⟨-, shape⟩, facts⟩ := (readAnnouncedU_stock ladderOf_ladderCheckedResidual hr alloc ready run).2.2.2.2.1
  obtain ⟨blocks, c, mc, hR, last⟩ :=
    facts (by rw [same]; exact sep.elim id fun constant => .inl (constantStack constant))
  obtain ⟨rate, head, -⟩ := shape.stock c mc
  have ne : c.folds ≠ [] := by
    intro e
    cases h : c.levels with
    | nil => simp [Config.logInvRates, h] at head
    | cons => simp [Config.folds, h] at e
  obtain ⟨top, -, len, -, pre, -⟩ := shape.top
  have pos := List.length_pos_iff.mpr ne
  have lt : c.folds.length - 1 < counts.ladder.levels.length := by
    have := (pre c mc).1.length_le
    omega
  obtain ⟨slot, hslot⟩ : ∃ slot, counts.ladder.levels[c.folds.length - 1]? = some slot :=
    ⟨_, List.getElem?_eq_getElem lt⟩
  have succ : c.folds.length - 1 + 1 = c.folds.length := Nat.sub_add_cancel pos
  obtain ⟨two, room⟩ := (shape.levels _ slot hslot c mc (by omega)).2.2.2.2.2.2 succ
  rw [classMu, succ, List.take_length, ← hR] at two room
  refine ⟨_, slot, hslot, last _ slot hslot succ, blocks slot (List.mem_of_getElem? hslot), ?_⟩
  have dvd : 4 ∣ 2 ^ counts.ladder.rounds.length := by
    simpa using Nat.pow_dvd_pow 2 two
  calc 2 ^ counts.ladder.rounds.length = 4 * (2 ^ counts.ladder.rounds.length / 4) := (Nat.mul_div_cancel' dvd).symm
    _ ≤ 4 * slot.blocks.length := Nat.mul_le_mul_left 4 room

end VerifierCircuit.Proof
