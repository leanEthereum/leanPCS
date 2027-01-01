module

public import VerifierCircuit.Proof.WhirLevelULadderActiveStack
public import VerifierCircuit.Proof.ComposePinsLadder
import VerifierCircuit.Proof.WhirLevelULadderActive
import Batteries.Control.Lemmas

open LeanPCS

/-! # The last selectors of the ladder

The last selector of a level picks `bit (last c)` of each config. A pick by a stack one-hot of separate cells is the
value of all configs, or it has cells (`pick_split`). So a level whose last selector is the constant 1 is the last level
of each config, and a level whose last selector is not the constant 0 is the last level of some config. These are the
same level. The last round mask picks `bit (largest - 1 < logN c - sum folds c)`, which is 1 at the config of the
largest count, and each stock ladder leaves a positive count. So the last round mask is not the constant 0
(`readAnnouncedU_ladderPins`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.Verifier (Layout)
open LeanPCS.Spec.VerifierCircuit.Universal (Range)
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Config Ladder Level bit)

/-- A selection of the constants 0 and 1 by a one-hot of separate cells is the value of all entries or has cells. -/
private theorem select_split {o : OneHot} {values : List Val} {s t : Builder} {x : Val}
    (run : (o.select values).run s = some (x, t)) (size : s.parent.size = s.values.size)
    (cells : OneHot.SeparateCells o) (bound : OneHotBound o s)
    (bits : ∀ v ∈ values, v = .constant 0 ∨ v = .constant 1) :
    (∀ v ∈ values, v = x) ∨ x.cells.isSome := by
  cases values with
  | nil => exact .inl (by simp)
  | cons first rest =>
  rw [select_form] at run
  obtain ⟨_, u, g, run1⟩ := Pins.Front.build_bind run
  obtain ⟨len, rfl⟩ := guard_run g
  split at run1
  · rename_i all
    cases run1
    exact .inl fun v m => of_decide_eq_true (List.all_eq_true.mp all v m)
  rename_i all
  have two : ∃ v ∈ first :: rest, ∃ w ∈ first :: rest, v ≠ w := by
    simp only [List.all_eq_true, decide_eq_true_eq, not_forall] at all
    obtain ⟨v, m, ne⟩ := all
    exact ⟨v, m, first, List.mem_cons_self, ne⟩
  have one : Val.constant 1 ∈ first :: rest := by
    obtain ⟨v, mv, w, mw, ne⟩ := two
    rcases bits v mv with rfl | rfl
    · rcases bits w mw with rfl | rfl
      · exact absurd rfl ne
      · exact mw
    · exact mv
  obtain ⟨hcells, ns⟩ := cells.resolve_left fun one => by
    rw [one] at len
    obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
    obtain ⟨v, mv, w, mw, ne⟩ := two
    simp only [List.mem_singleton] at mv mw
    exact ne (mv.trans mw.symm)
  have sep := Pins.Front.zip_sep ns len fun l2 => by
    obtain ⟨second, rfl⟩ := List.length_eq_one_iff.mp (show rest.length = 1 by simp at len; omega)
    obtain ⟨v, mv, w, mw, ne⟩ := two
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, ne_eq, Option.some.injEq]
    intro e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mv mw
    rcases mv with rfl | rfl <;> rcases mw with rfl | rfl <;> simp_all
  obtain ⟨d, w, hd, run2⟩ := Pins.Front.build_bind run1
  have entry : ∀ z ∈ [] ++ o.entries.zip (first :: rest), ∃ c, z.1.cells = some c ∧ c[0] < u.values.size := by
    intro z m
    have mz := (List.of_mem_zip (by simpa using m)).1
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hcells z.1 mz)
    exact ⟨c, hc, bound z.1 mz c hc c[0] (by simp)⟩
  obtain ⟨-, nd, cover, hds⟩ := sums_cells (N := u.values.size) (done := []) hd size (Nat.le_refl _) entry sep
    (by simp) (by simp) (by simp) (by simp)
  have vals : ∀ p ∈ d, p.1 = .constant 0 ∨ p.1 = .constant 1 := fun p m => by
    have := (hds p m).1
    simp only [List.nil_append, List.map_snd_zip (Nat.le_of_eq len)] at this
    exact bits _ this
  obtain ⟨z, mz, hz⟩ : ∃ z ∈ o.entries.zip (first :: rest), z.2 = .constant 1 := by
    have m : Val.constant 1 ∈ (o.entries.zip (first :: rest)).map Prod.snd := by
      rw [List.map_snd_zip (Nat.le_of_eq len)]; exact one
    exact List.mem_map.mp m
  obtain ⟨q, mq, hq⟩ := cover z (by simpa using mz)
  have qOne : q.1 = .constant 1 := hq.trans hz
  have only : d.filter (fun x => decide (x.1 ≠ .constant 0)) = [q] := by
    have qIn : q ∈ d.filter (fun x => decide (x.1 ≠ .constant 0)) :=
      List.mem_filter.mpr ⟨mq, by simp [qOne, Val.constant]⟩
    have nd' := nd.sublist (List.Sublist.map Prod.fst (List.filter_sublist (p := fun x => decide (x.1 ≠ .constant 0))))
    have same : (d.filter (fun x => decide (x.1 ≠ .constant 0))).map Prod.fst =
        List.replicate (d.filter (fun x => decide (x.1 ≠ .constant 0))).length (Val.constant 1) := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun a ma => ?_⟩
      obtain ⟨p, mp, rfl⟩ := List.mem_map.mp ma
      have m' := List.mem_filter.mp mp
      exact (vals p m'.1).resolve_left (by simpa using m'.2)
    rw [same, List.nodup_replicate] at nd'
    generalize d.filter (fun x => decide (x.1 ≠ .constant 0)) = F at qIn nd'
    match F, qIn, nd' with
    | [a], qIn, _ => rw [List.mem_singleton.mp qIn]
    | _ :: _ :: _, _, nd' => simp at nd'
  rw [only] at run2
  obtain ⟨c, hc⟩ : ∃ c, q.2.cells = some c := by
    rcases (hds q mq).2 with ⟨z', mz', e⟩ | ⟨c, hc, -⟩
    · rw [e]
      exact Option.isSome_iff_exists.mp (hcells z'.1 (List.of_mem_zip (by simpa using mz')).1)
    · exact ⟨c, hc⟩
  obtain ⟨qv, qs⟩ := q
  dsimp only at qOne hc
  subst qOne
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at run2
  obtain ⟨m, v, hm, run3⟩ := Pins.Front.build_bind run2
  rcases Pins.mul_none_right hm rfl with ⟨h, -⟩ | ⟨c', hc', hsc⟩
  · rw [hc] at h; cases h
  obtain ⟨rfl, rfl⟩ := Pins.Front.scale_one hsc
  obtain ⟨rfl, -⟩ := Pins.add_none_left run3 rfl
  exact .inr (by simp)

/-- A pick is the stack selection of one value of each row, where the configs of a row have one value. -/
private theorem pick_stack {ladder : Ladder} {value : Config → Val} {s t : Builder} {x : Val}
    (run : (ladder.pick value).run s = some (x, t)) (size : s.parent.size = s.values.size)
    (rows : ∀ row ∈ ladder.configs, ∀ c ∈ row, ∀ c' ∈ row, value c = value c') :
    ∃ atStack u, (ladder.stack.select atStack).run u = some (x, t) ∧ u.parent.size = u.values.size ∧
      s.values.size ≤ u.values.size ∧ List.Forall₂ (fun row y => y ∈ row.map value) ladder.configs atStack := by
  unfold Universal.Whir.Ladder.pick at run
  obtain ⟨st, u, loop, final⟩ := Pins.Front.build_bind run
  have inv := (Pins.Whir.Ends.loop ladder.configs ([], #[]) _
    (fun pre (st : List (List Val × Val) × Array Val) b => b.parent.size = b.values.size ∧
      s.values.size ≤ b.values.size ∧ (∀ q ∈ st.1, q.2 ∈ q.1) ∧
      List.Forall₂ (fun row y => y ∈ row.map value) pre st.2.toList)
    ⟨size, Nat.le_refl _, by simp, by simp⟩ ?step).run loop
  case step =>
    rintro pre row rest ⟨rows', atStack⟩ q split ⟨qsize, qle, hrows, hat⟩
    have mrow : row ∈ ladder.configs := by rw [split]; simp
    dsimp only
    split
    · rename_i fst selected found
      have mem := List.mem_of_find?_eq_some found
      have key : fst = row.map value := by simpa using List.find?_some found
      refine Pins.Whir.Ends.pure ⟨_, rfl, qsize, qle, hrows, ?_⟩
      rw [Array.toList_push]
      exact List.rel_append hat (.cons (key ▸ hrows _ mem) .nil)
    · refine Pins.Whir.Ends.bind (P := fun selected v => v.parent.size = v.values.size ∧
        s.values.size ≤ v.values.size ∧ selected ∈ row.map value) ⟨fun {y v} hrun => ?_⟩
        fun selected v ⟨vsize, vle, sel⟩ => Pins.Whir.Ends.pure ⟨_, rfl, vsize, vle, fun q' mq' => ?_, ?_⟩
      · obtain ⟨vsize, qv⟩ := quiet_values (Pins.OneHot.select_quiet _ _ hrun qsize) qsize
        refine ⟨vsize, qle.trans qv, ?_⟩
        cases row with
        | nil =>
          have h0 := OneHot.select_same hrun (v := .constant 0) (by simp)
          have h1 := OneHot.select_same hrun (v := .constant 1) (by simp)
          exact absurd (h0.symm.trans h1) fun e => zero_ne_one (Val.mk.inj e).2
        | cons c cs =>
          rw [OneHot.select_same hrun (v := value c) fun y my => ?_]
          · simp
          · obtain ⟨c', mc', rfl⟩ := List.mem_map.mp my
            exact rows _ mrow c' mc' c (by simp)
      · rcases List.mem_append.mp mq' with mq' | mq'
        · exact hrows q' mq'
        · rw [List.mem_singleton.mp mq']; exact sel
      · rw [Array.toList_push]
        exact List.rel_append hat (.cons sel .nil)
  obtain ⟨usize, ule, -, chosen⟩ := inv
  exact ⟨_, u, final, usize, ule, chosen⟩

/-- A pick of a value that all configs share is that value. -/
private theorem pick_same {ladder : Ladder} {value : Config → Val} {s t : Builder} {x v : Val}
    (run : (ladder.pick value).run s = some (x, t)) (size : s.parent.size = s.values.size)
    (rows : ∀ row ∈ ladder.configs, ∀ c ∈ row, ∀ c' ∈ row, value c = value c')
    (same : ∀ c ∈ ladder.configs.flatten, value c = v) : x = v := by
  obtain ⟨atStack, u, final, -, -, chosen⟩ := pick_stack run size rows
  refine OneHot.select_same final fun y my => ?_
  obtain ⟨row, mrow, hy⟩ := forall₂_right chosen y my
  obtain ⟨c, mc, rfl⟩ := List.mem_map.mp hy
  exact same c (List.mem_flatten.mpr ⟨row, mrow, mc⟩)

/-- A pick of the constants 0 and 1 by a stack one-hot of separate cells is the value of all configs or has cells. -/
private theorem pick_split {ladder : Ladder} {value : Config → Val} {s t : Builder} {x : Val}
    (run : (ladder.pick value).run s = some (x, t)) (size : s.parent.size = s.values.size)
    (cells : OneHot.SeparateCells ladder.stack) (bound : OneHotBound ladder.stack s)
    (rows : ∀ row ∈ ladder.configs, ∀ c ∈ row, ∀ c' ∈ row, value c = value c')
    (bits : ∀ c ∈ ladder.configs.flatten, value c = .constant 0 ∨ value c = .constant 1) :
    (∀ c ∈ ladder.configs.flatten, value c = x) ∨ x.cells.isSome := by
  obtain ⟨atStack, u, final, usize, ule, chosen⟩ := pick_stack run size rows
  refine (select_split final usize cells (bound.grow ule) fun v m => ?_).imp (fun all c mc => ?_) id
  · obtain ⟨row, mrow, hv⟩ := forall₂_right chosen v m
    obtain ⟨c, mc, rfl⟩ := List.mem_map.mp hv
    exact bits c (List.mem_flatten.mpr ⟨row, mrow, mc⟩)
  · obtain ⟨row, mrow, mc⟩ := List.mem_flatten.mp mc
    obtain ⟨y, my, hy⟩ := forall₂_left chosen row mrow
    obtain ⟨c', mc', rfl⟩ := List.mem_map.mp hy
    rw [rows row mrow c mc c' mc']
    exact all _ my

/-- A level whose last selector is the constant 1 is the last level of each config, and a level whose last selector is
not the constant 0 is the last level of some config. -/
private theorem level_last {ladder : Ladder} {i : Nat} {heights : List Val} {s t : Builder} {slot : Level}
    (run : (ladder.level i heights).run s = some (slot, t)) (size : s.parent.size = s.values.size)
    (cells : OneHot.SeparateCells ladder.stack) (bound : OneHotBound ladder.stack s)
    (rows : ∀ row ∈ ladder.configs, ∀ c ∈ row, ∀ c' ∈ row, c.folds = c'.folds) :
    (slot.last = .constant 1 → ∀ c ∈ ladder.configs.flatten, i + 1 = c.folds.length) ∧
      (slot.last ≠ .constant 0 → ∃ c ∈ ladder.configs.flatten, i + 1 = c.folds.length) := by
  unfold Universal.Whir.Ladder.level at run
  dsimp only at run
  obtain ⟨_, u1, h1, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u2, h2, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u3, h3, run⟩ := Pins.Front.build_bind run
  obtain ⟨lastBit, u4, h4, run⟩ := Pins.Front.build_bind run
  obtain ⟨size1, le1⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h1 size) size
  obtain ⟨size2, le2⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h2 size1) size1
  obtain ⟨size3, le3⟩ := quiet_values (Pins.Whir.Ladder.pick_quiet _ _ h3 size2) size2
  iterate 5 obtain ⟨_, _, -, run⟩ := Pins.Front.build_bind run
  cases run
  have sameRow : ∀ row ∈ ladder.configs, ∀ c ∈ row, ∀ c' ∈ row,
      bit (i + 1 = c.folds.length) = bit (i + 1 = c'.folds.length) := fun row mrow c mc c' mc' => by
    rw [rows row mrow c mc c' mc']
  refine ⟨fun one c mc => ?_, fun ne => ?_⟩
  · rcases pick_split h4 size3 cells (bound.grow (le1.trans (le2.trans le3))) sameRow
      (fun _ _ => bit_constant_cases _) with all | hc
    · have e := (all c mc).trans one
      by_contra h
      simp [bit, h, Val.constant] at e
    · have one' : lastBit = .constant 1 := one
      simp [one', Val.constant] at hc
  · by_contra none
    simp only [not_exists, not_and] at none
    exact ne (pick_same h4 size3 sameRow fun c mc => by simp [bit, none c mc])

/-- A run of `mapM` relates each element to its result, where each run of `f x` from a grown state does. -/
theorem mapM_forall₂_quiet {α β : Type} {f : α → Build β} {R : α → β → Prop} {s₀ : Builder}
    (quiet : ∀ x, Pins.Quietly (f x)) :
    ∀ {xs : List α} {s t : Builder} {ys : List β}, (∀ x ∈ xs, ∀ {u y v}, (f x).run u = some (y, v) →
      u.parent.size = u.values.size → s₀.values.size ≤ u.values.size → R x y) → (xs.mapM f).run s = some (ys, t) →
      s.parent.size = s.values.size → s₀.values.size ≤ s.values.size → List.Forall₂ R xs ys
  | [], _, _, _, _, run, _, _ => by cases run; exact .nil
  | x :: xs, s, t, ys, each, run, size, le => by
    rw [List.mapM_cons] at run
    obtain ⟨y, u, first, run⟩ := Pins.Front.build_bind run
    obtain ⟨zs, v, rest, run⟩ := Pins.Front.build_bind run
    cases run
    obtain ⟨usize, ule⟩ := quiet_values (quiet x first size) size
    exact .cons (each x List.mem_cons_self first size le)
      (mapM_forall₂_quiet quiet (fun x' m => each x' (List.mem_cons_of_mem _ m)) rest usize (le.trans ule))

theorem forall₂_range {β : Type} {R : Nat → β → Prop} :
    ∀ {start n : Nat} {ys : List β}, List.Forall₂ R (List.range' start n) ys →
      ∀ {i : Nat} {y : β}, ys[i]? = some y → R (start + i) y
  | _, 0, _, .nil, _, _, h => by simp at h
  | start, n + 1, _, .cons r rest, i, y, h => by
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simpa using r
    | succ i =>
      have := forall₂_range (start := start + 1) (n := n) rest (by simpa using h)
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

/-- The pins of the last selectors and the last round mask of a ladder of `Ladder.new`, by a stack one-hot of separate
cells, where each config leaves a positive count for the final sumcheck. -/
private theorem new_pins {stack rate lanes : OneHot} {configs : List (List Config)} {s t : Builder} {ladder : Ladder}
    (run : (Universal.Whir.Ladder.new stack rate lanes configs).run s = some (ladder, t))
    (size : s.parent.size = s.values.size) (cells : OneHot.SeparateCells stack) (bound : OneHotBound stack s)
    (positive : ∀ c ∈ ladder.configs.flatten, c.folds.sum < c.logN) :
    (∃ sel, ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0) ∧ ∀ level ∈ ladder.levels,
      level.last = .constant 1 → ∀ other ∈ ladder.levels, other.last ≠ .constant 0 →
        other.queries.length ≤ level.queries.length := by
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
  obtain ⟨size6, le6⟩ := quiet_values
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
    (R := fun i (slot : Level) => (slot.last = .constant 1 → ∀ c ∈ configs.flatten, i + 1 = c.folds.length) ∧
      (slot.last ≠ .constant 0 → ∃ c ∈ configs.flatten, i + 1 = c.folds.length))
    (fun _ _ {_ _ _} hrun usize ule => level_last hrun usize cells (bound.grow ule)
      fun row mrow c mc c' mc' => (rows row mrow c mc c' mc').2) h6 size5 le5'
  unfold Universal.Whir.Ladder.masks at h7
  dsimp only at h7
  have masks := mapM_forall₂_quiet (s₀ := s) (fun _ => Pins.Whir.Ladder.pick_quiet _ _)
    (R := fun j (y : Val) => (∃ c ∈ configs.flatten, j < c.logN - c.folds.sum) → y ≠ .constant 0)
    (fun j _ {_ _ _} hrun usize ule one => by
      obtain ⟨c, mc, hc⟩ := one
      obtain ⟨row, mrow, mc⟩ := List.mem_flatten.mp mc
      rcases Ladder.pick_bits hrun usize cells (bound.grow ule)
        (fun row mrow c mc c' mc' => by
          obtain ⟨e1, e2⟩ := rows row mrow c mc c' mc'
          simp only [e1, e2])
        (fun _ _ _ _ => bit_constant_cases _) ⟨row, mrow, c, mc, by simp [bit, hc]⟩ with h | h <;> intro e <;>
          rw [e] at h
      · exact zero_ne_one (Val.mk.inj h).2
      · simp [Val.constant] at h)
    h7 size6 (le5'.trans le6)
  refine ⟨?_, fun level ml one other mo ne => ?_⟩
  · dsimp only
    generalize hl : (configs.flatten.filterMap fun c => some (c.logN - c.folds.sum)) = counts at masks
    have mem : last.logN - last.folds.sum ∈ counts := by
      rw [← hl]; exact List.mem_filterMap.mpr ⟨last, lastIn, rfl⟩
    cases hm : counts.max? with
    | none => rw [List.max?_eq_none_iff.mp hm] at mem; simp at mem
    | some largest =>
    rw [hm, Option.getD_some] at masks
    obtain ⟨inL, most⟩ := List.max?_eq_some_iff.mp hm
    have pos : 0 < largest := Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt (positive last lastIn)) (most _ mem)
    rw [← hl] at inL
    obtain ⟨c, mc, hc⟩ := List.mem_filterMap.mp inL
    have len : rounds.length = largest := by simpa using masks.length_eq.symm
    obtain ⟨sel, hsel⟩ : ∃ sel, rounds[largest - 1]? = some sel :=
      Option.isSome_iff_exists.mp (by simp [len]; omega)
    refine ⟨sel, by rw [List.getLast?_eq_getElem?, len, hsel], ?_⟩
    refine forall₂_range (R := fun j (y : Val) => (∃ c ∈ configs.flatten, j < c.logN - c.folds.sum) →
      y ≠ .constant 0) (start := 0) (by simpa [List.range_eq_range'] using masks) hsel ⟨c, mc, ?_⟩
    simp at hc; omega
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ml
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mo
    rw [List.range_eq_range'] at slots
    have all := (forall₂_range slots hi).1 one
    obtain ⟨c, mc, hc⟩ := (forall₂_range slots hj).2 ne
    have e : j = i := by have := all c mc; simp at this hc; omega
    rw [e, hi] at hj
    cases hj
    exact Nat.le_refl _

private theorem ladderOf_pins {stack rate lanes : OneHot} {s t : Builder} {ladder : Ladder}
    (run : (ladderOf stack rate lanes).run s = some (ladder, t)) (size : s.parent.size = s.values.size)
    (cells : OneHot.SeparateCells stack) (bound : OneHotBound stack s)
    (positive : ∀ c ∈ ladder.configs.flatten, c.folds.sum < c.logN) :
    (∃ sel, ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0) ∧ ∀ level ∈ ladder.levels,
      level.last = .constant 1 → ∀ other ∈ ladder.levels, other.last ≠ .constant 0 →
        other.queries.length ≤ level.queries.length := by
  unfold ladderOf at run
  obtain ⟨configs, u, h, run⟩ := Pins.Front.build_bind run
  obtain ⟨usize, ule⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h size) size
  exact new_pins run usize cells (bound.grow ule) positive

private theorem ladderOf_ladderCheckedPins : LadderChecked (fun ladder b => LadderOfBound ladder b ∧
    (OneHot.SeparateCells ladder.stack → (∃ sel, ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0) ∧
      ∀ level ∈ ladder.levels, level.last = .constant 1 → ∀ other ∈ ladder.levels, other.last ≠ .constant 0 →
        other.queries.length ≤ level.queries.length)) LadderOfReads := by
  refine ⟨fun {s} hs {stack rate lanes} hst hra hla => ⟨fun {ladder t} run => ?_⟩⟩
  obtain ⟨ht, le, bound, reads⟩ := (ladderOf_checked hs hst hra hla).check run
  refine ⟨ht, le, ⟨bound, fun cells => ?_⟩, reads⟩
  rw [((ladderOf_heights stack rate lanes).run run).1] at cells
  refine ladderOf_pins run hs.size cells hst fun c mc => ?_
  obtain ⟨r, -, hl⟩ := bound.2.stock c mc
  exact Pins.ladder_folds_lt hl

/-- The last round mask of the ladder of a run of the size gadget is not the constant 0, and a level whose last
selector is the constant 1 has the most query slots among the levels whose last selector is not the constant 0. The
premise `constantStack` is that of `readAnnouncedU_levelsActive`. -/
theorem readAnnouncedU_ladderPins {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s t : Builder} {tr u : Transcript} (alloc : Allocated s) (ready : Ready tr s) {counts : Universal.Counts}
    {rows : List (List Val)} (run : ((Universal.readAnnounced l r).run tr).run s = some (((counts, rows), u), t))
    (constantStack : (∀ x ∈ counts.stacking.stack.entries, x.cells = none) →
      counts.stacking.stack.entries.length = 1) :
    (∃ sel, counts.ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0) ∧
      ∀ level ∈ counts.ladder.levels, level.last = .constant 1 → ∀ other ∈ counts.ladder.levels,
        other.last ≠ .constant 0 → other.queries.length ≤ level.queries.length := by
  obtain ⟨same, cells⟩ := (readAnnouncedU_stackCells l r).run run
  refine (readAnnouncedU_stock ladderOf_ladderCheckedPins hr alloc ready run).2.2.2.2.1.2 ?_
  rw [same]
  exact cells.elim id fun constant => .inl (constantStack constant)

end VerifierCircuit.Proof
