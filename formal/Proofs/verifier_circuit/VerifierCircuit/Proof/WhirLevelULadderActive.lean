module

public import VerifierCircuit.Proof.ComposePinsUQuietPlace
public import VerifierCircuit.Proof.ComposePinsWhirBase
public import VerifierCircuit.Proof.SizesURowCountRuns
public import VerifierCircuit.Proof.WhirLevelULadderOf
public import VerifierCircuit.Proof.WhirLevelUFactsHeight
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.SizesUAnnouncedRecordsSpans

open LeanPCS

/-! # The activity bits of the levels of the ladder

The activity bit of a level selects `bit (has c)` of each config. The configs of a row have one folds list, so the rate
selection of a row is the bit of the row, and the stack selection sums the stack entries of the rows with the level. A
stack one-hot of one entry, or of entries with cells that all differ where there are more than two, gives a sum that
is the constant 1 or has cells (`OneHot.select_bits`). So each level of `Ladder.new` has an activity bit that is not
the constant 0 (`Ladder.new_active`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.Verifier (Layout)
open LeanPCS.Spec.VerifierCircuit.Universal (Range)
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Config Ladder Level bit)

/-- One entry, or entries with cells that all differ where there are more than two. -/
def OneHot.SeparateCells (o : OneHot) : Prop :=
  o.entries.length = 1 ∨
    (∀ e ∈ o.entries, e.cells.isSome) ∧ (o.entries.length = 2 ∨ (o.entries.map Val.cells).Nodup)

private theorem quiet_values {s t : Builder} (q : Pins.Quiet s t) (size : s.parent.size = s.values.size) :
    t.parent.size = t.values.size ∧ s.values.size ≤ t.values.size :=
  ⟨q.values size, by rw [← size, ← q.values size]; exact q.size⟩

private theorem guard_run {p : Prop} [Decidable p] {s t : Builder} {x : Unit}
    (run : (guard p : Build Unit).run s = some (x,t)) : p ∧ t = s := by
  by_cases h : p
  · simp [h] at run; exact ⟨h,run.symm⟩
  · simp [h] at run

private theorem addTo_cases {entry value : Val} : ∀ {d d' : List (Val × Val)} {s t : Builder},
    (OneHot.addTo d entry value).run s = some (d',t) →
    (∀ p ∈ d, p.1 ≠ value) ∧ d' = d ++ [(value,entry)] ∧ t = s ∨
      ∃ pre sum rest sum', d = pre ++ (value,sum) :: rest ∧ (sum.add entry).run s = some (sum',t) ∧
        d' = pre ++ (value,sum') :: rest
  | [], _, _, _, run => by cases run; exact .inl ⟨by simp,rfl,rfl⟩
  | (v,sum) :: rest, d', s, t, run => by
    by_cases hv : v = value
    · subst hv
      simp only [OneHot.addTo,↓reduceIte] at run
      obtain ⟨x,u,h,ret⟩ := Pins.Front.build_bind run
      cases ret
      exact .inr ⟨[],sum,rest,x,rfl,h,rfl⟩
    · simp only [OneHot.addTo,hv,↓reduceIte] at run
      obtain ⟨x,u,h,ret⟩ := Pins.Front.build_bind run
      cases ret
      rcases addTo_cases h with ⟨none,rfl,rfl⟩ | ⟨pre,sum',rest',sum'',rfl,hs,rfl⟩
      · exact .inl ⟨fun p m => by rcases List.mem_cons.mp m with rfl | m; exacts [hv,none p m],rfl,rfl⟩
      · exact .inr ⟨(v,sum) :: pre,sum',rest',sum'',rfl,hs,rfl⟩

private theorem zip_sep {entries values : List Val} (h : entries.length = 2 ∨ (entries.map Val.cells).Nodup)
    (len : values.length = entries.length) (two : entries.length = 2 → values[0]? ≠ values[1]?) :
    (entries.zip values).Pairwise fun x y => x.2 = y.2 → x.1.cells ≠ y.1.cells := by
  rcases h with h | nd
  · match entries, values, h, len with
    | [e0,e1], [v0,v1], _, _ =>
      simp only [List.zip_cons_cons,List.zip_nil_right,List.pairwise_cons,List.mem_singleton,forall_eq,
        List.not_mem_nil,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true]
      exact fun e => absurd (by simp [e]) (two rfl)
  · have p : ((entries.zip values).map Prod.fst).Pairwise fun a b => a.cells ≠ b.cells := by
      rw [List.map_fst_zip (Nat.le_of_eq len.symm)]
      exact List.pairwise_map.mp nd
    have p2 : (entries.zip values).Pairwise fun a b => a.1.cells ≠ b.1.cells :=
      (List.pairwise_map (f := Prod.fst) (R := fun a b : Val => a.cells ≠ b.cells)).mp p
    exact List.Pairwise.imp (S := fun x y : Val × Val => x.2 = y.2 → x.1.cells ≠ y.1.cells) (fun h _ => h) p2

/-- A pair of `distinct` holds a value and the sum of the entries of that value. The sum is the one entry of the value,
or a new gate output. Each value of the list has a pair. -/
private theorem sums_cells {N : Nat} : ∀ {rest done d d' : List (Val × Val)} {s t : Builder},
    (rest.foldlM (fun distinct (x : Val × Val) => OneHot.addTo distinct x.1 x.2) d).run s = some (d', t) →
    s.parent.size = s.values.size → N ≤ s.values.size →
    (∀ x ∈ done ++ rest, ∃ c, x.1.cells = some c ∧ c[0] < N) →
    rest.Pairwise (fun x y => x.2 = y.2 → x.1.cells ≠ y.1.cells) →
    (∀ x ∈ done, ∀ y ∈ rest, x.2 = y.2 → x.1.cells ≠ y.1.cells) →
    (d.map Prod.fst).Nodup → (∀ x ∈ done, ∃ p ∈ d, p.1 = x.2) →
    (∀ p ∈ d, p.1 ∈ done.map Prod.snd ∧ ((∃ x ∈ done, p = (x.2, x.1)) ∨ NewCells N p.2)) →
    t.parent.size = t.values.size ∧ (d'.map Prod.fst).Nodup ∧ (∀ x ∈ done ++ rest, ∃ p ∈ d', p.1 = x.2) ∧
      ∀ p ∈ d', p.1 ∈ (done ++ rest).map Prod.snd ∧ ((∃ x ∈ done ++ rest, p = (x.2, x.1)) ∨ NewCells N p.2)
  | [], done, d, d', s, t, run, size, _, _, _, _, nd, cover, hd => by
    cases run; exact ⟨size, nd, by simpa using cover, by simpa using hd⟩
  | x :: rest, done, d, d', s, t, run, size, le, hx, pw, hdone, nd, cover, hd => by
    rw [List.foldlM_cons] at run
    obtain ⟨d1, u, h, run'⟩ := Pins.Front.build_bind run
    obtain ⟨usize, ule⟩ := quiet_values (Pins.OneHot.addTo_quiet _ _ _ h size) size
    obtain ⟨y, hy, ylt⟩ := hx x (by simp)
    have step : (d1.map Prod.fst).Nodup ∧ (∀ z ∈ done ++ [x], ∃ p ∈ d1, p.1 = z.2) ∧
        ∀ p ∈ d1, p.1 ∈ (done ++ [x]).map Prod.snd ∧ ((∃ z ∈ done ++ [x], p = (z.2, z.1)) ∨ NewCells N p.2) := by
      have keep : ∀ p, p.1 ∈ done.map Prod.snd ∧ ((∃ z ∈ done, p = (z.2, z.1)) ∨ NewCells N p.2) →
          p.1 ∈ (done ++ [x]).map Prod.snd ∧ ((∃ z ∈ done ++ [x], p = (z.2, z.1)) ∨ NewCells N p.2) :=
        fun p ⟨m, o⟩ => ⟨by simp only [List.map_append, List.mem_append]; exact .inl m,
          o.imp_left fun ⟨z, mz, e⟩ => ⟨z, List.mem_append_left _ mz, e⟩⟩
      rcases addTo_cases h with ⟨none, rfl, rfl⟩ | ⟨pre, sum, rest', sum', rfl, hs, rfl⟩
      · refine ⟨?_, fun z mz => ?_, fun p m => ?_⟩
        · rw [List.map_append, List.nodup_append]
          exact ⟨nd, by simp, fun a ma b mb e => by
            obtain ⟨p, mp, rfl⟩ := List.mem_map.mp ma
            exact none p mp (by simpa [← e] using mb)⟩
        · rcases List.mem_append.mp mz with mz | mz
          · obtain ⟨p, mp, e⟩ := cover z mz
            exact ⟨p, List.mem_append_left _ mp, e⟩
          · rw [List.mem_singleton.mp mz]; exact ⟨(x.2, x.1), by simp, rfl⟩
        · rcases List.mem_append.mp m with m | m
          · exact keep p (hd p m)
          · rw [List.mem_singleton.mp m]; exact ⟨by simp, .inl ⟨x, by simp, rfl⟩⟩
      · have old := hd (x.2, sum) (by simp)
        obtain ⟨z, hz, apart⟩ : ∃ z, sum.cells = some z ∧ z ≠ y := by
          rcases old.2 with ⟨w, mw, e⟩ | ⟨z, hz, nz⟩
          · obtain ⟨e1, e2⟩ := Prod.mk.inj e
            obtain ⟨z, hz, -⟩ := hx w (List.mem_append_left _ mw)
            refine ⟨z, e2 ▸ hz, fun ezy => hdone w mw x (by simp) e1.symm ?_⟩
            rw [hz, hy, ezy]
          · exact ⟨z, hz, fun ezy => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ylt (ezy ▸ nz))⟩
        have fresh : NewCells N sum' := by
          rcases Pins.Front.add_run hs hz hy with ⟨e, -⟩ | ⟨-, g, hg, hc⟩
          · exact absurd e apart
          · exact ⟨g, hc, (gate_first hg).symm ▸ le⟩
        refine ⟨by simpa using nd, fun w mw => ?_, fun p m => ?_⟩
        · rcases List.mem_append.mp mw with mw | mw
          · obtain ⟨p, mp, e⟩ := cover w mw
            simp only [List.mem_append, List.mem_cons] at mp
            rcases mp with mp | rfl | mp
            · exact ⟨p, by simp [mp], e⟩
            · exact ⟨(x.2, sum'), by simp, e⟩
            · exact ⟨p, by simp [mp], e⟩
          · rw [List.mem_singleton.mp mw]; exact ⟨(x.2, sum'), by simp, rfl⟩
        · simp only [List.mem_append, List.mem_cons] at m
          rcases m with m | rfl | m
          · exact keep p (hd p (by simp [m]))
          · exact ⟨(keep _ old).1, .inr fresh⟩
          · exact keep p (hd p (by simp [m]))
    obtain ⟨tsize, nd', cover', hd'⟩ := sums_cells run' usize (le.trans ule)
      (fun z m => hx z (by simpa using m)) (List.pairwise_cons.mp pw).2
      (fun a ma b mb => by
        rcases List.mem_append.mp ma with ma | ma
        · exact hdone a ma b (by simp [mb])
        · rw [List.mem_singleton.mp ma]; exact (List.pairwise_cons.mp pw).1 b mb)
      step.1 step.2.1 step.2.2
    exact ⟨tsize, nd', by simpa using cover', by simpa using hd'⟩

/-- A selection of the constants 0 and 1, one of them the constant 1, by a one-hot of separate cells is the constant 1
or has cells. -/
theorem OneHot.select_bits {o : OneHot} {values : List Val} {s t : Builder} {x : Val}
    (run : (o.select values).run s = some (x, t)) (size : s.parent.size = s.values.size)
    (cells : OneHot.SeparateCells o) (bound : OneHotBound o s)
    (bits : ∀ v ∈ values, v = .constant 0 ∨ v = .constant 1) (one : Val.constant 1 ∈ values) :
    x = .constant 1 ∨ x.cells.isSome := by
  cases values with
  | nil => simp at one
  | cons first rest =>
  rw [select_form] at run
  obtain ⟨_, u, g, run1⟩ := Pins.Front.build_bind run
  obtain ⟨len, rfl⟩ := guard_run g
  split at run1
  · rename_i all
    cases run1
    exact .inl (of_decide_eq_true (List.all_eq_true.mp all _ one)).symm
  rename_i all
  have two : ∃ v ∈ first :: rest, ∃ w ∈ first :: rest, v ≠ w := by
    simp only [List.all_eq_true, decide_eq_true_eq, not_forall] at all
    obtain ⟨v, m, ne⟩ := all
    exact ⟨v, m, first, List.mem_cons_self, ne⟩
  obtain ⟨hcells, ns⟩ := cells.resolve_left fun one => by
    rw [one] at len
    obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
    obtain ⟨v, mv, w, mw, ne⟩ := two
    simp only [List.mem_singleton] at mv mw
    exact ne (mv.trans mw.symm)
  have sep := zip_sep ns len fun l2 => by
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

private theorem forall₂_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, _, m => absurd m List.not_mem_nil
  | _, _, .cons r rest, y, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨x, mx, rx⟩ := forall₂_right rest y m
      exact ⟨x, List.mem_cons_of_mem _ mx, rx⟩

private theorem forall₂_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil, _, m => absurd m List.not_mem_nil
  | _, _, .cons r rest, x, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨y, my, ry⟩ := forall₂_left rest x m
      exact ⟨y, List.mem_cons_of_mem _ my, ry⟩

/-- A pick of a value that is the same in each row, the constant 0 or 1 at each config and 1 at some config, by a stack
one-hot of separate cells is the constant 1 or has cells. -/
theorem Ladder.pick_bits {ladder : Ladder} {value : Config → Val} {s t : Builder} {x : Val}
    (run : (ladder.pick value).run s = some (x, t)) (size : s.parent.size = s.values.size)
    (cells : OneHot.SeparateCells ladder.stack) (bound : OneHotBound ladder.stack s)
    (rows : ∀ row ∈ ladder.configs, ∀ c ∈ row, ∀ c' ∈ row, value c = value c')
    (bits : ∀ row ∈ ladder.configs, ∀ c ∈ row, value c = .constant 0 ∨ value c = .constant 1)
    (one : ∃ row ∈ ladder.configs, ∃ c ∈ row, value c = .constant 1) :
    x = .constant 1 ∨ x.cells.isSome := by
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
  refine OneHot.select_bits final usize cells (bound.grow ule) (fun v m => ?_) ?_
  · obtain ⟨row, mrow, hv⟩ := forall₂_right chosen v m
    obtain ⟨c, mc, rfl⟩ := List.mem_map.mp hv
    exact bits row mrow c mc
  · obtain ⟨row, mrow, c, mc, hc⟩ := one
    obtain ⟨y, my, hy⟩ := forall₂_left chosen row mrow
    obtain ⟨c', mc', rfl⟩ := List.mem_map.mp hy
    rw [rows row mrow c' mc' c mc, hc] at my
    exact my

private theorem bit_cases (b : Bool) : bit b = .constant 0 ∨ bit b = .constant 1 := by
  unfold bit; split <;> simp

/-- The activity bit of a level that some config has, where the configs of a row have one folds list, is the constant 1
or has cells, by a stack one-hot of separate cells. -/
theorem Ladder.level_active {ladder : Ladder} {i : Nat} {heights : List Val} {s t : Builder} {slot : Level}
    (run : (ladder.level i heights).run s = some (slot, t)) (size : s.parent.size = s.values.size)
    (cells : OneHot.SeparateCells ladder.stack) (bound : OneHotBound ladder.stack s)
    (rows : ∀ row ∈ ladder.configs, ∀ c ∈ row, ∀ c' ∈ row, c.folds = c'.folds)
    (has : ∃ c ∈ ladder.configs.flatten, i < c.folds.length) :
    slot.active = .constant 1 ∨ slot.active.cells.isSome := by
  unfold Universal.Whir.Ladder.level at run
  dsimp only at run
  obtain ⟨_, u1, h1, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u2, h2, run⟩ := Pins.Front.build_bind run
  obtain ⟨active, u3, h3, run⟩ := Pins.Front.build_bind run
  obtain ⟨size1, le1⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h1 size) size
  obtain ⟨size2, le2⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h2 size1) size1
  have picked := Ladder.pick_bits h3 size2 cells (bound.grow (le1.trans le2))
    (fun row mrow c mc c' mc' => by rw [rows row mrow c mc c' mc'])
    (fun _ _ c _ => bit_cases _)
    (by
      obtain ⟨c, mc, hc⟩ := has
      obtain ⟨row, mrow, mc⟩ := List.mem_flatten.mp mc
      exact ⟨row, mrow, c, mc, by simp [bit, hc]⟩)
  iterate 6 obtain ⟨_, _, -, run⟩ := Pins.Front.build_bind run
  cases run
  exact picked

private theorem mem_zip_range' {α : Type} {l : List α} {c : α} (a : Nat) (h : c ∈ l) :
    ∃ k, (k, c) ∈ (List.range' a l.length).zip l := by
  have m : c ∈ ((List.range' a l.length).zip l).map Prod.snd := by
    rw [List.map_snd_zip (by simp)]; exact h
  obtain ⟨⟨k, c'⟩, mk, rfl⟩ := List.mem_map.mp m
  exact ⟨k, mk⟩

private theorem mapM_each {α β : Type} {f : α → Build β} {P : β → Prop} {s₀ : Builder}
    (quiet : ∀ x, Pins.Quietly (f x))
    : ∀ {xs : List α} {s t : Builder} {ys : List β}, (∀ x ∈ xs, ∀ {u y v}, (f x).run u = some (y, v) →
      u.parent.size = u.values.size → s₀.values.size ≤ u.values.size → P y) → (xs.mapM f).run s = some (ys, t) →
      s.parent.size = s.values.size → s₀.values.size ≤ s.values.size → ∀ y ∈ ys, P y
  | [], _, _, _, _, run, _, _ => by cases run; simp
  | x :: xs, s, t, ys, each, run, size, le => by
    rw [List.mapM_cons] at run
    obtain ⟨y, u, first, run⟩ := Pins.Front.build_bind run
    obtain ⟨zs, v, rest, run⟩ := Pins.Front.build_bind run
    cases run
    obtain ⟨usize, ule⟩ := quiet_values (quiet x first size) size
    intro z mz
    rcases List.mem_cons.mp mz with rfl | mz
    · exact each x List.mem_cons_self first size le
    · exact mapM_each quiet (fun x' m => each x' (List.mem_cons_of_mem _ m)) rest usize (le.trans ule) z mz

/-- Each level of `Ladder.new` has an activity bit that is not the constant 0, where the stack one-hot has separate
cells. The rate one-hot needs no condition: the guards give one folds list for each row. -/
theorem Ladder.new_active {stack rate lanes : OneHot} {configs : List (List Config)} {s t : Builder} {ladder : Ladder}
    (run : (Universal.Whir.Ladder.new stack rate lanes configs).run s = some (ladder, t))
    (size : s.parent.size = s.values.size) (cells : OneHot.SeparateCells stack) (bound : OneHotBound stack s) :
    ∀ slot ∈ ladder.levels, slot.active ≠ .constant 0 := by
  unfold Universal.Whir.Ladder.new at run
  dsimp only at run
  obtain ⟨_, u1, h1, run⟩ := Pins.Front.build_bind run
  obtain ⟨top, u2, h2, run⟩ := Pins.Front.build_bind run
  obtain ⟨_, u3, h3, run⟩ := Pins.Front.build_bind run
  obtain ⟨heights, u4, h4, run⟩ := Pins.Front.build_bind run
  obtain ⟨last, u5, h5, run⟩ := Pins.Front.build_bind run
  obtain ⟨levels, u6, h6, run⟩ := Pins.Front.build_bind run
  obtain ⟨rounds, u7, -, run⟩ := Pins.Front.build_bind run
  cases run
  obtain ⟨size1, le1⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h1 size) size
  obtain ⟨size2, le2⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h2 size1) size1
  obtain ⟨size3, le3⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h3 size2) size2
  obtain ⟨size4, le4⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h4 size3) size3
  obtain ⟨size5, le5⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h5 size4) size4
  -- The guards give one folds list for each row.
  have rows : ∀ row ∈ configs, ∀ c ∈ row, some c.folds = row.head?.map Config.folds := by
    have inv := (Pins.Whir.Ends.loop ((List.range' stack.low configs.length).zip configs) PUnit.unit _
      (fun pre _ _ => ∀ kr ∈ pre, ∀ c ∈ kr.2, some c.folds = kr.2.head?.map Config.folds) (by simp) ?outer).run h3
    case outer =>
      rintro pre ⟨k, row⟩ rest _ q - hpre
      dsimp only
      refine Pins.Whir.Ends.bind (P := fun _ _ => True) ⟨fun _ => trivial⟩ fun _ v _ => ?_
      refine Pins.Whir.Ends.bind (P := fun _ _ => ∀ c ∈ row, some c.folds = row.head?.map Config.folds)
        ⟨fun {y w} hin => ?_⟩ fun _ _ hrow => Pins.Whir.Ends.pure ⟨_, rfl, fun kr m c mc => ?_⟩
      · have inner := (Pins.Whir.Ends.loop ((List.range' rate.low row.length).zip row) PUnit.unit _
          (fun pre' _ _ => ∀ rc ∈ pre', some rc.2.folds = row.head?.map Config.folds) (by simp) ?inner).run hin
        case inner =>
          rintro pre' ⟨r, c⟩ rest' _ q' - hpre'
          dsimp only
          refine Pins.Whir.Ends.bind (P := fun _ _ => True) ⟨fun _ => trivial⟩ fun _ _ _ => ?_
          refine Pins.Whir.Ends.bind (P := fun h _ => row.head? = some h) ⟨fun {y w} hh => ?_⟩
            fun h _ hh => Pins.Whir.Ends.bind (P := fun _ _ => c.folds = h.folds) ⟨fun g => (guard_run g).1⟩
              fun _ _ hc => Pins.Whir.Ends.pure ⟨_, rfl, fun rc m => ?_⟩
          · revert hh; cases row.head? <;> intro hh <;> cases hh; rfl
          · rcases List.mem_append.mp m with m | m
            · exact hpre' rc m
            · rw [List.mem_singleton.mp m, hh]; simp [hc]
        intro c mc
        obtain ⟨r, mr⟩ := mem_zip_range' rate.low mc
        exact inner (r, c) mr
      · rcases List.mem_append.mp m with m | m
        · exact hpre kr m c mc
        · rw [List.mem_singleton.mp m] at mc ⊢; exact hrow c mc
    intro row mrow c mc
    obtain ⟨k, mk⟩ := mem_zip_range' stack.low mrow
    exact inv (k, row) mk c mc
  have lastIn : last ∈ configs.flatten := by
    have e : (configs.getLast? >>= List.getLast?) = some last := by
      revert h5; unfold Universal.Whir.Ladder.top; cases (configs.getLast? >>= List.getLast?) <;> intro h5 <;>
        cases h5; rfl
    obtain ⟨row, hrow, hlast⟩ := Option.bind_eq_some_iff.mp e
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getLast? hrow, List.mem_of_getLast? hlast⟩
  have each := mapM_each (s₀ := s) (P := fun slot : Level => slot.active = .constant 1 ∨ slot.active.cells.isSome)
    (fun i => Pins.Whir.Ladder.level_quiet _ _ _)
    (fun i mi {u y v} hrun usize ule => Ladder.level_active hrun usize cells (bound.grow ule)
      (fun row mrow c mc c' mc' => Option.some.inj ((rows row mrow c mc).trans (rows row mrow c' mc').symm))
      ⟨last, lastIn, List.mem_range.mp mi⟩) h6 size5 (le1.trans (le2.trans (le3.trans (le4.trans le5))))
  intro slot mslot e
  rcases each slot mslot with h | h <;> rw [e] at h
  · exact zero_ne_one (Val.mk.inj h).2
  · simp [Val.constant] at h

/-- Each level of a run of `ladderOf` has an activity bit that is not the constant 0, where the stack one-hot has
separate cells. -/
theorem ladderOf_active {stack rate lanes : OneHot} {s t : Builder} {ladder : Ladder}
    (run : (ladderOf stack rate lanes).run s = some (ladder, t)) (size : s.parent.size = s.values.size)
    (cells : OneHot.SeparateCells stack) (bound : OneHotBound stack s) :
    ∀ slot ∈ ladder.levels, slot.active ≠ .constant 0 := by
  unfold ladderOf at run
  obtain ⟨configs, u, h, run⟩ := Pins.Front.build_bind run
  obtain ⟨usize, ule⟩ := quiet_values ((show Pins.Quietly _ by repeat quiet_step) h size) size
  exact Ladder.new_active run usize cells (bound.grow ule)

/-- The bound of the ladder of `ladderOf`, and activity bits that are not the constant 0 where its stack one-hot has
separate cells. -/
def LadderOfActive (ladder : Ladder) (b : Builder) : Prop :=
  LadderOfBound ladder b ∧ (OneHot.SeparateCells ladder.stack → ∀ slot ∈ ladder.levels, slot.active ≠ .constant 0)

theorem ladderOf_ladderCheckedActive : LadderChecked LadderOfActive LadderOfReads := by
  refine ⟨fun {s} hs {stack rate lanes} hst hra hla => ⟨fun {ladder t} run => ?_⟩⟩
  obtain ⟨ht, le, bound, reads⟩ := (ladderOf_checked hs hst hra hla).check run
  refine ⟨ht, le, ⟨bound, fun cells => ?_⟩, reads⟩
  rw [((ladderOf_heights stack rate lanes).run run).1] at cells
  exact ladderOf_active run hs.size cells hst

/-- Each level of the ladder of a run of the size gadget has an activity bit that is not the constant 0, where the stack
one-hot of the ladder has separate cells. -/
theorem readAnnouncedU_active {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s t : Builder} {tr u : Transcript} (alloc : Allocated s) (ready : Ready tr s) {counts : Universal.Counts}
    {rows : List (List Val)} (run : ((Universal.readAnnounced l r).run tr).run s = some (((counts, rows), u), t))
    (cells : OneHot.SeparateCells counts.ladder.stack) :
    ∀ slot ∈ counts.ladder.levels, slot.active ≠ .constant 0 :=
  (readAnnouncedU_stock ladderOf_ladderCheckedActive hr alloc ready run).2.2.2.2.1.2 cells

/-- The stack one-hot of five constant entries, which gives a level an activity bit that is the constant 0, is not
separate. A one-hot of two entries with the cells of one bit is separate. -/
theorem OneHot.separateCells_guard :
    ¬ OneHot.SeparateCells ⟨16, 16, [.constant 1, .constant 0, .constant 0, .constant 0, .constant 0]⟩ ∧
      OneHot.SeparateCells ⟨16, 16, [⟨some #v[2, 0, 0], 1⟩, ⟨some #v[2, 0, 0], 0⟩]⟩ := by
  refine ⟨fun h => ?_, .inr ⟨by simp, .inl rfl⟩⟩
  rcases h with h | ⟨h, -⟩
  · simp at h
  · simpa [Val.constant] using h (.constant 1) (by simp)

end VerifierCircuit.Proof
