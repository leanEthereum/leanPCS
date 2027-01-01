module

public import VerifierCircuit.Proof.SizesUBase
public import VerifierCircuit.Proof.ComposePinsUSizesInput
import VerifierCircuit.Proof.WalkGateWires
import VerifierCircuit.Proof.FinishPorts
import Batteries.Control.Lemmas

open LeanPCS

/-! # Constant spans of separate one-hots

A selection of distinct nonzero constants by a separate one-hot has cells. Its sums of entries have cells, and each sum
by its value is the sum itself or a new gate output, so the sum of the products never loses its cells. So a span of a
kappa whose one-hot fits is a constant only as `x^(count 2^value)` (`power_constant`), and a product of nonzero
constants and values with cells is a constant only where each factor is one (`product_constant`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open Spec.Verifier (gpow)

/-- A one-hot of a size as the order reads it: it has entries, its value lies in its range and its entries are
separate. -/
def SizeFits (s : Builder) (o : OneHot) : Prop :=
  o.entries ≠ [] ∧ o.low ≤ o.value ∧ o.value ≤ o.high ∧ Pins.Front.OneHot.Separate s o

/-- A kappa as `layOut` reads it: a one-hot that fits and one mask entry for each value below its largest. -/
def KappaFits (s : Builder) (kappa : Kappa) : Prop :=
  SizeFits s kappa.oneHot ∧ kappa.mask.length = kappa.oneHot.high

theorem SizeFits.grow {s t : Builder} {o : OneHot} (h : SizeFits s o) (hs : Allocated s) (ht : Allocated t)
    (g : s.values.size ≤ t.values.size) : SizeFits t o :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.grow (by rw [hs.size, ht.size]; exact g)⟩

section Fresh

open Pins Pins.Front

/-- A quiet run grows the values and keeps them as large as the parents. -/
private theorem grows {α : Type} {f : Build α} (q : Quietly f) {s t : Builder} {x : α}
    (run : f.run s = some (x, t)) (size : s.parent.size = s.values.size) :
    s.values.size ≤ t.values.size ∧ t.parent.size = t.values.size := by
  have qt := q run size
  have := qt.size
  have := qt.values size
  exact ⟨by omega, qt.values size⟩

/-- The first word of a gate output is new: it is the size of the values before the gate. -/
private theorem gate_new {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d, t)) :
    s.values.size ≤ d[0] ∧ d[0] < t.values.size := by
  have first := gate_first run
  refine ⟨by rw [first], ?_⟩
  simp only [gate, StateT.run_bind, StateT.run_get, pure_bind] at run
  split at run
  · cases run; simp at first ⊢
  · obtain ⟨⟨out, c⟩, read, rest⟩ := Option.bind_eq_some_iff.mp run
    cases rest
    exact (free_vector_range read _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))).2

private theorem guard_run {p : Prop} [Decidable p] {s t : Builder} {x : Unit}
    (run : (guard p : Build Unit).run s = some (x, t)) : p ∧ t = s := by
  by_cases h : p
  · simp [h] at run; exact ⟨h, run.symm⟩
  · simp [h] at run

private theorem addTo_cases {entry value : Val} : ∀ {d d' : List (Val × Val)} {s t : Builder},
    (OneHot.addTo d entry value).run s = some (d', t) →
    (∀ p ∈ d, p.1 ≠ value) ∧ d' = d ++ [(value, entry)] ∧ t = s ∨
      ∃ pre sum rest sum', d = pre ++ (value, sum) :: rest ∧ (sum.add entry).run s = some (sum', t) ∧
        d' = pre ++ (value, sum') :: rest
  | [], _, _, _, hrun => by cases hrun; exact .inl ⟨by simp, rfl, rfl⟩
  | (v, sum) :: rest, d', s, t, hrun => by
    by_cases hv : v = value
    · subst hv
      simp only [OneHot.addTo, ↓reduceIte] at hrun
      obtain ⟨x, u, h, ret⟩ := build_bind hrun
      cases ret
      exact .inr ⟨[], sum, rest, x, rfl, h, rfl⟩
    · simp only [OneHot.addTo, hv, ↓reduceIte] at hrun
      obtain ⟨x, u, h, ret⟩ := build_bind hrun
      cases ret
      rcases addTo_cases h with ⟨none, rfl, rfl⟩ | ⟨pre, sum', rest', sum'', rfl, hs, rfl⟩
      · exact .inl ⟨fun p m => by rcases List.mem_cons.mp m with rfl | m; exacts [hv, none p m], rfl, rfl⟩
      · exact .inr ⟨(v, sum) :: pre, sum', rest', sum'', rfl, hs, rfl⟩

private theorem addTo_ne_nil : ∀ {rest d d' : List (Val × Val)} {s t : Builder},
    (rest.foldlM (fun distinct (x : Val × Val) => OneHot.addTo distinct x.1 x.2) d).run s = some (d', t) →
    rest ≠ [] ∨ d ≠ [] → d' ≠ []
  | [], _, _, _, _, hrun, h => by cases hrun; exact h.resolve_left fun h' => h' rfl
  | x :: rest, d, d', s, t, hrun, _ => by
    rw [List.foldlM_cons] at hrun
    obtain ⟨d1, u, h, run'⟩ := build_bind hrun
    refine addTo_ne_nil run' (.inr ?_)
    rcases addTo_cases h with ⟨_, rfl, _⟩ | ⟨pre, _, _, _, _, _, rfl⟩ <;> simp

private theorem zip_sep {entries values : List Val} (h : entries.length = 2 ∨ (entries.map Val.cells).Nodup)
    (len : values.length = entries.length) (two : entries.length = 2 → values[0]? ≠ values[1]?) :
    (entries.zip values).Pairwise fun x y => x.2 = y.2 → x.1.cells ≠ y.1.cells := by
  rcases h with h | nd
  · match entries, values, h, len with
    | [e0, e1], [v0, v1], _, _ =>
      simp only [List.zip_cons_cons, List.zip_nil_right, List.pairwise_cons, List.mem_singleton, forall_eq,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      exact fun e => absurd (by simp [e]) (two rfl)
  · have p : ((entries.zip values).map Prod.fst).Pairwise fun a b => a.cells ≠ b.cells := by
      rw [List.map_fst_zip (Nat.le_of_eq len.symm)]
      exact List.pairwise_map.mp nd
    have p2 : (entries.zip values).Pairwise fun a b => a.1.cells ≠ b.1.cells :=
      (List.pairwise_map (f := Prod.fst) (R := fun a b : Val => a.cells ≠ b.cells)).mp p
    exact List.Pairwise.imp (S := fun x y : Val × Val => x.2 = y.2 → x.1.cells ≠ y.1.cells) (fun h _ => h) p2

theorem select_form (o : OneHot) (first : Val) (rest : List Val) :
    o.select (first :: rest) = (do
      guard ((first :: rest).length = o.entries.length)
      if ((first :: rest).all fun x => decide (x = first)) = true then pure first else do
        let distinct ← (o.entries.zip (first :: rest)).foldlM
          (fun distinct (x : Val × Val) => OneHot.addTo distinct x.1 x.2) []
        (distinct.filter fun x => decide (x.1 ≠ .constant 0)).foldlM
          (fun (acc : Val) ((value, sum) : Val × Val) => do acc.add (← sum.mul value)) (.constant 0)) := rfl

/-- A pair of the distinct values of a selection. Its value is a value of `done`. Its sum has cells below the size of
`t`, of an entry of `done` or of a gate output from `n` on. -/
private def SumNew (n : Nat) (t : Builder) (done : List (Val × Val)) (p : Val × Val) : Prop :=
  p.1 ∈ done.map Prod.snd ∧
    ∃ y, p.2.cells = some y ∧ y[0] < t.values.size ∧ ((∃ x ∈ done, p = (x.2, x.1)) ∨ n ≤ y[0])

private theorem sums_new {n : Nat} : ∀ {rest done d d' : List (Val × Val)} {s t : Builder},
    (rest.foldlM (fun distinct (x : Val × Val) => OneHot.addTo distinct x.1 x.2) d).run s = some (d', t) →
    s.parent.size = s.values.size → n ≤ s.values.size → (∀ x ∈ rest, ∃ y, x.1.cells = some y ∧ y[0] < n) →
    rest.Pairwise (fun x y => x.2 = y.2 → x.1.cells ≠ y.1.cells) →
    (∀ x ∈ done, ∀ y ∈ rest, x.2 = y.2 → x.1.cells ≠ y.1.cells) →
    (d.map Prod.fst).Nodup → (∀ p ∈ d, SumNew n s done p) →
    t.parent.size = t.values.size ∧ (d'.map Prod.fst).Nodup ∧ ∀ p ∈ d', SumNew n t (done ++ rest) p
  | [], done, d, d', s, t, hrun, size, _, _, _, _, nd, hd => by
    cases hrun; exact ⟨size, nd, by simpa using hd⟩
  | x :: rest, done, d, d', s, t, hrun, size, le, hx, pw, hdone, nd, hd => by
    rw [List.foldlM_cons] at hrun
    obtain ⟨d1, u, h, run'⟩ := build_bind hrun
    obtain ⟨su, usize⟩ := grows (OneHot.addTo_quiet _ _ _) h size
    obtain ⟨y, hy, yn⟩ := hx x List.mem_cons_self
    have keep : ∀ p, SumNew n s done p → SumNew n u (done ++ [x]) p := fun p ⟨m, z, hz, zb, o⟩ =>
      ⟨by simp only [List.map_append, List.mem_append]; exact .inl m, z, hz, Nat.lt_of_lt_of_le zb su,
        o.imp_left fun ⟨w, mw, e⟩ => ⟨w, List.mem_append_left _ mw, e⟩⟩
    have step : (d1.map Prod.fst).Nodup ∧ ∀ p ∈ d1, SumNew n u (done ++ [x]) p := by
      rcases addTo_cases h with ⟨absent, rfl, rfl⟩ | ⟨pre, sum, rest', sum', rfl, hs, rfl⟩
      · refine ⟨?_, fun p m => ?_⟩
        · rw [List.map_append, List.nodup_append]
          exact ⟨nd, by simp, fun a ma b mb e => by
            obtain ⟨p, mp, rfl⟩ := List.mem_map.mp ma
            exact absent p mp (by simpa [← e] using mb)⟩
        rcases List.mem_append.mp m with m | m
        · exact keep p (hd p m)
        · rw [List.mem_singleton.mp m]
          exact ⟨by simp, y, hy, by word_omega, .inl ⟨x, by simp, rfl⟩⟩
      · obtain ⟨m, z, hz, zb, o⟩ := hd (x.2, sum) (by simp)
        have differ : z ≠ y := by
          rcases o with ⟨w, mw, e⟩ | g
          · obtain ⟨e1, e2⟩ := Prod.mk.inj e
            intro zy
            exact hdone w mw x List.mem_cons_self e1.symm (by rw [← e2, hz, hy, zy])
          · intro zy; rw [zy] at g; word_omega
        obtain ⟨d2, hd2, hc⟩ := ((add_run hs hz hy).resolve_left fun ⟨e, _⟩ => differ e).2
        have g := gate_new hd2
        refine ⟨by simpa using nd, fun p mp => ?_⟩
        simp only [List.mem_append, List.mem_cons] at mp
        rcases mp with mp | rfl | mp
        · exact keep p (hd p (by simp [mp]))
        · exact ⟨(keep _ ⟨m, z, hz, zb, o⟩).1, d2, hc, g.2, .inr (by word_omega)⟩
        · exact keep p (hd p (by simp [mp]))
    obtain ⟨tsize, nd', hd'⟩ := sums_new run' usize (Nat.le_trans le su) (fun y m => hx y (by simp [m]))
      (List.pairwise_cons.mp pw).2
      (fun a ma b mb => by
        rcases List.mem_append.mp ma with ma | ma
        · exact hdone a ma b (by simp [mb])
        · rw [List.mem_singleton.mp ma]; exact (List.pairwise_cons.mp pw).1 b mb)
      step.1 step.2
    exact ⟨tsize, nd', by simpa using hd'⟩

/-- The sum so far of the products of a selection. It is the constant 0, or it has cells below the size of `t` that
are a gate output from `m` on or that come where no pair of the value 1 is left. -/
private def AccNew (m : Nat) (t : Builder) (acc : Val) (rest : List (Val × Val)) : Prop :=
  acc = .constant 0 ∨ ∃ x, acc.cells = some x ∧ x[0] < t.values.size ∧ (m ≤ x[0] ∨ ∀ p ∈ rest, p.1 ≠ .constant 1)

private theorem products_new {m : Nat} : ∀ {F : List (Val × Val)} {acc r : Val} {s t : Builder},
    (F.foldlM (fun (acc : Val) ((value, sum) : Val × Val) => do acc.add (← sum.mul value)) acc).run s =
      some (r, t) →
    s.parent.size = s.values.size → m ≤ s.values.size → (F.map Prod.fst).Nodup →
    (∀ p ∈ F, (∃ c, p.1 = .constant c ∧ c ≠ 0) ∧ ∃ y, p.2.cells = some y ∧ y[0] < m) → AccNew m s acc F →
    F ≠ [] → r.cells ≠ none
  | [], _, _, _, _, _, _, _, _, _, _, ne => absurd rfl ne
  | (value, sum) :: rest, acc, r, s, t, hrun, size, le, nd, hp, ha, _ => by
    rw [List.foldlM_cons] at hrun
    obtain ⟨a, u, h, run'⟩ := build_bind hrun
    dsimp only at h
    obtain ⟨term, w, hm, hadd⟩ := build_bind h
    obtain ⟨⟨c, rfl, c0⟩, y, hy, ym⟩ := hp (value, sum) List.mem_cons_self
    obtain ⟨nx, ndr⟩ := List.nodup_cons.mp (show (Val.constant c :: rest.map Prod.fst).Nodup from nd)
    obtain ⟨sw, wsize⟩ := grows (Val.mul_quiet _ _) hm size
    obtain ⟨wu, usize⟩ := grows (Val.add_quiet _ _) hadd wsize
    -- The product is the sum itself for the value 1, else a gate output from the size of `s` on.
    have fresh : c = 1 ∧ term.cells = some y ∧ w = s ∨
        ∃ d, term.cells = some d ∧ s.values.size ≤ d[0] ∧ d[0] < w.values.size := by
      rcases mul_none_right hm rfl with ⟨e, _⟩ | ⟨z, hz, hs⟩
      · rw [hy] at e; cases e
      rw [hy] at hz; cases hz
      rcases scale_run hs with ⟨e, _⟩ | ⟨e, rfl, rfl⟩ | ⟨u', r', d, hl, hg, rfl⟩
      · exact absurd e c0
      · exact .inl ⟨e, rfl, rfl⟩
      · have := (grows (Val.limbs_quiet _) hl size).1
        have g := gate_new hg
        exact .inr ⟨d, rfl, by word_omega, g.2⟩
    have next : AccNew m u a rest ∧ a.cells ≠ none := by
      have ok : ∀ d, a.cells = some d → d[0] < u.values.size → m ≤ d[0] → AccNew m u a rest ∧ a.cells ≠ none :=
        fun d hd b g => ⟨.inr ⟨d, hd, b, .inl g⟩, by rw [hd]; exact Option.some_ne_none d⟩
      rcases fresh with ⟨rfl, hc, rfl⟩ | ⟨d, hd, ds, dw⟩
      · rcases ha with rfl | ⟨x, hx, xb, g | none1⟩
        · obtain ⟨rfl, rfl⟩ := add_none_left hadd rfl
          refine ⟨.inr ⟨y, hc, by word_omega, .inr fun p mp e => nx ?_⟩, by simp [hc]⟩
          rw [← e]; exact List.mem_map_of_mem mp
        · obtain ⟨d2, hd2, hc2⟩ := ((add_run hadd hx hc).resolve_left fun ⟨e, _⟩ => by
            rw [e] at g; word_omega).2
          have := gate_new hd2
          exact ok d2 hc2 this.2 (by word_omega)
        · exact absurd rfl (none1 _ List.mem_cons_self)
      · rcases ha with rfl | ⟨x, hx, xb, _⟩
        · obtain ⟨rfl, rfl⟩ := add_none_left hadd rfl
          exact ok d hd dw (by word_omega)
        · obtain ⟨d2, hd2, hc2⟩ := ((add_run hadd hx hd).resolve_left fun ⟨e, _⟩ => by
            rw [e] at xb; word_omega).2
          have := gate_new hd2
          exact ok d2 hc2 this.2 (by word_omega)
    cases rest with
    | nil => cases run'; exact next.2
    | cons _ _ =>
      exact products_new run' usize (by word_omega) ndr (fun p mp => hp p (List.mem_cons_of_mem _ mp)) next.1
        (List.cons_ne_nil _ _)

/-- A selection of nonzero constants by a separate one-hot is a constant only where all its values are equal. -/
private theorem select_constant {o : OneHot} {values : List Val} {s t : Builder} {r : Val}
    (run : (o.select values).run s = some (r, t)) (size : s.parent.size = s.values.size)
    (hk : Pins.Front.OneHot.Separate s o) (hv : ∀ v ∈ values, ∃ c, v = .constant c ∧ c ≠ 0)
    (constant : r.cells = none) : ∀ v ∈ values, v = r := by
  cases values with
  | nil => exact fun v m => absurd m List.not_mem_nil
  | cons first rest =>
  rw [select_form] at run
  obtain ⟨_, u, g, run1⟩ := build_bind run
  obtain ⟨len, e⟩ := guard_run g
  rw [e] at run1
  split at run1
  · rename_i all
    cases run1
    exact fun v m => of_decide_eq_true (List.all_eq_true.mp all v m)
  rename_i all
  exfalso
  have two : ∃ v ∈ first :: rest, ∃ w ∈ first :: rest, v ≠ w := by
    simp only [List.all_eq_true, decide_eq_true_eq, not_forall] at all
    obtain ⟨v, m, ne⟩ := all
    exact ⟨v, m, first, List.mem_cons_self, ne⟩
  obtain ⟨cells, ns⟩ := hk.resolve_left fun one => by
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
  obtain ⟨d, w, hd, run2⟩ := build_bind run1
  have hx : ∀ x ∈ o.entries.zip (first :: rest), ∃ y, x.1.cells = some y ∧ y[0] < s.values.size := fun x m => by
    obtain ⟨c, hc, b⟩ := cells x.1 (List.of_mem_zip m).1
    have b0 : c[0] < s.parent.size := b 0
    exact ⟨c, hc, by rw [← size]; exact b0⟩
  obtain ⟨wsize, nd, hds⟩ := sums_new (n := s.values.size) (done := []) hd size (Nat.le_refl _) hx sep
    (by simp) (by simp) (by simp)
  have ne : d ≠ [] := addTo_ne_nil hd (.inl (by
    rw [Ne, List.zip_eq_nil_iff]; rintro (h | h)
    · rw [h] at len; simp at len
    · cases h))
  have vals : ∀ p ∈ d, p.1 ∈ first :: rest := fun p m => by
    have := (hds p m).1
    simp only [List.nil_append, List.map_snd_zip (Nat.le_of_eq len)] at this
    exact this
  have kept : d.filter (fun x => decide (x.1 ≠ .constant 0)) = d := List.filter_eq_self.mpr fun p m => by
    obtain ⟨c, e, c0⟩ := hv _ (vals p m)
    simp only [e, ne_eq, decide_eq_true_eq]
    exact fun h => c0 (Val.mk.inj h).2
  rw [kept] at run2
  refine products_new (m := w.values.size) run2 wsize (Nat.le_refl _) nd (fun p m => ⟨hv _ (vals p m), ?_⟩)
    (.inl rfl) ne constant
  obtain ⟨_, y, hy, yb, _⟩ := hds p m
  exact ⟨y, hy, yb⟩

/-- A span of a kappa whose one-hot fits is `x^(count 2^value)` where it is a constant. -/
theorem power_constant {kappa : OneHot} {count : Nat} {s t : Builder} {v : Val}
    (run : (power kappa count).run s = some (v, t)) (size : s.parent.size = s.values.size) (fits : SizeFits s kappa)
    (constant : v.cells = none) : v.offset = gpow (count * 2 ^ kappa.value) := by
  have all := select_constant run size fits.2.2.2 (fun x m => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact ⟨_, rfl, gpow_ne_zero _⟩) constant
  have := fits.2.1
  have := fits.2.2.1
  rw [← all (.constant (gpow (count * 2 ^ kappa.value)))
    (List.mem_map.mpr ⟨kappa.value, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)]
  rfl

/-- A product of nonzero constants and values with cells is a constant only where each factor is a constant. -/
theorem product_constant : ∀ {xs : List Val} {acc r : Val} {s t : Builder},
    (xs.foldlM Val.mul acc).run s = some (r, t) → s.parent.size = s.values.size →
    (acc.cells = none → acc.offset ≠ 0) → (∀ x ∈ xs, x.cells = none → x.offset ≠ 0) → r.cells = none →
    acc.cells = none ∧ (∀ x ∈ xs, x.cells = none) ∧ r.offset = acc.offset * (xs.map (·.offset)).prod
  | [], _, _, _, _, hrun, _, _, _, constant => by cases hrun; simpa using constant
  | x :: rest, acc, r, s, t, hrun, size, ha, hx, constant => by
    rw [List.foldlM_cons] at hrun
    obtain ⟨a, u, h, run'⟩ := build_bind hrun
    have scaled : ∀ z (k l : E), l ≠ 0 → (Val.scale z k l).run s = some (a, u) → a.cells ≠ Option.none :=
      fun z k l l0 hs => by
        rcases scale_run hs with ⟨e, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, rfl⟩
        · exact absurd e l0
        all_goals simp
    have hmul (an : a.cells = Option.none) :
        acc.cells = Option.none ∧ x.cells = Option.none ∧ a.offset = acc.offset * x.offset := by
      cases hc : x.cells with
      | none =>
        rcases mul_none_right h hc with ⟨e, rfl, _⟩ | ⟨z, _, hs⟩
        · exact ⟨e, rfl, rfl⟩
        · exact absurd an (scaled _ _ _ (hx x List.mem_cons_self hc) hs)
      | some y =>
        exfalso
        cases ha' : acc.cells with
        | none =>
          rcases mul_none_left h ha' with ⟨e, _⟩ | ⟨z, _, hs⟩
          · rw [hc] at e; cases e
          · exact scaled _ _ _ (ha ha') hs an
        | some z =>
          obtain ⟨_, _, _, _, d, _, _, rfl⟩ := mul_run h ha' hc size
          simp [Val.fromLimbs] at an
    obtain ⟨an, restNone, e⟩ := product_constant run' (grows (Val.mul_quiet _ _) h size).2
      (fun an => by
        obtain ⟨h1, h2, h3⟩ := hmul an
        rw [h3]; exact mul_ne_zero (ha h1) (hx x List.mem_cons_self h2))
      (fun z m => hx z (List.mem_cons_of_mem _ m)) constant
    obtain ⟨h1, h2, h3⟩ := hmul an
    refine ⟨h1, fun z m => ?_, by rw [e, h3, List.map_cons, List.prod_cons, mul_assoc]⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact h2
    · exact restNone z m

end Fresh

end VerifierCircuit.Proof
