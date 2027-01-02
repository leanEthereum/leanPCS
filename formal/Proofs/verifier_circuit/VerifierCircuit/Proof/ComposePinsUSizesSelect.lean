module

public import VerifierCircuit.Proof.ComposePinsUSizesOneHot
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # Selections of a one-hot

A selection of values of offset 0 has offset 0. A selection of distinct values with cells, or the constant 0, has cells
where the entries have cells. A selection of values with marked cells, and of offset 0 where they have none, has marked
cells, whatever the entries hold. A product with a constant other than 0 and 1 is a new alone gate output.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem OneHot.addTo_fresh {d : List (Val × Val)} {entry value : Val} (h : ∀ p ∈ d, p.1 ≠ value) :
    OneHot.addTo d entry value = pure (d ++ [(value,entry)]) := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨v,sum⟩ := p
    have hv : v ≠ value := h (v,sum) (by simp)
    simp only [OneHot.addTo,hv,↓reduceIte,ih fun q m => h q (by simp [m]),pure_bind,List.cons_append]

/-- `addTo` keeps each pair of another value and changes or adds only the pair of `value`. -/
private theorem addTo_run {entry value : Val} : ∀ {d d' : List (Val × Val)} {s t : Builder},
    (OneHot.addTo d entry value).run s = some (d',t) →
    (∀ p ∈ d', p.1 ≠ value → p ∈ d) ∧ ∀ p ∈ d, p.1 ≠ value → p ∈ d'
  | [], _, _, _, run => by cases run; simp
  | (v,sum) :: rest, d', s, t, run => by
    by_cases hv : v = value
    · subst hv
      simp only [OneHot.addTo,↓reduceIte] at run
      obtain ⟨x,u,_,ret⟩ := build_bind run
      cases ret
      refine ⟨fun p m ne => ?_,fun p m ne => ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · exact absurd rfl ne
        · exact List.mem_cons_of_mem _ m
      · rcases List.mem_cons.mp m with rfl | m
        · exact absurd rfl ne
        · exact List.mem_cons_of_mem _ m
    · simp only [OneHot.addTo,hv,↓reduceIte] at run
      obtain ⟨x,u,h,ret⟩ := build_bind run
      cases ret
      obtain ⟨keep,old⟩ := addTo_run h
      refine ⟨fun p m ne => ?_,fun p m ne => ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keep p m ne)
      · rcases List.mem_cons.mp m with rfl | m
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (old p m ne)

/-- One step of the sums of the entries of each value of a selection. -/
def addPair (d : List (Val × Val)) (x : Val × Val) : Build (List (Val × Val)) := OneHot.addTo d x.1 x.2

/-- One step of the sum of the scaled sums of a selection. -/
def addProduct (acc : Val) (x : Val × Val) : Build Val := do acc.add (← x.2.mul x.1)

/-- A selection of a nonempty list of values, with its two folds named. -/
theorem select_form (o : OneHot) (first : Val) (rest : List Val) :
    o.select (first :: rest) = (do
      guard ((first :: rest).length = o.entries.length)
      if ((first :: rest).all fun x => decide (x = first)) = true then pure first else do
        let distinct ← (o.entries.zip (first :: rest)).foldlM addPair []
        (distinct.filter fun x => decide (x.1 ≠ .constant 0)).foldlM addProduct (.constant 0)) := rfl

private theorem select_nil (o : OneHot) {s t : Builder} {r : Val} (run : (o.select []).run s = some (r,t)) : False := by
  unfold OneHot.select at run
  obtain ⟨_,u,_,run'⟩ := build_bind run
  simp at run'

private theorem distinct_values (S : List Val) : ∀ {pairs : List (Val × Val)} {d d' : List (Val × Val)}
    {s t : Builder}, (pairs.foldlM addPair d).run s = some (d',t) → (∀ p ∈ d, p.1 ∈ S) → (∀ p ∈ pairs, p.2 ∈ S) →
    ∀ p ∈ d', p.1 ∈ S
  | [], _, _, _, _, run, hd, _ => by cases run; exact hd
  | x :: rest, d, d', s, t, run, hd, hp => by
    rw [List.foldlM_cons] at run
    obtain ⟨d1,u,h,run'⟩ := build_bind run
    refine distinct_values S run' (fun p m => ?_) fun p m => hp p (by simp [m])
    by_cases e : p.1 = x.2
    · rw [e]; exact hp x (by simp)
    · exact hd p ((addTo_run h).1 p m e)

private theorem products_offset : ∀ {F : List (Val × Val)} {acc r : Val} {s t : Builder},
    (F.foldlM addProduct acc).run s = some (r,t) → PinState s → acc.offset = 0 → (∀ p ∈ F, p.1.offset = 0) →
    r.offset = 0
  | [], _, _, _, _, run, _, ha, _ => by cases run; exact ha
  | x :: rest, acc, r, s, t, run, st, ha, hp => by
    rw [List.foldlM_cons] at run
    obtain ⟨a,u,h,run'⟩ := build_bind run
    have q : Quiet s u := (by unfold addProduct; repeat quiet_step : Quietly (addProduct acc x)) h st.size
    unfold addProduct at h
    obtain ⟨m,w,hm,ha'⟩ := build_bind h
    refine products_offset run' (q.state st) ?_ fun p mp => hp p (by simp [mp])
    rw [add_offset ha',ha,mul_offset_zero hm st (.inr (hp x (by simp)))]; exact add_zero _

/-- A selection of values of offset 0 has offset 0. -/
theorem OneHot.select_offset {o : OneHot} {values : List Val} {s t : Builder} {r : Val}
    (run : (o.select values).run s = some (r,t)) (st : PinState s) (hv : ∀ v ∈ values, v.offset = 0) :
    r.offset = 0 := by
  cases values with
  | nil => exact (select_nil o run).elim
  | cons first rest =>
    rw [select_form] at run
    obtain ⟨_,u,g,run1⟩ := build_bind run
    have qg := Quietly.guard _ g st.size
    split at run1
    · cases run1; exact hv _ List.mem_cons_self
    · obtain ⟨d,w,hd,run2⟩ := build_bind run1
      have qd := Quietly.fold _ _ (fun _ _ => OneHot.addTo_quiet _ _ _) hd (qg.values st.size)
      have vals := distinct_values (first :: rest) hd (by simp) fun p m => (List.of_mem_zip m).2
      exact products_offset run2 ((qg.trans qd).state st) rfl fun p m => hv _ (vals p (List.mem_of_mem_filter m))

private theorem distinct_cells : ∀ {pairs : List (Val × Val)} {pre : List Val} {d d' : List (Val × Val)}
    {s t : Builder}, (pairs.foldlM addPair d).run s = some (d',t) → (∀ p ∈ pairs, p.1.cells ≠ none) →
    ((pre ++ pairs.map Prod.snd).filter fun x => decide (x ≠ .constant 0)).Nodup → (∀ p ∈ d, p.1 ∈ pre) →
    (∀ v ∈ pre, v ≠ .constant 0 → ∃ p ∈ d, p.1 = v) → (∀ p ∈ d, p.1 ≠ .constant 0 → p.2.cells ≠ none) →
    (∀ v ∈ pre ++ pairs.map Prod.snd, v ≠ .constant 0 → ∃ p ∈ d', p.1 = v) ∧
      ∀ p ∈ d', p.1 ≠ .constant 0 → p.2.cells ≠ none
  | [], _, _, _, _, _, run, _, _, _, h2, h3 => by cases run; exact ⟨fun v m => h2 v (by simpa using m),h3⟩
  | (e,v) :: rest, pre, d, d', s, t, run, he, nd, h1, h2, h3 => by
    rw [List.foldlM_cons] at run
    obtain ⟨d1,u,h,run'⟩ := build_bind run
    change (OneHot.addTo d e v).run s = some (d1,u) at h
    have nd' : (((pre ++ [v]) ++ rest.map Prod.snd).filter fun x => decide (x ≠ .constant 0)).Nodup := by
      simpa using nd
    have fresh (nz : v ≠ .constant 0) : v ∉ pre := by
      intro m
      rw [List.map_cons,List.filter_append,List.nodup_append] at nd
      exact nd.2.2 v (List.mem_filter.mpr ⟨m,by simpa using nz⟩) v
        (List.mem_filter.mpr ⟨List.mem_cons_self,by simpa using nz⟩) rfl
    have step : (∀ p ∈ d1, p.1 ∈ pre ++ [v]) ∧ (∀ w ∈ pre ++ [v], w ≠ .constant 0 → ∃ p ∈ d1, p.1 = w) ∧
        ∀ p ∈ d1, p.1 ≠ .constant 0 → p.2.cells ≠ none := by
      by_cases nz : v = .constant 0
      · obtain ⟨keep,old⟩ := addTo_run h
        refine ⟨fun p m => ?_,fun w m nw => ?_,fun p m np => h3 p (keep p m (nz ▸ np)) np⟩
        · by_cases e' : p.1 = v
          · simp [e']
          · exact List.mem_append_left _ (h1 p (keep p m e'))
        · have wp : w ∈ pre := by
            rcases List.mem_append.mp m with m | m
            · exact m
            · exact absurd (List.mem_singleton.mp m ▸ nz) nw
          obtain ⟨p,mp,rfl⟩ := h2 w wp nw
          exact ⟨p,old p mp (nz ▸ nw),rfl⟩
      · rw [OneHot.addTo_fresh fun p m e' => fresh nz (by rw [← e']; exact h1 p m)] at h
        cases h
        refine ⟨fun p m => ?_,fun w m nw => ?_,fun p m np => ?_⟩
        · rcases List.mem_append.mp m with m | m
          · exact List.mem_append_left _ (h1 p m)
          · rw [List.mem_singleton.mp m]; simp
        · rcases List.mem_append.mp m with m | m
          · obtain ⟨p,mp,rfl⟩ := h2 w m nw
            exact ⟨p,List.mem_append_left _ mp,rfl⟩
          · exact ⟨(v,e),by simp,(List.mem_singleton.mp m).symm⟩
        · rcases List.mem_append.mp m with m | m
          · exact h3 p m np
          · rw [List.mem_singleton.mp m]; exact he (e,v) (by simp)
    obtain ⟨a,b⟩ := distinct_cells run' (fun p m => he p (by simp [m])) nd' step.1 step.2.1 step.2.2
    exact ⟨fun w m => a w (by simpa using m),b⟩

theorem product_step {s t : Builder} {acc a : Val} {x : Val × Val} (run : (addProduct acc x).run s = some (a,t))
    (st : PinState s) (h1 : x.1.cells ≠ none) (h2 : x.2.cells ≠ none) (ha : acc.cells = none ∨ Celled s acc) :
    Celled t a := by
  unfold addProduct at run
  obtain ⟨m,u,hm,run'⟩ := build_bind run
  obtain ⟨c1,hc1⟩ := Option.ne_none_iff_exists'.mp h1
  obtain ⟨c2,hc2⟩ := Option.ne_none_iff_exists'.mp h2
  obtain ⟨d,hd,al,lo,_⟩ := mul_gate hm st hc2 hc1
  have q := Val.mul_quiet _ _ hm st.size
  have su := q.state st
  have bd : Bound u d := AloneCells.bound al su
  rcases ha with ha | ⟨x,hx,bx⟩
  · obtain ⟨rfl,rfl⟩ := add_none_left run' ha
    exact ⟨d,hd,bd⟩
  · rcases add_run run' hx hd with ⟨e,_⟩ | ⟨_,c,hc,h⟩
    · exact absurd e (ne_of_new bx lo)
    · exact ⟨c,h,fun i => ((gate_cells hc su).1 i).1⟩

private theorem products_cells : ∀ {F : List (Val × Val)} {acc r : Val} {s t : Builder},
    (F.foldlM addProduct acc).run s = some (r,t) → PinState s → (∀ p ∈ F, p.1.cells ≠ none ∧ p.2.cells ≠ none) →
    (acc.cells = none ∨ Celled s acc) → (F ≠ [] ∨ Celled s acc) → Celled t r
  | [], _, _, _, _, run, _, _, _, hn => by
    cases run; exact hn.resolve_left fun h => h rfl
  | x :: rest, acc, r, s, t, run, st, hp, ha, _ => by
    rw [List.foldlM_cons] at run
    obtain ⟨a,u,h,run'⟩ := build_bind run
    have q : Quiet s u := (by unfold addProduct; repeat quiet_step : Quietly (addProduct acc x)) h st.size
    have ca := product_step h st (hp x (by simp)).1 (hp x (by simp)).2 ha
    exact products_cells run' (q.state st) (fun p m => hp p (by simp [m])) (.inr ca) (.inr ca)

/-- A selection of distinct values with cells, or the constant 0, has cells where one value is not 0 and the entries
of the one-hot have cells. -/
theorem OneHot.select_cells {o : OneHot} {values : List Val} {s t : Builder} {r : Val}
    (run : (o.select values).run s = some (r,t)) (st : PinState s) (ho : Shaped o)
    (hv : ∀ v ∈ values, v ≠ .constant 0 → v.cells ≠ none)
    (nd : (values.filter fun x => decide (x ≠ .constant 0)).Nodup) (one : ∃ v ∈ values, v ≠ .constant 0) :
    r.cells ≠ none := by
  cases values with
  | nil => exact (select_nil o run).elim
  | cons first rest =>
    rw [select_form] at run
    obtain ⟨_,u,g,run1⟩ := build_bind run
    obtain ⟨len,rfl⟩ := guard_run g
    obtain ⟨v,mv,nv⟩ := one
    split at run1
    · rename_i all
      cases run1
      have e := of_decide_eq_true (List.all_eq_true.mp all v mv)
      exact hv _ List.mem_cons_self (e ▸ nv)
    · rename_i all
      have cells : ∀ e ∈ o.entries, e.cells ≠ none := by
        rcases ho with ho | ho
        · rw [ho] at len
          obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
          simp at all
        · exact ho
      obtain ⟨d,w,hd,run2⟩ := build_bind run1
      have qd := Quietly.fold _ _ (fun _ _ => OneHot.addTo_quiet _ _ _) hd st.size
      have snd : (o.entries.zip (first :: rest)).map Prod.snd = first :: rest :=
        List.map_snd_zip (Nat.le_of_eq len)
      obtain ⟨has,sums⟩ := distinct_cells (pre := []) hd (fun p m => cells _ (List.of_mem_zip m).1)
        (by simpa [snd] using nd) (by simp) (by simp) (by simp)
      have vals := distinct_values (first :: rest) hd (by simp) fun p m => (List.of_mem_zip m).2
      obtain ⟨p,mp,rfl⟩ := has v (by simpa [snd] using mv) nv
      refine (products_cells run2 (qd.state st) (fun p' m => ?_) (.inl rfl) (.inl ?_)).cells
      · have m' := List.mem_filter.mp m
        have np : p'.1 ≠ .constant 0 := by simpa using m'.2
        exact ⟨hv _ (vals p' m'.1) np,sums p' m'.1 np⟩
      · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨mp,by simpa using nv⟩)

/-- A selection runs only on a nonempty list of values. -/
theorem OneHot.select_ne_nil {o : OneHot} {values : List Val} {s t : Builder} {r : Val}
    (run : (o.select values).run s = some (r,t)) : values ≠ [] := by
  rintro rfl; exact select_nil o run

/-- A selection of the constant 0 alone is the constant 0. -/
theorem OneHot.select_zeros {o : OneHot} {values : List Val} {s t : Builder} {r : Val}
    (run : (o.select values).run s = some (r,t)) (h : ∀ v ∈ values, v = .constant 0) : r = .constant 0 := by
  cases values with
  | nil => exact (select_nil o run).elim
  | cons first rest =>
    rw [select_form] at run
    obtain ⟨_,u,_,run1⟩ := build_bind run
    have all : ((first :: rest).all fun x => decide (x = first)) = true :=
      List.all_eq_true.mpr fun x m => decide_eq_true ((h x m).trans (h first List.mem_cons_self).symm)
    rw [ite_eq_left all] at run1
    cases run1; exact h _ List.mem_cons_self

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop}

private theorem products_scaled (M : Mark ok G) : ∀ {F : List (Val × Val)} {acc r : Val} {s t : Builder},
    (F.foldlM addProduct acc).run s = some (r,t) → PinState s → ok s → Marked G s acc →
    (∀ p ∈ F, Scaler G s p.1) → Marked G t r
  | [], _, _, _, _, run, _, _, ha, _ => by cases run; exact ha
  | x :: rest, acc, r, s, t, run, st, o, ha, hp => by
    rw [List.foldlM_cons] at run
    obtain ⟨a,u,h,run'⟩ := build_bind run
    unfold addProduct at h
    obtain ⟨m,w,hm,ha'⟩ := build_bind h
    have q1 := Val.mul_quiet _ _ hm st.size
    have q2 := Val.add_quiet _ _ ha' (q1.values st.size)
    have mm := mul_scaled_right M hm st o (hp x (by simp))
    have ma := add_marked M ha' (q1.state st) (M.ok_quiet q1 o) (ha.quiet M q1) mm
    exact products_scaled M run' ((q1.trans q2).state st) (M.ok_quiet (q1.trans q2) o) ma
      fun p mp => (hp p (by simp [mp])).quiet M (q1.trans q2)

/-- A selection of values with marked cells and offset 0 where they have none has marked cells, whatever the entries
hold. -/
theorem OneHot.select_scaled (M : Mark ok G) {o : OneHot} {values : List Val} {s : Builder}
    (hv : ∀ v ∈ values, Scaler G s v) : Ends ok s (o.select values) fun t r => Marked G t r := by
  intro r t run st o'
  cases values with
  | nil => exact (select_nil o run).elim
  | cons first rest =>
    rw [select_form] at run
    obtain ⟨_,u,g,run1⟩ := build_bind run
    obtain ⟨-,rfl⟩ := guard_run g
    split at run1
    · cases run1; exact (hv _ List.mem_cons_self).2
    · obtain ⟨d,w,hd,run2⟩ := build_bind run1
      have qd := Quietly.fold _ _ (fun _ _ => OneHot.addTo_quiet _ _ _) hd st.size
      have vals := distinct_values (first :: rest) hd (by simp) fun p m => (List.of_mem_zip m).2
      exact products_scaled M run2 (qd.state st) (M.ok_quiet qd o') (Marked.constant 0)
        fun p m => (hv _ (vals p (List.mem_of_mem_filter m))).quiet M qd

end

/-- Alone cells outside the touched words stay alone. -/
theorem AloneCells.reach {old : List Word} {s t : Builder} {x : Ext} (h : AloneCells s x) (r : Reach old s t)
    (avoid : ∀ w ∈ x.toList, w ∉ old) : AloneCells t x :=
  fun i => (h i).imp_right fun ⟨a,d⟩ => ⟨r.alone _ a (avoid _ (by simp)),d⟩

/-- An alone value stays alone in a reach that touches no word. -/
theorem AloneVal.reach {s t : Builder} {v : Val} (h : AloneVal s v) (r : Reach [] s t) : AloneVal t v :=
  let ⟨x,hx,al⟩ := h; ⟨x,hx,AloneCells.reach al r fun _ _ m => absurd m List.not_mem_nil⟩

/-- A product of a value with cells and a constant other than 0 and 1 is a new alone gate output. -/
theorem mul_constant_gate {s t : Builder} {a v : Val} {c : E} (run : (a.mul (.constant c)).run s = some (v,t))
    (st : PinState s) (ha : a.cells ≠ none) (h0 : c ≠ 0) (h1 : c ≠ 1) : GateOut s.parent.size t v := by
  rcases mul_none_right run rfl with ⟨h,_⟩ | ⟨x,_,hs⟩
  · exact absurd h ha
  · exact scale_gate hs st h0 h1

/-- A new gate output lies below its builder. -/
theorem GateOut.bound {n : Nat} {t : Builder} {v : Val} (h : GateOut n t v) (st : PinState t) : Marked Bound t v :=
  fun x hx => let ⟨d,hd,al,_,_⟩ := h; by rw [hd] at hx; cases hx; exact AloneCells.bound al st

end VerifierCircuit.Proof.Pins.Front
