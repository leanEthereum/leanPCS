module

public import VerifierCircuit.Proof.ComposePinsUSizesFresh
public import VerifierCircuit.Proof.ComposePinsUSizesOrder
public import VerifierCircuit.Proof.ComposePinsUSizesSelect
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # Selections of a separate one-hot

A selection of a separate one-hot sums the entries of each value and scales each sum by its value. Each sum has cells,
so a selection of constants other than 0 and 1 is a new alone gate output, and a selection of the constants 0 and 1
and of older values with cells is the constant 0 or has cells.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open Spec.Field Spec.VerifierCircuit

/-- A sum with an older left side and a new alone gate output on the right is a new alone gate output. -/
private theorem add_gate_right {n : Nat} {s t : Builder} {a b v : Val} (run : (a.add b).run s = some (v,t))
    (st : PinState s) (ha : Marked (Off (· < n)) s a) (hb : GateOut n s b) : GateOut n t v := by
  obtain ⟨d,hd,al,lo,nw⟩ := hb
  cases hac : a.cells with
  | none => obtain ⟨rfl,rfl⟩ := add_none_left run hac; exact ⟨d,hd,al,lo,nw⟩
  | some x =>
    rcases add_run run hac hd with ⟨e,_⟩ | ⟨_,d',hd',h⟩
    · have h0 : x[0] < n := ha x hac 0
      rw [e] at h0; word_omega
    · exact (GateOut.gate (Quiet.refl s) st hd' h).mono (GateOut.le_size ⟨d,hd,al,lo,nw⟩)

/-- `addTo` adds the entry to the sum of the first pair of its value, or appends a pair. -/
theorem addTo_cases {entry value : Val} : ∀ {d d' : List (Val × Val)} {s t : Builder},
    (OneHot.addTo d entry value).run s = some (d',t) →
    (∀ p ∈ d, p.1 ≠ value) ∧ d' = d ++ [(value,entry)] ∧ t = s ∨
      ∃ pre sum rest sum', d = pre ++ (value,sum) :: rest ∧ (sum.add entry).run s = some (sum',t) ∧
        d' = pre ++ (value,sum') :: rest
  | [], _, _, _, run => by cases run; exact .inl ⟨by simp,rfl,rfl⟩
  | (v,sum) :: rest, d', s, t, run => by
    by_cases hv : v = value
    · subst hv
      simp only [OneHot.addTo,↓reduceIte] at run
      obtain ⟨x,u,h,ret⟩ := build_bind run
      cases ret
      exact .inr ⟨[],sum,rest,x,rfl,h,rfl⟩
    · simp only [OneHot.addTo,hv,↓reduceIte] at run
      obtain ⟨x,u,h,ret⟩ := build_bind run
      cases ret
      rcases addTo_cases h with ⟨none,rfl,rfl⟩ | ⟨pre,sum',rest',sum'',rfl,hs,rfl⟩
      · exact .inl ⟨fun p m => by rcases List.mem_cons.mp m with rfl | m; exacts [hv,none p m],rfl,rfl⟩
      · exact .inr ⟨(v,sum) :: pre,sum',rest',sum'',rfl,hs,rfl⟩

/-- A pair of `distinct` holds a value of the selection and the sum of the entries of that value. The sum is an entry
whose value it holds, or a new alone gate output. -/
private def SumOk (n : Nat) (t : Builder) (pairs : List (Val × Val)) (p : Val × Val) : Prop :=
  p.2.cells ≠ none ∧ Marked Bound t p.2 ∧ ((∃ x ∈ pairs, p = (x.2,x.1)) ∨ GateOut n t p.2)

/-- The sums of the entries of each value have cells where two entries with the same cells have different values. -/
private theorem sums_ok {n : Nat} : ∀ {rest done : List (Val × Val)} {d d' : List (Val × Val)} {s t : Builder},
    (rest.foldlM (fun distinct (x : Val × Val) => OneHot.addTo distinct x.1 x.2) d).run s = some (d',t) →
    PinState s → n ≤ s.parent.size → (∀ x ∈ rest, x.1.cells ≠ none ∧ Marked (Off (· < n)) s x.1) →
    rest.Pairwise (fun x y => x.2 = y.2 → x.1.cells ≠ y.1.cells) →
    (∀ x ∈ done, ∀ y ∈ rest, x.2 = y.2 → x.1.cells ≠ y.1.cells) →
    (d.map Prod.fst).Nodup → (∀ p ∈ d, p.1 ∈ done.map Prod.snd ∧ SumOk n s done p) →
    Quiet s t ∧ (d'.map Prod.fst).Nodup ∧ ∀ p ∈ d', p.1 ∈ (done ++ rest).map Prod.snd ∧ SumOk n t (done ++ rest) p
  | [], done, d, d', s, t, run, st, _, _, _, _, nd, hd => by
    cases run; exact ⟨Quiet.refl _,nd,by simpa using hd⟩
  | x :: rest, done, d, d', s, t, run, st, le, hx, pw, hdone, nd, hd => by
    rw [List.foldlM_cons] at run
    obtain ⟨d1,u,h,run'⟩ := build_bind run
    have q := OneHot.addTo_quiet _ _ _ h st.size
    have su := q.state st
    have step : (d1.map Prod.fst).Nodup ∧ ∀ p ∈ d1, p.1 ∈ (done ++ [x]).map Prod.snd ∧ SumOk n u (done ++ [x]) p := by
      have keep : ∀ p, p.1 ∈ done.map Prod.snd ∧ SumOk n s done p →
          p.1 ∈ (done ++ [x]).map Prod.snd ∧ SumOk n u (done ++ [x]) p := fun p ⟨m,c,b,o⟩ =>
        ⟨by simp only [List.map_append,List.mem_append]; exact .inl m,c,b.quiet bound_mark q,
          o.imp (fun ⟨y,my,e⟩ => ⟨y,List.mem_append_left _ my,e⟩) fun g => g.quiet q⟩
      rcases addTo_cases h with ⟨none,rfl,rfl⟩ | ⟨pre,sum,rest',sum',rfl,hs,rfl⟩
      · refine ⟨?_,fun p m => ?_⟩
        · rw [List.map_append,List.nodup_append]
          exact ⟨nd,by simp,fun a ma b mb e => by
            obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ma
            exact none p mp (by simpa [← e] using mb)⟩
        rcases List.mem_append.mp m with m | m
        · exact keep p (hd p m)
        · rw [List.mem_singleton.mp m]
          refine ⟨by simp,(hx x (by simp)).1,fun y hy i => ?_,.inl ⟨x,by simp,rfl⟩⟩
          exact Nat.lt_of_lt_of_le ((hx x (by simp)).2 y hy i) le
      · have hsum := hd (x.2,sum) (by simp)
        obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (hx x (by simp)).1
        obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hsum.2.1
        have fresh : GateOut n u sum' := by
          rcases hsum.2.2.2 with ⟨w,mw,e⟩ | g
          · obtain ⟨e1,e2⟩ := Prod.mk.inj e
            rcases add_run hs hz hy with ⟨e,_⟩ | ⟨_,d2,hd2,h2⟩
            · exact absurd (by rw [← e2,hz,hy,e]) (hdone w mw x (by simp) e1.symm)
            · exact (GateOut.gate (Quiet.refl s) st hd2 h2).mono le
          · exact add_gate hs st g fun c hc i => (hx x (by simp)).2 c hc i
        refine ⟨by simpa using nd,fun p m => ?_⟩
        simp only [List.mem_append,List.mem_cons] at m
        rcases m with m | rfl | m
        · exact keep p (hd p (by simp [m]))
        · refine ⟨(keep _ hsum).1,?_,fresh.bound su,.inr fresh⟩
          obtain ⟨c,hc,_⟩ := fresh; rw [hc]; exact Option.some_ne_none c
        · exact keep p (hd p (by simp [m]))
    obtain ⟨q',nd',hd'⟩ := sums_ok run' su (Nat.le_trans le q.size)
      (fun y m => ⟨(hx y (by simp [m])).1,fun c hc i => (hx y (by simp [m])).2 c hc i⟩) (List.pairwise_cons.mp pw).2
      (fun a ma b mb => by
        rcases List.mem_append.mp ma with ma | ma
        · exact hdone a ma b (by simp [mb])
        · rw [List.mem_singleton.mp ma]; exact (List.pairwise_cons.mp pw).1 b mb)
      step.1 step.2
    exact ⟨q.trans q',nd',by simpa using hd'⟩

/-- A value that a selection scales a sum by is the constant 1, another constant other than 0, or a value with cells. -/
def ValueOk (v : Val) : Prop := v = .constant 1 ∨ (∃ c, v = .constant c ∧ c ≠ 0 ∧ c ≠ 1) ∨ v.cells ≠ none

/-- The sum of the products so far is the constant 0, a new alone gate output, or older cells once the pair of the
constant 1 is past. -/
private def AccOk (n : Nat) (t : Builder) (acc : Val) (rest : List (Val × Val)) : Prop :=
  acc = .constant 0 ∨ GateOut n t acc ∨ acc.cells ≠ none ∧ Marked (Off (· < n)) t acc ∧ ∀ p ∈ rest, p.1 ≠ .constant 1

/-- The products of older sums by their distinct values sum to the constant 0 or to a value with cells. With no value
the constant 1, they sum to a new alone gate output. -/
private theorem products_ok {n : Nat} : ∀ {F : List (Val × Val)} {acc r : Val} {s t : Builder},
    (F.foldlM (fun (acc : Val) ((value, sum) : Val × Val) => do acc.add (← sum.mul value)) acc).run s = some (r,t) →
    PinState s → n ≤ s.parent.size → (F.map Prod.fst).Nodup →
    (∀ p ∈ F, ValueOk p.1 ∧ p.2.cells ≠ none ∧ Marked (Off (· < n)) s p.2) → AccOk n s acc F →
    Quiet s t ∧ (F ≠ [] → r.cells ≠ none) ∧
      ((∀ p ∈ F, p.1 ≠ .constant 1) → (acc = .constant 0 ∨ GateOut n s acc) → r = .constant 0 ∨ GateOut n t r)
  | [], _, _, _, _, run, _, _, _, _, _ => by
    cases run; exact ⟨Quiet.refl _,fun h => absurd rfl h,fun _ h => h⟩
  | (value,sum) :: rest, acc, r, s, t, run, st, le, nd, hp, ha => by
    rw [List.foldlM_cons] at run
    obtain ⟨a,u,h,run'⟩ := build_bind run
    dsimp only at h
    obtain ⟨m,w,hm,hadd⟩ := build_bind h
    have q1 := Val.mul_quiet _ _ hm st.size
    have q2 := Val.add_quiet _ _ hadd (q1.values st.size)
    have sw := q1.state st
    obtain ⟨vx,cx,bx⟩ := hp (value,sum) (by simp)
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp cx
    obtain ⟨nx,ndr⟩ := List.nodup_cons.mp (show (value :: rest.map Prod.fst).Nodup from nd)
    have rest1 (e : value = .constant 1) : ∀ p ∈ rest, p.1 ≠ .constant 1 := fun p mp e' =>
      nx (by rw [e,← e']; exact List.mem_map_of_mem mp)
    -- The product is the sum itself for the value 1, else a new alone gate output.
    have term : value = .constant 1 ∧ m.cells = some y ∧ w = s ∨
        value ≠ .constant 1 ∧ GateOut s.parent.size w m := by
      rcases vx with e | ⟨c,e,c0,c1⟩ | cv
      · subst e
        rcases mul_none_right hm rfl with ⟨h',_⟩ | ⟨z,hz,hs⟩
        · rw [hy] at h'; cases h'
        · rw [hy] at hz; cases hz
          simp only [Val.scale,Val.constant] at hs
          simp at hs
          obtain ⟨rfl,rfl⟩ := hs
          exact .inl ⟨rfl,rfl,rfl⟩
      · subst e
        exact .inr ⟨fun e' => c1 (Val.mk.inj e').2,mul_constant_gate hm st cx c0 c1⟩
      · obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp cv
        exact .inr ⟨fun e => (by rw [e] at hz; cases hz),mul_gate hm st hy hz⟩
    have older : Marked (Off (· < s.parent.size)) s acc ∨ acc = .constant 0 := by
      rcases ha with h0 | ⟨d,hd,al,_,_⟩ | ⟨_,hb,_⟩
      · exact .inr h0
      · exact .inl fun z hz => by rw [hd] at hz; cases hz; exact AloneCells.bound al st
      · exact .inl fun z hz i => Nat.lt_of_lt_of_le (hb z hz i) le
    -- The sum with the product has cells. It is the product itself or a new alone gate output.
    have next : AccOk n u a rest ∧ a.cells ≠ none ∧ (value ≠ .constant 1 → (acc = .constant 0 ∨ GateOut n s acc) →
        GateOut n u a) := by
      rcases term with ⟨e,hc,rfl⟩ | ⟨ne,g⟩
      · rcases ha with rfl | g | ⟨_,_,none1⟩
        · obtain ⟨rfl,rfl⟩ := add_none_left hadd rfl
          exact ⟨.inr (.inr ⟨by simp [hc],fun z hz => by simp [hc] at hz; subst hz; exact bx y hy,rest1 e⟩),
            by simp [hc],fun h' => absurd e h'⟩
        · have g' := add_gate hadd sw g fun z hz => by rw [hc] at hz; cases hz; exact bx y hy
          exact ⟨.inr (.inl g'),by obtain ⟨d,hd,_⟩ := g'; rw [hd]; exact Option.some_ne_none d,fun h' => absurd e h'⟩
        · exact absurd e (none1 (value,sum) (by simp))
      · have g' : GateOut n u a := by
          rcases older with ob | rfl
          · exact (add_gate_right hadd sw ob g).mono le
          · obtain ⟨rfl,rfl⟩ := add_none_left hadd rfl
            exact (g.cells rfl).mono le
        exact ⟨.inr (.inl g'),by obtain ⟨d,hd,_⟩ := g'; rw [hd]; exact Option.some_ne_none d,fun _ _ => g'⟩
    have su := q2.state sw
    obtain ⟨q',hr,hg⟩ := products_ok run' su (Nat.le_trans le (Nat.le_trans q1.size q2.size)) ndr
      (fun p mp => hp p (by simp [mp])) next.1
    refine ⟨(q1.trans q2).trans q',fun _ => ?_,fun no h0 => hg (fun p mp => no p (by simp [mp]))
      (.inr (next.2.2 (no (value,sum) (by simp)) h0))⟩
    cases rest with
    | nil => cases run'; exact next.2.1
    | cons _ _ => exact hr (List.cons_ne_nil _ _)

private theorem addTo_ne_nil : ∀ {rest d d' : List (Val × Val)} {s t : Builder},
    (rest.foldlM (fun distinct (x : Val × Val) => OneHot.addTo distinct x.1 x.2) d).run s = some (d',t) →
    rest ≠ [] ∨ d ≠ [] → d' ≠ []
  | [], _, _, _, _, run, h => by cases run; exact h.resolve_left fun h' => h' rfl
  | x :: rest, d, d', s, t, run, _ => by
    rw [List.foldlM_cons] at run
    obtain ⟨d1,u,h,run'⟩ := build_bind run
    refine addTo_ne_nil run' (.inr ?_)
    rcases addTo_cases h with ⟨_,rfl,_⟩ | ⟨pre,_,_,_,_,_,rfl⟩ <;> simp

/-- Entries with different cells, or two entries with different values, give each value at most one entry of the same
cells. -/
theorem zip_sep {entries values : List Val} (h : entries.length = 2 ∨ (entries.map Val.cells).Nodup)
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

/-- A selection of a one-hot whose entries have allocated cells, and whose entries with the same cells have different
values, is one of its values where all are equal, else the constant 0 or a value with cells. A selection of values
other than the constants 0 and 1 is then a new alone gate output. -/
theorem select_class {o : OneHot} {values : List Val} {s t : Builder} {r : Val}
    (run : (o.select values).run s = some (r,t)) (st : PinState s) (hk : OneHot.Separate s o)
    (hv : ∀ v ∈ values, v = .constant 0 ∨ ValueOk v) :
    Quiet s t ∧ ((∀ v ∈ values, v = r) ∨ (r = .constant 0 ∨ r.cells ≠ none) ∧
      ((∀ v ∈ values, v ≠ .constant 0 ∧ v ≠ .constant 1) → GateOut s.parent.size t r)) := by
  have q := OneHot.select_quiet _ _ run st.size
  refine ⟨q,?_⟩
  cases values with
  | nil => unfold OneHot.select at run; obtain ⟨_,u,_,run'⟩ := build_bind run; simp at run'
  | cons first rest =>
  rw [select_form] at run
  obtain ⟨_,u,g,run1⟩ := build_bind run
  obtain ⟨len,e⟩ := guard_run g
  rw [e] at run1
  split at run1
  · rename_i all
    cases run1
    exact .inl fun v m => of_decide_eq_true (List.all_eq_true.mp all v m)
  rename_i all
  have two : ∃ v ∈ first :: rest, ∃ w ∈ first :: rest, v ≠ w := by
    simp only [List.all_eq_true,decide_eq_true_eq,not_forall] at all
    obtain ⟨v,m,ne⟩ := all
    exact ⟨v,m,first,List.mem_cons_self,ne⟩
  obtain ⟨cells,ns⟩ := hk.resolve_left fun one => by
    rw [one] at len
    obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
    obtain ⟨v,mv,w,mw,ne⟩ := two
    simp only [List.mem_singleton] at mv mw
    exact ne (mv.trans mw.symm)
  have sep := zip_sep ns len fun l2 => by
    obtain ⟨second,rfl⟩ := List.length_eq_one_iff.mp (show rest.length = 1 by simp at len; omega)
    obtain ⟨v,mv,w,mw,ne⟩ := two
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,ne_eq,Option.some.injEq]
    intro e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mv mw
    rcases mv with rfl | rfl <;> rcases mw with rfl | rfl <;> simp_all
  obtain ⟨d,w,hd,run2⟩ := build_bind run1
  have hx : ∀ x ∈ o.entries.zip (first :: rest), x.1.cells ≠ none ∧ Marked (Off (· < s.parent.size)) s x.1 :=
    fun x m => by
      obtain ⟨c,hc,b⟩ := cells x.1 (List.of_mem_zip m).1
      exact ⟨by rw [hc]; exact Option.some_ne_none c,fun z hz => by rw [hc] at hz; cases hz; exact b⟩
  obtain ⟨qd,nd,hds⟩ := sums_ok (n := s.parent.size) (done := []) hd st (Nat.le_refl _) hx sep (by simp) (by simp)
    (by simp)
  have sw := qd.state st
  have ne : d ≠ [] := addTo_ne_nil hd (.inl (by
    rw [Ne,List.zip_eq_nil_iff]; rintro (h | h)
    · rw [h] at len; simp at len
    · cases h))
  have vals : ∀ p ∈ d, p.1 ∈ first :: rest := fun p m => by
    have := (hds p m).1
    simp only [List.nil_append,List.map_snd_zip (Nat.le_of_eq len)] at this
    exact this
  have hF : ∀ p ∈ d.filter fun x => decide (x.1 ≠ .constant 0),
      ValueOk p.1 ∧ p.2.cells ≠ none ∧ Marked (Off (· < w.parent.size)) w p.2 := fun p m => by
    have m' := List.mem_filter.mp m
    have np : p.1 ≠ .constant 0 := by simpa using m'.2
    obtain ⟨_,c,b,_⟩ := hds p m'.1
    exact ⟨(hv _ (vals p m'.1)).resolve_left np,c,fun z hz i => b z hz i⟩
  have ndF : ((d.filter fun x => decide (x.1 ≠ .constant 0)).map Prod.fst).Nodup :=
    nd.sublist (List.Sublist.map _ List.filter_sublist)
  obtain ⟨_,hr,hg⟩ := products_ok run2 sw (Nat.le_refl _) ndF hF (.inl rfl)
  refine .inr ⟨?_,fun none01 => ?_⟩
  · by_cases e : d.filter (fun x => decide (x.1 ≠ .constant 0)) = []
    · rw [e] at run2; cases run2; exact .inl rfl
    · exact .inr (hr e)
  · have all : d.filter (fun x => decide (x.1 ≠ .constant 0)) = d :=
      List.filter_eq_self.mpr fun p m => by simpa using (none01 _ (vals p m)).1
    rw [all] at hr hg
    rcases hg (fun p m => (none01 _ (vals p m)).2) (.inl rfl) with e | g
    · exact absurd (by rw [e]; rfl) (hr ne)
    · exact g.mono qd.size

/-- `x` has the odd order `2^64 - 1`, so `x^(c 2^k)` is not 1 for `0 < c < 2^64 - 1`. -/
theorem gpow_mul_ne_one {c : Nat} (k : Nat) (h0 : 0 < c) (h1 : c < 2 ^ 64 - 1) :
    Spec.Verifier.gpow (c * 2 ^ k) ≠ 1 := fun h => by
  have cop : Nat.Coprime (2 ^ 64 - 1) (2 ^ k) := Nat.Coprime.pow_right k (by decide)
  have := Nat.le_of_dvd h0 (cop.dvd_of_dvd_mul_right (gpow_eq_one_dvd h))
  omega

theorem gpow_ne_double {c : Nat} (k : Nat) (h0 : 0 < c) (h1 : c < 2 ^ 64 - 1) :
    Spec.Verifier.gpow (c * 2 ^ k) ≠ Spec.Verifier.gpow (c * 2 ^ (k + 1)) := fun h => by
  have sq : Spec.Verifier.gpow (c * 2 ^ (k + 1)) = Spec.Verifier.gpow (c * 2 ^ k) * Spec.Verifier.gpow (c * 2 ^ k) := by
    simp only [Spec.Verifier.gpow,← pow_add]; congr 1; rw [pow_succ,← Nat.mul_assoc,Nat.mul_two]
  rw [sq] at h
  exact gpow_mul_ne_one k h0 h1 (mul_left_cancel₀ (gpow_ne_zero _) (by rw [mul_one]; exact h)).symm

/-- A span of a separate one-hot is `x^(count 2^low)` where the one-hot has one entry, else a new alone gate output. -/
theorem power_class {kappa : OneHot} {count : Nat} {s t : Builder} {v : Val}
    (run : (Universal.power kappa count).run s = some (v,t)) (st : PinState s) (hk : OneHot.Separate s kappa)
    (h0 : 0 < count) (h1 : count < 2 ^ 64 - 1) :
    Quiet s t ∧ (kappa.entries.length = 1 ∧ v = .constant (Spec.Verifier.gpow (count * 2 ^ kappa.low)) ∨
      GateOut s.parent.size t v) := by
  unfold Universal.power at run
  have q := OneHot.select_quiet _ _ run st.size
  have pos : 0 < kappa.entries.length := by
    have ne := OneHot.select_ne_nil run
    unfold OneHot.select at run; obtain ⟨_,u,g,_⟩ := build_bind run
    obtain ⟨hl,_⟩ := guard_run g
    rw [← hl]; exact List.length_pos_of_ne_nil ne
  have len : kappa.high + 1 - kappa.low = kappa.entries.length := by unfold OneHot.high; omega
  rw [len] at run
  refine ⟨q,?_⟩
  by_cases one : kappa.entries.length = 1
  · rw [one] at run
    simp only [List.range'_one,List.map_cons,List.map_nil] at run
    rw [select_form] at run
    obtain ⟨_,u,g,run1⟩ := build_bind run
    obtain ⟨_,rfl⟩ := guard_run g
    simp at run1
    obtain ⟨rfl,rfl⟩ := run1
    exact .inl ⟨one,rfl⟩
  obtain ⟨n,hn⟩ : ∃ n, kappa.entries.length = n + 2 := ⟨kappa.entries.length - 2,by omega⟩
  have hv : ∀ x ∈ (List.range' kappa.low kappa.entries.length).map fun k =>
      Val.constant (Spec.Verifier.gpow (count * 2 ^ k)), x ≠ .constant 0 ∧ x ≠ .constant 1 := fun x m => by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    exact ⟨fun e => gpow_ne_zero _ (Val.mk.inj e).2,fun e => gpow_mul_ne_one k h0 h1 (Val.mk.inj e).2⟩
  have differ : ((List.range' kappa.low kappa.entries.length).map fun k =>
      Val.constant (Spec.Verifier.gpow (count * 2 ^ k)))[0]? ≠
      ((List.range' kappa.low kappa.entries.length).map fun k =>
        Val.constant (Spec.Verifier.gpow (count * 2 ^ k)))[1]? := by
    rw [hn]; simp only [List.range'_succ,List.map_cons]
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,ne_eq,Option.some.injEq]
    exact fun e => gpow_ne_double kappa.low h0 h1 (Val.mk.inj e).2
  obtain ⟨_,cls⟩ := select_class run st hk
    fun x m => by
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
      exact .inr (.inr (.inl ⟨_,rfl,gpow_ne_zero _,gpow_mul_ne_one k h0 h1⟩))
  rcases cls with all | ⟨_,g⟩
  · apply absurd _ differ
    rw [hn]; simp only [List.range'_succ,List.map_cons,List.getElem?_cons_zero,List.getElem?_cons_succ]
    rw [hn] at all
    simp only [List.range'_succ,List.map_cons,List.mem_cons] at all
    rw [all _ (.inl rfl),all _ (.inr (.inl rfl))]
  · exact .inr (g hv)

/-- What `layOut` reads of a kappa of the order. The one-hot is separate with its least value below its value. The mask
holds the constant 1 and values with cells. The step is a constant other than 0 and 1, or has allocated cells. -/
structure KappaOk (s : Builder) (k : Universal.Kappa) : Prop where
  separate : OneHot.Separate s k.oneHot
  low : k.oneHot.low ≤ k.oneHot.value
  mask : ∀ v ∈ k.mask, v = .constant 1 ∨ v.cells ≠ none
  step : (∃ c, k.step = .constant c ∧ c ≠ 0 ∧ c ≠ 1) ∨ k.step.cells ≠ none ∧ Marked Bound s k.step

/-- A kappa of `KappaOk` stays one in a larger builder. -/
theorem KappaOk.grow {s t : Builder} {k : Universal.Kappa} (h : KappaOk s k) (le : s.parent.size ≤ t.parent.size) :
    KappaOk t k :=
  ⟨h.separate.grow le,h.low,h.mask,h.step.imp_right fun ⟨c,b⟩ => ⟨c,fun x hx i => Nat.lt_of_lt_of_le (b x hx i) le⟩⟩

end VerifierCircuit.Proof.Pins.Front
