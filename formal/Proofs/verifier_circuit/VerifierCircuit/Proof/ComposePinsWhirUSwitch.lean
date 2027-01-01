module

public import VerifierCircuit.Proof.ComposePinsSwitchWhir
public import VerifierCircuit.Proof.ComposePinsUSizesInput
import Batteries.Control.Lemmas

/-! # The WHIR frame of switched steps

`CellsFrom s t xs v` states that the cells of `v` are none, the cells of a value of `xs`, or new alone cells. `add`,
`mul` with a right side of offset zero, `mul` with a constant, `mux` of two values of offset zero and the selection
of a one-hot make such values, so none of them takes the cells of a selector. `Held n` states that each held
challenge is new since word `n` and has offset zero. The selection of two held challenges keeps that, so a switched
step keeps `Reach [] s₁` and `Held` where its step does, and a switched sample gives a new value of offset zero. Two
values whose words lie on two sides of a bound share no word (`Front.Apart`).
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit VerifierCircuit.Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The cells of `v` are none, the cells of a value of `xs`, or new alone cells. -/
def CellsFrom (s t : Builder) (xs : List Val) (v : Val) : Prop :=
  v.cells = none ∨ (∃ a ∈ xs, v.cells = a.cells) ∨ AloneVal t v ∧ NewVal s.parent.size v

/-- The cell words of `v` are allocated before word `n`. -/
def Below (n : Nat) (v : Val) : Prop := ∀ w ∈ cellWords v, w < n

section
variable {s t u : Builder} {xs ys : List Val} {a b v : Val}

/-- Two values of equal cells have the same cell words. -/
theorem cellWords_eq (e : v.cells = a.cells) : cellWords v = cellWords a := by
  simp [cellWords,e]

/-- A value with the cells of an alone value is alone. -/
theorem AloneVal.of_cells (e : v.cells = a.cells) (h : AloneVal t a) : AloneVal t v := by
  unfold AloneVal; rw [e]; exact h

/-- A value with the cells of a new value is new. -/
theorem NewVal.of_cells {n : Nat} (e : v.cells = a.cells) (h : NewVal n a) : NewVal n v := by
  unfold NewVal; rw [e]; exact h

/-- A value of `xs` is made from `xs`. -/
theorem CellsFrom.self (m : a ∈ xs) : CellsFrom s t xs a := .inr (.inl ⟨a,m,rfl⟩)

/-- A quiet step keeps the new cells alone. -/
theorem CellsFrom.quiet (h : CellsFrom s t xs v) (q : Quiet t u) : CellsFrom s u xs v :=
  h.imp_right (Or.imp_right fun ⟨al,nw⟩ => ⟨al.quiet q,nw⟩)

/-- The cells of a value made from values of `ys`, each made from values of `xs`, are made from values of `xs`. -/
theorem CellsFrom.bind (h : CellsFrom u t ys v) (hy : ∀ a ∈ ys, CellsFrom s u xs a) (q : Quiet u t)
    (le : s.parent.size ≤ u.parent.size) : CellsFrom s t xs v := by
  rcases h with n | ⟨a,m,e⟩ | ⟨al,nw⟩
  · exact .inl n
  · rcases hy a m with n | ⟨c,mc,ec⟩ | ⟨al,nw⟩
    · exact .inl (e.trans n)
    · exact .inr (.inl ⟨c,mc,e.trans ec⟩)
    · exact .inr (.inr ⟨(al.quiet q).of_cells e,nw.of_cells e⟩)
  · exact .inr (.inr ⟨al,nw.mono le⟩)

/-- A property of the words of `xs` that new words have holds for the words of `v`. -/
theorem CellsFrom.cells {P : Word → Prop} (h : CellsFrom s t xs v) (g : Grows P s) (hx : ∀ a ∈ xs, Cells P a) :
    Cells P v := by
  rcases h with n | ⟨a,m,e⟩ | ⟨-,nw⟩
  · exact cells_none n
  · intro w hw; exact hx a m w (cellWords_eq e ▸ hw)
  · exact newVal_cells nw g

/-- The cells of `v` are allocated where the cells of `xs` are. -/
theorem CellsFrom.below (h : CellsFrom s t xs v) (st : PinState t)
    (hx : ∀ a ∈ xs, ∀ w ∈ cellWords a, w < t.parent.size) : ∀ w ∈ cellWords v, w < t.parent.size := by
  rcases h with n | ⟨a,m,e⟩ | ⟨al,-⟩
  · intro w hw; simp [cellWords,n] at hw
  · intro w hw; exact hx a m w (cellWords_eq e ▸ hw)
  · exact aloneVal_bounded al st

/-- The cells of `v` are new since `n` where the cells of `xs` are. -/
theorem CellsFrom.newVal {n : Nat} (h : CellsFrom s t xs v) (le : n ≤ s.parent.size) (hx : ∀ a ∈ xs, NewVal n a) :
    NewVal n v := by
  rcases h with n' | ⟨a,m,e⟩ | ⟨-,nw⟩
  · intro x hx'; rw [n'] at hx'; cases hx'
  · exact (hx a m).of_cells e
  · exact nw.mono le

/-- A value of offset zero made from query values is a query value. -/
theorem CellsFrom.query {s₁ : Builder} (h : CellsFrom s t xs v) (st : PinState t) (le : s₁.parent.size ≤ s.parent.size)
    (hx : ∀ a ∈ xs, QueryVal s₁ t a) (z : v.offset = 0) : QueryVal s₁ t v := by
  refine ⟨z,fun w m => ?_⟩
  have new := (h.cells (P := fun w => w = 0 ∨ s₁.parent.size ≤ w) ⟨.inl rfl,fun _ h => .inr (Nat.le_trans le h)⟩
    fun a ma w' mw => ((hx a ma).2 w' mw).imp_right fun h => h.1) w m
  have lt := h.below st (fun a ma w' mw => ((hx a ma).2 w' mw).elim (fun z => z ▸ Nat.lt_trans Nat.zero_lt_one st.base)
    fun h => h.2) w m
  exact new.imp_right fun h => ⟨h,lt⟩

/-- A value made from values whose cells are none or alone has cells that are none or alone. -/
theorem CellsFrom.lone {xs : List Val} (h : CellsFrom s t xs v) (hx : ∀ a ∈ xs, Lone t a) : Lone t v := by
  rcases h with n | ⟨a,m,e⟩ | ⟨al,-⟩
  · exact .inl n
  · rcases hx a m with n | al
    · exact .inl (e.trans n)
    · exact .inr (al.of_cells e)
  · exact .inr al

/-- `Apart` states that no word other than word 0 is a cell word of both values. -/
theorem apart_iff : Front.Apart a b ↔ ∀ w ∈ cellWords a, w ∈ cellWords b → w = 0 := by
  constructor
  · intro h w ma mb
    cases ha : a.cells with
    | none => simp [cellWords,ha] at ma
    | some x =>
      cases hb : b.cells with
      | none => simp [cellWords,hb] at mb
      | some y => exact h x y ha hb w (by simpa [cellWords,ha] using ma) (by simpa [cellWords,hb] using mb)
  · intro h x y ha hb w ma mb
    exact h w (by simpa [cellWords,ha] using ma) (by simpa [cellWords,hb] using mb)

/-- Values whose words lie on two sides of a bound share no word. -/
theorem apart_of_lt {n : Nat} (ha : ∀ w ∈ cellWords a, w < n) (hb : NewVal n b) : Front.Apart a b := by
  refine apart_iff.mpr fun w ma mb => ?_
  have lt := ha w ma
  cases hbc : b.cells with
  | none => simp [cellWords,hbc] at mb
  | some y =>
    simp only [cellWords,hbc] at mb
    obtain ⟨i,rfl⟩ := vec_mem mb
    exact (hb y hbc i).resolve_right (Nat.not_le_of_lt lt)

/-- `Apart` is symmetric. -/
theorem Apart.symm (h : Front.Apart a b) : Front.Apart b a :=
  apart_iff.mpr fun w mb ma => apart_iff.mp h w ma mb

/-- A value without cells shares no word. -/
theorem apart_none (h : a.cells = none) : Front.Apart a b := apart_iff.mpr fun w m => by simp [cellWords,h] at m

/-- Apartness depends only on the cells. -/
theorem Apart.of_cells (e : v.cells = a.cells) (h : Front.Apart a b) : Front.Apart v b :=
  apart_iff.mpr fun w m => apart_iff.mp h w (cellWords_eq e ▸ m)

/-- A sum takes the cells of one side, no cells or new cells. -/
theorem add_from (run : (a.add b).run s = some (v,t)) (st : PinState s) :
    CellsFrom s t [a,b] v ∧ v.offset = a.offset + b.offset ∧ Quiet s t := by
  refine ⟨?_,add_offset run,Val.add_quiet _ _ run st.size⟩
  cases ha : a.cells with
  | none => obtain ⟨rfl,-⟩ := add_none_left run ha; exact .inr (.inl ⟨b,by simp,rfl⟩)
  | some x =>
    cases hb : b.cells with
    | none => obtain ⟨rfl,-⟩ := add_none_right run hb; exact .inr (.inl ⟨a,by simp,rfl⟩)
    | some y =>
      rcases (add_cells run st ha hb).2 with ⟨n,-⟩ | h
      · exact .inl n
      · exact .inr (.inr h)

/-- A product with a right side of offset zero takes no cell of the left side. -/
theorem mul_from_right (run : (a.mul b).run s = some (v,t)) (st : PinState s) (zb : b.offset = 0) :
    CellsFrom s t [b] v ∧ v.offset = 0 ∧ Quiet s t := by
  refine ⟨?_,(mul_offset_zero a b (.inr zb)).run run,Val.mul_quiet _ _ run st.size⟩
  cases ha : a.cells with
  | none =>
    rcases mul_none_left run ha with ⟨-,rfl,-⟩ | ⟨y,hy,hs⟩
    · exact .inl rfl
    · rcases scale_cells hs st with ⟨-,rfl,-⟩ | ⟨-,rfl,-⟩ | ⟨-,al,nw⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨b,by simp,hy.symm⟩)
      · exact .inr (.inr ⟨al,nw⟩)
  | some x =>
    cases hb : b.cells with
    | none =>
      rcases mul_none_right run hb with ⟨h,-⟩ | ⟨x',hx,hs⟩
      · rw [ha] at h; cases h
      · rw [zb] at hs
        rcases scale_cells hs st with ⟨-,rfl,-⟩ | ⟨h1,-⟩ | ⟨-,al,nw⟩
        · exact .inl rfl
        · exact absurd h1 (by decide)
        · exact .inr (.inr ⟨al,nw⟩)
    | some y => obtain ⟨al,nw,-⟩ := mul_cells run st ha hb; exact .inr (.inr ⟨al,nw⟩)

/-- A product with a constant of a left side of offset zero takes only the cells of the left side. -/
theorem mul_from_const (run : (a.mul b).run s = some (v,t)) (st : PinState s) (hb : b.cells = none)
    (za : a.offset = 0) : CellsFrom s t [a] v ∧ v.offset = 0 ∧ Quiet s t := by
  refine ⟨?_,(mul_offset_zero a b (.inl za)).run run,Val.mul_quiet _ _ run st.size⟩
  rcases mul_none_right run hb with ⟨-,rfl,-⟩ | ⟨x,hx,hs⟩
  · exact .inl rfl
  · rcases scale_cells hs st with ⟨-,rfl,-⟩ | ⟨-,rfl,-⟩ | ⟨-,al,nw⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨a,by simp,hx.symm⟩)
    · exact .inr (.inr ⟨al,nw⟩)

/-- A selection of two values of offset zero takes no cell of the selector. -/
theorem mux_from {sel on off : Val} (run : (mux sel on off).run s = some (v,t)) (st : PinState s)
    (zon : on.offset = 0) (zoff : off.offset = 0) : CellsFrom s t [on,off] v ∧ v.offset = 0 ∧ Quiet s t := by
  have q := mux_quiet sel on off run st.size
  unfold mux at run
  by_cases one : sel = .constant 1
  · simp only [one,↓reduceIte] at run; cases run; exact ⟨.self (by simp),zon,q⟩
  by_cases zero : sel = .constant 0
  · simp only [zero,↓reduceIte,constant_one_ne_zero] at run; cases run; exact ⟨.self (by simp),zoff,q⟩
  simp only [one,zero,↓reduceIte] at run
  obtain ⟨⟨d,s1⟩,hd,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p,s2⟩,hp,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨fd,od,q1⟩ := add_from hd st
  have zd : d.offset = 0 := by rw [od,zon,zoff]; exact add_zero 0
  obtain ⟨fp,op,q2⟩ := mul_from_right hp (q1.state st) zd
  obtain ⟨fv,ov,q3⟩ := add_from run ((q1.trans q2).state st)
  refine ⟨fv.bind (fun c m => ?_) q3 (q1.trans q2).size,by rw [ov,op,zoff]; exact add_zero 0,q⟩
  rcases List.mem_cons.mp m with rfl | m
  · exact fp.bind (fun c' m' => by rw [List.mem_singleton.mp m']; exact fd) q2 q1.size
  · rw [List.mem_singleton.mp m]; exact .self (by simp)

/-- A fold keeps an invariant that each step keeps. -/
theorem Ends.foldlM {α β : Type} (xs : List α) (init : β) (f : β → α → Build β) (I : β → Builder → Prop)
    (h0 : I init s) (step : ∀ x ∈ xs, ∀ b q, I b q → Ends q (f b x) I) : Ends s (xs.foldlM f init) I := by
  induction xs generalizing s init with
  | nil => exact Ends.pure h0
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact Ends.bind (step x List.mem_cons_self init s h0) fun b q hb =>
      ih b hb fun y m => step y (List.mem_cons_of_mem _ m)

/-- `addTo` keeps the first values of its list and adds its value. -/
theorem addTo_fst {d r : List (Val × Val)} {entry value : Val} (run : (OneHot.addTo d entry value).run s = some (r,t)) :
    ∀ p ∈ r, p.1 = value ∨ ∃ p' ∈ d, p.1 = p'.1 := by
  induction d generalizing s r with
  | nil =>
    simp only [OneHot.addTo] at run
    cases run
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact .inl rfl
  | cons p rest ih =>
    obtain ⟨w,sum⟩ := p
    rw [OneHot.addTo] at run
    split at run
    · obtain ⟨⟨x,s'⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
      cases run
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inr ⟨(w,sum),List.mem_cons_self,rfl⟩
      · exact .inr ⟨q,List.mem_cons_of_mem _ hq,rfl⟩
    · obtain ⟨⟨x,s'⟩,hx,run⟩ := Option.bind_eq_some_iff.mp run
      cases run
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inr ⟨(w,sum),List.mem_cons_self,rfl⟩
      · rcases ih hx q hq with e | ⟨p',m,e⟩
        · exact .inl e
        · exact .inr ⟨p',List.mem_cons_of_mem _ m,e⟩

/-- A selection by a one-hot of values of offset zero takes no cell of the one-hot. -/
theorem select_from {o : OneHot} {values : List Val} (run : (o.select values).run s = some (v,t)) (st : PinState s)
    (z : ∀ a ∈ values, a.offset = 0) : CellsFrom s t values v ∧ v.offset = 0 ∧ Quiet s t := by
  have q := OneHot.select_quiet o values run st.size
  refine (show Ends s (o.select values) fun v t => Quiet s t → CellsFrom s t values v ∧ v.offset = 0 from ?_).run
    run q |>.imp_right fun h => ⟨h,q⟩
  unfold OneHot.select
  refine Ends.bind Ends.guard fun _ q1 ⟨_,e1⟩ => ?_
  subst q1
  cases values with
  | nil => exact Ends.fail
  | cons first rest =>
    dsimp only
    split
    · exact Ends.pure fun _ => ⟨.self List.mem_cons_self,z first List.mem_cons_self⟩
    refine Ends.bind (Ends.foldlM _ _ _ (fun d q => Quiet s q ∧ ∀ p ∈ d, p.1 ∈ first :: rest) ⟨Quiet.refl _,by simp⟩
      fun x m d q ⟨qq,hd⟩ => ⟨fun {r q'} h => ⟨qq.trans (OneHot.addTo_quiet _ _ _ h (qq.values st.size)),
        fun p hp => (addTo_fst h p hp).elim (fun e => e ▸ (List.of_mem_zip m).2) fun ⟨p',m',e⟩ => e ▸ hd p' m'⟩⟩)
      fun d q2 ⟨q12,hd⟩ => ?_
    refine (Ends.foldlM _ _ _ (fun acc q => Quiet s q ∧ CellsFrom s q (first :: rest) acc ∧ acc.offset = 0)
      ⟨q12,.inl rfl,rfl⟩ fun x m acc q ⟨qq,hacc,zacc⟩ => ?_).imp fun _ _ ⟨_,h,z'⟩ _ => ⟨h,z'⟩
    have mx := hd x (List.mem_filter.mp m).1
    refine Ends.bind ⟨fun h => mul_from_right h (qq.state st) (z _ mx)⟩ fun mv q3 ⟨fm,zm,q3'⟩ => ?_
    refine ⟨fun {a q4} h => ?_⟩
    obtain ⟨fa,za,q4'⟩ := add_from h ((qq.trans q3').state st)
    refine ⟨qq.trans (q3'.trans q4'),fa.bind (fun c mc => ?_) q4' (qq.trans q3').size,
      by rw [za,zacc,zm]; exact add_zero 0⟩
    rcases List.mem_cons.mp mc with rfl | mc
    · exact hacc.quiet q3'
    · rw [List.mem_singleton.mp mc]; exact fm.bind (fun c' m' => by rw [List.mem_singleton.mp m']; exact .self mx) q3'
        qq.size

end

/-- A map over a list keeps an invariant of the outputs so far that each step keeps. -/
theorem WEnds.mapList {α β : Type} {s : Builder} {tr : Transcript} (xs : List α) {f : α → Walk β}
    (I : List β → Transcript → Builder → Prop) (h0 : I [] tr s)
    (step : ∀ x ∈ xs, ∀ ys u q, I ys u q → WEnds q u (f x) fun y u' q' => I (ys ++ [y]) u' q') :
    WEnds s tr (xs.mapM f) (fun ys u t => I ys u t) := by
  suffices h : ∀ pre u q, I pre u q → WEnds q u (xs.mapM f) (fun ys u t => I (pre ++ ys) u t) by
    simpa using h [] tr s h0
  induction xs with
  | nil => intro pre u q h; exact WEnds.pure (by simpa using h)
  | cons x xs ih =>
    intro pre u q h
    rw [List.mapM_cons]
    refine WEnds.bind (step x List.mem_cons_self pre u q h) fun y u1 q1 h1 => ?_
    refine WEnds.bind (ih (fun x m => step x (List.mem_cons_of_mem _ m)) (pre ++ [y]) u1 q1 h1) fun ys u2 q2 h2 => ?_
    exact WEnds.pure (by simpa using h2)

/-- Two facts of each run are a fact of each run. -/
theorem WEnds.and {α : Type} {s : Builder} {tr : Transcript} {f : Walk α} {P Q : α → Transcript → Builder → Prop}
    (hp : WEnds s tr f P) (hq : WEnds s tr f Q) : WEnds s tr f fun x u t => P x u t ∧ Q x u t :=
  ⟨fun run => ⟨hp.run run,hq.run run⟩⟩

/-- A map over a list returns one output for each input. -/
theorem WEnds.mapM_length {α β : Type} {s : Builder} {tr : Transcript} (xs : List α) (f : α → Walk β) :
    WEnds s tr (xs.mapM f) fun ys _ _ => ys.length = xs.length := by
  induction xs generalizing s tr with
  | nil => exact WEnds.pure rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact WEnds.bind ⟨fun _ => trivial⟩ fun _ _ _ _ => WEnds.bind ih fun _ _ _ h => WEnds.pure (by simp [h])

/-- A new allocated word is a query value. -/
theorem queryVal_ofWord {s₁ t : Builder} {w : Word} (lo : s₁.parent.size ≤ w) (hi : w < t.parent.size) :
    QueryVal s₁ t (Val.ofWord w) := by
  refine ⟨rfl,fun x m => ?_⟩
  simp only [cellWords,Val.ofWord,Val.fromLimbs,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact .inr ⟨lo,hi⟩
  · exact .inl rfl
  · exact .inl rfl

/-- The constant zero is a query value. -/
theorem queryVal_zero {s₁ t : Builder} : QueryVal s₁ t (Val.constant 0) :=
  ⟨rfl,fun _ m => by simp [cellWords,Val.constant] at m⟩

/-- Two branches with the same continuation bind the branch first. -/
theorem ite_bind {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c] (x y : m α) (f : α → m β) :
    (if c then x >>= f else y >>= f) = (if c then x else y) >>= f := by
  split <;> rfl

/-- A branch without a first step binds a pure value. -/
theorem ite_bind_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (c : Prop) [Decidable c] (x : m α)
    (a : α) (f : α → m β) : (if c then x >>= f else f a) = (if c then x else pure a) >>= f := by
  split <;> simp

/-- An entry of a list with a default is an entry of the list or the default. -/
theorem getD_mem_or (xs : List Val) (i : Nat) (d : Val) : xs.getD i d ∈ xs ∨ xs.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[i]? with
  | none => exact .inr rfl
  | some v => exact .inl (List.mem_of_getElem? h)

/-- An entry of an array is an entry of the array or the default. -/
theorem getElem!_mem_or (xs : Array Val) (i : Nat) : xs[i]! ∈ xs ∨ xs[i]! = default := by
  by_cases h : i < xs.size
  · exact .inl (by rw [getElem!_pos xs i h]; exact Array.getElem_mem h)
  · exact .inr (getElem!_neg xs i h)

/-- Each held challenge is new since word `n` and has offset zero, as `Sponge.challenge` makes it. -/
def Held (n : Nat) (tr : Transcript) : Prop := ∀ c, tr.sponge.ground = some c → NewVal n c ∧ c.offset = 0

section
variable {s t : Builder} {tr : Transcript}

/-- The constant zero is new since any word. -/
theorem newVal_zero {n : Nat} : NewVal n (Val.constant 0) := fun _ hx => by cases hx

/-- A transcript without a held challenge holds only new challenges. -/
theorem held_none {n : Nat} (h : tr.sponge.ground = none) : Held n tr := fun c hc => by rw [h] at hc; cases hc

/-- A selection of two new values of offset zero is a new value of offset zero. -/
theorem mux_newVal {n : Nat} {sel on off v : Val} (run : (mux sel on off).run s = some (v,t)) (st : PinState s)
    (le : n ≤ s.parent.size) (hon : NewVal n on ∧ on.offset = 0) (hoff : NewVal n off ∧ off.offset = 0) :
    NewVal n v ∧ v.offset = 0 := by
  obtain ⟨f,z,-⟩ := mux_from run st hon.2 hoff.2
  refine ⟨f.newVal le fun a m => ?_,z⟩
  rcases List.mem_cons.mp m with rfl | m
  · exact hon.1
  · rw [List.mem_singleton.mp m]; exact hoff.1

/-- The selection of two sponges keeps the held challenges new with offset zero. -/
theorem Mux.sponge_held {n : Nat} {on keep sp : Sponge} {sel : Val} (run : (Mux.mux on sel keep).run s = some (sp,t))
    (st : PinState s) (le : n ≤ s.parent.size) (hon : ∀ c, on.ground = some c → NewVal n c ∧ c.offset = 0)
    (hkeep : ∀ c, keep.ground = some c → NewVal n c ∧ c.offset = 0) :
    ∀ c, sp.ground = some c → NewVal n c ∧ c.offset = 0 := by
  simp only [Mux.mux,StateT.run_bind] at run
  obtain ⟨⟨_,s1⟩,g1,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,s2⟩,g2,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨ps,s3⟩,hp,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨lanes,s4⟩,hl,run⟩ := Option.bind_eq_some_iff.mp run
  have q4 : Quiet s s4 := by
    have q1 := Quietly.guard _ g1 st.size
    have q2 := Quietly.guard _ g2 (q1.values st.size)
    have q3 := (Quietly.list _ fun _ => by repeat quiet_step) hp ((q1.trans q2).values st.size)
    exact ((q1.trans q2).trans q3).trans (Mux.vector_quiet _ _ _ hl (((q1.trans q2).trans q3).values st.size))
  split at run
  · next a b ha hb =>
    obtain ⟨⟨c,s5⟩,hc,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨c',s5'⟩,hc',e⟩ := Option.bind_eq_some_iff.mp hc
    cases e
    cases run
    intro c'' e''
    cases e''
    exact mux_newVal hc' (q4.state st) (Nat.le_trans le q4.size) (hon a ha) (hkeep b hb)
  · cases run; intro c h; cases h

/-- A sample is the held challenge or a new challenge. It has offset zero and leaves no held challenge. -/
theorem sponge_sample_held {n : Nat} (sp : Sponge) (st : PinState s) (le : n ≤ s.parent.size)
    (g : ∀ c, sp.ground = some c → NewVal n c ∧ c.offset = 0) :
    Ends s sp.sample (fun r t => Quiet s t ∧ r.2.ground = none ∧ NewVal n r.1 ∧ r.1.offset = 0) := by
  unfold Sponge.sample
  split
  · next c hc => exact Ends.pure ⟨Quiet.refl _,rfl,g c hc⟩
  · next h =>
    have hn : sp.ground = none := by
      cases e : sp.ground with
      | none => rfl
      | some c => exact absurd e (h c)
    refine Ends.bind (duplex_frame sp st) fun sp' b1 ⟨q1,gr,_⟩ => ?_
    refine Ends.bind (challenge_frame sp' (q1.state st)) fun x b2 ⟨q2,nw,z⟩ => ?_
    exact Ends.pure ⟨q1.trans q2,gr.trans hn,nw.mono (Nat.le_trans le q1.size),z⟩

/-- A sample of a transcript of held challenges new since `n` is new since `n` with offset zero. -/
theorem sample_held {n : Nat} (st : PinState s) (g : Held n tr) (le : n ≤ s.parent.size) :
    WEnds s tr Transcript.sample (fun x u t => Quiet s t ∧ NewVal n x ∧ x.offset = 0 ∧ u.sponge.ground = none) := by
  unfold Transcript.sample
  refine WEnds.bind WEnds.get fun x u t ⟨e1,e2,e3⟩ => ?_
  subst x u t
  refine WEnds.bind (WEnds.liftE (sponge_sample_held tr.sponge st le g)) fun ⟨x,sp⟩ u1 b1 ⟨_,q1,gn,h⟩ => ?_
  refine WEnds.bind (WEnds.set _) fun _ u2 b2 ⟨e1,e2⟩ => ?_
  subst e1 e2
  exact WEnds.pure ⟨q1,h.1,h.2,gn⟩

end

/-- The WHIR frame of a step from `s` and `tr` to `t` and `u`. Each word alone at `s₁` stays alone, the builder grows,
each held challenge is new since `s₁`, and no challenge is held where none was. -/
structure Frame (s₁ s : Builder) (tr : Transcript) (t : Builder) (u : Transcript) : Prop where
  reach : Reach [] s₁ t
  size : s.parent.size ≤ t.parent.size
  held : Held s₁.parent.size u
  calm : tr.sponge.ground = none → u.sponge.ground = none

section
variable {s₁ s t t' : Builder} {tr u u' : Transcript}

/-- The frame of a step that does nothing. -/
theorem Frame.refl (r : Reach [] s₁ s) (g : Held s₁.parent.size tr) : Frame s₁ s tr s tr :=
  ⟨r,Nat.le_refl _,g,id⟩

/-- Two frames in a row are a frame. -/
theorem Frame.trans (a : Frame s₁ s tr t u) (b : Frame s₁ t u t' u') : Frame s₁ s tr t' u' :=
  ⟨b.reach,Nat.le_trans a.size b.size,b.held,fun h => b.calm (a.calm h)⟩

/-- A quiet step after a frame keeps the frame. -/
theorem Frame.quiet (a : Frame s₁ s tr t u) (q : Quiet t t') : Frame s₁ s tr t' u :=
  ⟨reach_quiet a.reach q,Nat.le_trans a.size q.size,a.held,a.calm⟩

end

/-- The WHIR frame of `switched`. A switched step keeps the frame of its step, and its output has `R` where the
selection of the step's output and of `keep` keeps `R`. -/
theorem switched_held {α : Type} [Mux α] {s₁ s : Builder} {tr : Transcript} {sel : Val} {keep : α} {step : Walk α}
    {R : α → Builder → Prop} (Rq : ∀ {y t t'}, Quiet t t' → R y t → R y t') (r : Reach [] s₁ s)
    (g : Held s₁.parent.size tr) (hk : ∀ t, R keep t)
    (h : ∀ tr', tr'.sponge = tr.sponge → WEnds s tr' step fun y u t => Frame s₁ s tr' t u ∧ R y t)
    (qm : ∀ y, Quietly (Mux.mux y sel keep))
    (each : sel ≠ .constant 1 → sel ≠ .constant 0 → ∀ y t, Reach [] s₁ t → s.parent.size ≤ t.parent.size → R y t →
      Ends t (Mux.mux y sel keep) fun x t' => R x t') :
    WEnds s tr (Transcript.switched sel keep step) fun x u t => Frame s₁ s tr t u ∧ R x t := by
  refine ⟨fun {x u t} run => ?_⟩
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact (h tr rfl).run run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact ⟨.refl r g,hk _⟩
  obtain ⟨y,v,c,sp,d,hr,hs,ho,rfl⟩ := switched_run one zero run
  obtain ⟨tr',v',run',sponge,-,ev,-⟩ := readIf_step hr
  obtain ⟨fc,hy⟩ := (h tr' sponge).run run'
  have qd := Mux.sponge_quiet _ _ _ hs fc.reach.state.size
  have rd := reach_quiet fc.reach qd
  have qt := qm y ho rd.state.size
  exact ⟨⟨reach_quiet rd qt,Nat.le_trans fc.size (Nat.le_trans qd.size qt.size),
    Mux.sponge_held hs fc.reach.state fc.reach.size (fun c' e => fc.held c' (ev ▸ e)) g,
    (Mux.sponge_run hs).2.2⟩,(each one zero y d rd (Nat.le_trans fc.size qd.size) (Rq qd hy)).run ho⟩

/-- A switched sample keeps the frame and gives a new value of offset zero. -/
theorem switchedSample_held {s₁ s : Builder} {tr : Transcript} (sel : Val) (r : Reach [] s₁ s)
    (g : Held s₁.parent.size tr) :
    WEnds s tr (Transcript.switched sel (.constant 0) Transcript.sample) fun x u t =>
      Frame s₁ s tr t u ∧ NewVal s₁.parent.size x ∧ x.offset = 0 := by
  refine switched_held (R := fun x _ => NewVal s₁.parent.size x ∧ x.offset = 0) (fun _ h => h) r g
    (fun _ => ⟨newVal_zero,rfl⟩) (fun tr' e => ?_) (fun _ => Mux.val_quiet _ _ _)
    fun _ _ y t rt _ hy => ⟨fun h => mux_newVal h rt.state rt.size hy ⟨newVal_zero,rfl⟩⟩
  exact (sample_held r.state (fun c hc => g c (e ▸ hc)) r.size).imp fun x u t ⟨q,nw,z,gn⟩ =>
    ⟨⟨reach_quiet r q,q.size,held_none gn,fun _ => gn⟩,nw,z⟩

end VerifierCircuit.Proof.Pins
