module

public import VerifierCircuit.Proof.ComposePinsUCore
public import VerifierCircuit.Proof.ComposePinsUSizesState
import Std.Data.TreeMap.Lemmas
import Batteries.Control.Lemmas

/-! # Marks of forms and grids

A form is marked when each coefficient is marked, and a grid when each form is. The bus balance gives a marked point,
marked forms and marked totals (`BusMarks`). The fenced steps of this module evaluate and update forms and grids.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (Layout)

section
variable {s : Builder}

/-- The masked point has marked cells where the point and the mask have. -/
theorem Bus.masked_marked {ok : Builder → Prop} {G : Builder → Ext → Prop} (M : Mark ok G) {point mask : List Val}
    (hp : Marks G s point) (hm : Marks G s mask) :
    Ends ok s (Bus.masked point mask) fun t vs => Marks G t vs := by
  unfold Bus.masked
  exact Ends.list M (fun q h => h.quiet M q) (fun _ => Val.mul_quiet _ _) fun u ⟨p,m⟩ mem q =>
    Ends.mul M ((hp p (List.of_mem_zip mem).1).quiet M q) ((hm m (List.of_mem_zip mem).2).quiet M q)

end

attribute [local instance] lexOrd
variable {old : List Word} {s₀ : Builder}
def FB {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) :=
  BSteps old s₀ s f (fun t x => P x t)

theorem FB.pure {α : Type} {s : Builder} {x : α} {P : α → Builder → Prop} (h : P x s) :
    FB (old := old) (s₀ := s₀) s (pure x) P := BSteps.pure h

theorem FB.bind {α β : Type} {s : Builder} {f : Build α} {g : α → Build β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (first : FB (old := old) (s₀ := s₀) s f P)
    (next : ∀ x t, s.parent.size ≤ t.parent.size → P x t → FB (old := old) (s₀ := s₀) t (g x) Q) :
    FB (old := old) (s₀ := s₀) s (f >>= g) Q :=
  BSteps.bind first fun t x z h => next x t z h

theorem FB.mapList {α β : Type} (xs : List α) {s : Builder} {f : α → Build β}
    {P : β → Builder → Prop}
    (grow : ∀ {b c : Builder} {v}, P v b → b.parent.size ≤ c.parent.size → P v c)
    (each : ∀ a ∈ xs, ∀ t : Builder, s.parent.size ≤ t.parent.size → FB (old := old) (s₀ := s₀) t (f a) P) :
    FB (old := old) (s₀ := s₀) s (xs.mapM f) (fun vs b => ∀ v ∈ vs, P v b) := by
  exact BSteps.list (R := fun t y => P y t) (fun z h => grow h z) fun t a m z => each a m t z

theorem FB.mapVector {α β : Type} {n : Nat} (xs : Vector α n) {s : Builder}
    {f : α → Build β} {P : β → Builder → Prop}
    (grow : ∀ {b c : Builder} {v}, P v b → b.parent.size ≤ c.parent.size → P v c)
    (each : ∀ a ∈ xs.toList, ∀ t : Builder, s.parent.size ≤ t.parent.size → FB (old := old) (s₀ := s₀) t (f a) P) :
    FB (old := old) (s₀ := s₀) s (xs.mapM f) (fun vs b => ∀ v ∈ vs.toList, P v b) := by
  intro ys b run hs
  have map : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  refine FB.mapList xs.toList (P := P) (f := f) grow each ys.toList b ?_ hs
  rw [← map]; simp only [StateT.run_map,run]; rfl

theorem FB.foldList {α β : Type} {s : Builder} (items : List α) (init : β)
    (f : β → α → Build β) (P : β → Builder → Prop) (start : P init s)
    (next : ∀ x ∈ items, ∀ a b, s.parent.size ≤ b.parent.size → P a b → FB (old := old) (s₀ := s₀) b (f a x) P) :
    FB (old := old) (s₀ := s₀) s (items.foldlM f init) P := by
  induction items generalizing s init with
  | nil => exact .pure start
  | cons x xs ih =>
    apply (next x (by simp) init s (Nat.le_refl _) start).bind
    intro y t sz hy; exact ih y hy (fun v hv a b tb => next v (.tail _ hv) a b (Nat.le_trans sz tb))

theorem FB.forList {α β : Type} (items : List α) (v : β) {s : Builder}
    (f : α → β → Build (ForInStep β)) (P : β → Builder → Prop) (start : P v s)
    (body : ∀ x ∈ items, ∀ a b, s.parent.size ≤ b.parent.size → P a b →
      FB (old := old) (s₀ := s₀) b (f x a) (fun next q => P next.value q)) :
    FB (old := old) (s₀ := s₀) s (forIn items v f) P := by
  exact BSteps.loop (R := fun t y => P y t) start fun u x a m z h => body x m a u z h

abbrev PV (old : List Word) (s₀ : Builder) (v : Val) (b : Builder) := Marked (Fenced old s₀.parent.size) b v
abbrev PL (old : List Word) (s₀ : Builder) (xs : List Val) (b : Builder) := Marks (Fenced old s₀.parent.size) b xs

local notation "FV" => PV old s₀
local notation "FL" => PL old s₀

theorem vg {v : Val} {b c : Builder} (h : FV v b) (le : b.parent.size ≤ c.parent.size) : FV v c :=
  h.fenced_grow le
theorem lg {v : List Val} {b c : Builder} (h : FL v b) (le : b.parent.size ≤ c.parent.size) : FL v c :=
  h.fenced_grow le
theorem cn (k : E) (b : Builder) : FV (.constant k) b := Marked.constant _
theorem zs (n : Nat) (b : Builder) : FL (List.replicate n (.constant 0)) b := Marks.constants _ _
theorem fstep {α : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop}
    (q : Quietly f) (h : Ends (FencedOk old s₀.parent.size) s f (fun b v => B v b)) :
    FB (old := old) (s₀ := s₀) s f B := BSteps.fence q h
theorem fadd {s : Builder} (a b : Val) (ha : FV a s) (hb : FV b s) : FB (old := old) (s₀ := s₀) s (a.add b) FV :=
  fstep (Val.add_quiet _ _) (Ends.add (fenced_mark _ _) ha hb)
theorem fmul {s : Builder} (a b : Val) (ha : FV a s) (hb : FV b s) : FB (old := old) (s₀ := s₀) s (a.mul b) FV :=
  fstep (Val.mul_quiet _ _) (Ends.mul (fenced_mark _ _) ha hb)
theorem fmux {s : Builder} (a b c : Val) (ha : FV a s) (hb : FV b s) (hc : FV c s) :
    FB (old := old) (s₀ := s₀) s (mux a b c) FV := fstep (mux_quiet _ _ _) (mux_marked (fenced_mark _ _) ha hb hc)
theorem fsel {s : Builder} {o : OneHot} {xs : List Val} (h : FL o.entries s) (hx : FL xs s) :
    FB (old := old) (s₀ := s₀) s (o.select xs) FV :=
  fstep (OneHot.select_quiet _ _) (OneHot.select_marked (fenced_mark _ _) h hx)
theorem fguard (p : Prop) [Decidable p] (s : Builder) : FB (old := old) (s₀ := s₀) s (guard p) (fun _ _ => True) :=
  fstep (Quietly.guard _) Ends.any

theorem fopt {α : Type} {P : α → Builder → Prop} (o : Option α) (s : Builder) (h : ∀ x, o = some x → P x s) :
    FB (old := old) (s₀ := s₀) s (liftM o) P := by
  intro x t run hs
  cases o with
  | none => cases run
  | some y => cases run; exact ⟨hs, (Nat.le_refl _), h _ rfl⟩

/-- An element of a bounded list, looked up by its index, is bounded. -/
theorem fget {xs : List Val} {s : Builder} (hx : FL xs s) (k : Nat) : FB (old := old) (s₀ := s₀) s (liftM xs[k]?) FV :=
  fopt _ s fun _ e => hx _ (List.mem_of_getElem? e)

section
variable {s t : Builder} {ok : Builder → Prop} {G : Builder → Ext → Prop}

def FormMarked (G : Builder → Ext → Prop) (s : Builder) (f : SymForm) : Prop :=
  ∀ p ∈ f.toList, Marked G s p.2

def GridMarked (G : Builder → Ext → Prop) (s : Builder) (fs : Array (Array SymForm)) : Prop :=
  ∀ row ∈ fs.toList, ∀ f ∈ row.toList, FormMarked G s f

theorem GridMarked.row {fs : Array (Array SymForm)} (h : GridMarked G s fs) (i : Nat) :
    ∀ f ∈ fs[i]!.toList, FormMarked G s f := by
  by_cases hi : i < fs.size
  · rw [getElem!_pos fs i hi]; exact h _ (Array.getElem_mem_toList hi)
  · rw [getElem!_neg fs i hi]; intro _ m; cases m

theorem FormMarked.quiet (M : Mark ok G) {f : SymForm} (h : FormMarked G s f) (q : Quiet s t) :
    FormMarked G t f := fun p m => (h p m).quiet M q

theorem GridMarked.quiet (M : Mark ok G) {fs : Array (Array SymForm)} (h : GridMarked G s fs) (q : Quiet s t) :
    GridMarked G t fs := fun r m f mf => (h r m f mf).quiet M q

theorem SymForm.evaluate_marked (M : Mark ok G) {f : SymForm} {xs : List Val}
    (hf : FormMarked G s f) (hx : Marks G s xs) :
    Ends ok s (f.evaluate xs) fun t v => Marked G t v := by
  unfold SymForm.evaluate
  refine Ends.fold M (fun _ _ => by repeat quiet_step) (Marked.constant 0) fun u acc ⟨mon,c⟩ m q ha => ?_
  refine Ends.bind M (by repeat quiet_step)
    (Ends.fold M (fun _ _ => Val.mul_quiet _ _) ((hf _ m).quiet M q)
      fun u' b j _ q' hb => Ends.mul M hb ((hx.get j).quiet M (q.trans q')))
    fun v x q' h => Ends.add M (ha.quiet M q') h

end

def BusMarks (old : List Word) (n : Nat) (t : Builder) (bus : BusResult) : Prop :=
  Marks (Fenced old n) t bus.point ∧ GridMarked (Fenced old n) t bus.forms ∧ Marks (Fenced old n) t bus.totals

local notation "FF" => (fun f s => FormMarked (Fenced old s₀.parent.size) s f)
local notation "FG" => (fun fs s => GridMarked (Fenced old s₀.parent.size) s fs)

theorem FormMarked.grow {s t : Builder} {f : SymForm} (h : FF f s) (g : s.parent.size ≤ t.parent.size) :
    FF f t := fun p m => vg (h p m) g

theorem GridMarked.grow {s t : Builder} {fs : Array (Array SymForm)} (h : FG fs s) (g : s.parent.size ≤ t.parent.size) :
    FG fs t := fun r m f n => (h r m f n).grow g

theorem fInsert {s : Builder} {f : SymForm} (hf : FF f s) (m : List Nat) (v : Val)
    (hv : FV v s) : FF (f.insert m v) s := by
  intro p hp
  have perm := Std.TreeMap.toList_insert_perm (t := f) (k := m) (v := v)
  have hm := perm.mem_iff.mp hp
  rcases List.mem_cons.mp hm with rfl | rest
  · exact hv
  · exact hf _ (List.mem_filter.mp rest |>.1)

private theorem fCoeff {s : Builder} {f : SymForm} (hf : FF f s) (m : List Nat) :
    FV (f.getD m (.constant 0)) s := by
  rw [Std.TreeMap.getD_eq_getD_getElem?]
  cases eq : f[m]? with
  | none => intro _ e; cases e
  | some v => exact hf (m,v) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr eq)

theorem gridUpdate {s : Builder} {fs : (Array (Array SymForm))} (hf : FG fs s) (i j : Nat)
    (f : SymForm) (val : FF f s) : FG (fs.modify i (·.set! j f)) s := by
  intro row hm
  simp only [Array.toList_modify,List.modify_eq_set] at hm
  rcases List.mem_or_eq_of_mem_set hm with old | rfl
  · exact hf row old
  · intro g h
    rw [Array.toList_set!] at h
    rcases List.mem_or_eq_of_mem_set h with hg | rfl
    · cases he : fs.toList[i]? with
      | none =>
        rw [he] at hg
        change g ∈ ([] : List SymForm) at hg
        cases hg
      | some r => exact hf r (List.mem_of_getElem? he) g (by simpa only [he,Option.getD_some] using hg)
    · exact val

/-- A row of bounded forms also bounds its entries read with the default. -/
theorem defaultFF {s : Builder} {row : Array SymForm} (hf : ∀ f ∈ row.toList, FF f s) (i : Nat) :
    FF row[i]! s := by
  by_cases hi : i < row.size
  · rw [getElem!_pos row i hi]; exact hf _ (by simp)
  · rw [getElem!_neg row i hi]; intro p hp; contradiction

theorem SymForm.addTerms_fenced {s : Builder} {f : SymForm} (hf : FF f s) {terms : List (List Nat × Val)}
    (ht : ∀ p ∈ terms, FV p.2 s) {k : Val} (hk : FV k s) : FB (old := old) (s₀ := s₀) s (f.addTerms terms k) FF := by
  unfold SymForm.addTerms
  apply FB.foldList _ _ _ FF hf
  rintro ⟨m,c⟩ hm g b z hg
  apply (fmul _ _ (vg hk z) (vg (ht _ hm) z)).bind
  intro d u bu hd
  apply (fadd _ _ (vg (fCoeff hg m) bu) hd).bind
  intro v q uq hv
  exact .pure (fInsert (hg.grow (Nat.le_trans bu uq)) m v hv)

theorem SymForm.evaluate_fenced {s : Builder} {f : SymForm} (hf : FF f s) {xs : List Val}
    (hx : FL xs s) : FB (old := old) (s₀ := s₀) s (f.evaluate xs) FV :=
  fstep (SymForm.evaluate_quiet _ _) (SymForm.evaluate_marked (fenced_mark _ _) hf hx)

theorem OneHot.mask_fenced {s : Builder} {o : OneHot} (h : FL o.entries s) : FB (old := old) (s₀ := s₀) s o.mask FL :=
  fstep (OneHot.mask_quiet _) (OneHot.mask_marked (fenced_mark _ _) h)

theorem Bus.masked_fenced {s : Builder} {p m : List Val} (hp : FL p s) (hm : FL m s) :
    FB (old := old) (s₀ := s₀) s (Bus.masked p m) FL :=
  fstep (Bus.masked_quiet _ _) (Bus.masked_marked (fenced_mark _ _) hp hm)

theorem dot_fenced {s : Builder} {xs ys : List Val} (hx : FL xs s) (hy : FL ys s) :
    FB (old := old) (s₀ := s₀) s (dot xs ys) FV :=
  fstep (dot_quiet _ _) (dot_marked (fenced_mark _ _) hx hy)

theorem sum_fenced {s : Builder} (xs : List Val) (hx : FL xs s) : FB (old := old) (s₀ := s₀) s (sum xs) FV :=
  fstep (sum_quiet _) (sum_marked (fenced_mark _ _) hx)

theorem paddingWeight_fenced {s : Builder} {point bs : List Val} (hp : FL point s) (hb : FL bs s) :
    FB (old := old) (s₀ := s₀) s (paddingWeight point bs) FV := by
  unfold paddingWeight
  apply (fguard _ s).bind; intro _ _ z₀ _
  apply (FB.forList _ _ _ FV (cn _ _) ?_).bind
  · intro pad b z hpad
    apply (fadd _ _ (cn _ _) (vg (List.getLast!_eq_getElem! (l := bs) ▸ Marks.get hb _)
      (Nat.le_trans z₀ z))).bind
    intro c _ z' hc
    exact fmul _ _ hc (vg hpad z')
  rintro ⟨r, x⟩ m pad b z hpad
  have ⟨mr, mx⟩ := List.of_mem_zip m
  apply (fadd _ _ (cn _ _) (vg (hb x mx) (by omega))).bind; intro y _ z₁ hy
  apply (fmul _ _ hy (vg (hp r mr) (by omega))).bind; intro u _ z₂ hu
  apply (fadd _ _ (vg hy z₂) (vg (hp r mr) (by omega))).bind; intro v _ z₃ hv
  apply (fmul _ _ hv (vg hpad (by omega))).bind; intro w _ z₄ hw
  apply (fadd _ _ (vg hu (by omega)) hw).bind; intro p _ _ hp
  exact .pure hp

theorem indexMle_fenced {s : Builder} {pt : List Val} (hp : FL pt s) :
    FB (old := old) (s₀ := s₀) s (indexMle pt) FV := by
  unfold indexMle
  apply (FB.forList _ _ _ (fun (v : Val × E) b => FV v.1 b) (cn _ _) ?_).bind
  · intro p _ _ h; exact .pure h
  rintro r hr ⟨acc,g⟩ b sz h
  apply (fmul _ _ (vg (hp _ hr) sz) (cn _ _)).bind; intro v _ z₁ hv
  apply (fadd _ _ (cn _ _) hv).bind; intro y _ z₂ hy
  apply (fmul _ _ (vg h (Nat.le_trans z₁ z₂)) hy).bind; intro result _ _ ok
  exact .pure ok

section
variable {s : Builder} {tr : Transcript} {α β : Type}

def FW {α : Type} (s : Builder) (tr : Transcript) (f : Walk α) (P : α → Builder → Prop) :=
  Steps old s₀ s tr f (fun t x => P x t)

theorem FW.bind {f : Walk α} {g : α → Walk β} {P : α → Builder → Prop} {Q : β → Builder → Prop}
    (h : FW (old := old) (s₀ := s₀) s tr f P)
    (k : ∀ x tr' t, s.parent.size ≤ t.parent.size → P x t → FW (old := old) (s₀ := s₀) t tr' (g x) Q) :
    FW (old := old) (s₀ := s₀) s tr (f >>= g) Q :=
  Steps.bind h fun u tr' x le hx => k x tr' u le hx

theorem FW.liftBuild {f : Build α} {P : α → Builder → Prop} (h : FB (old := old) (s₀ := s₀) s f P) :
    FW (old := old) (s₀ := s₀) s tr (liftM f) P :=
  Steps.lift h

theorem FW.pure {x : α} {P : α → Builder → Prop} (h : P x s) :
    FW (old := old) (s₀ := s₀) s tr (Pure.pure x) P := Steps.pure h

theorem FW.forList (items : List α) (v : β) (f : α → β → Walk (ForInStep β))
    (P : β → Builder → Prop) (start : P v s)
    (body : ∀ x ∈ items, ∀ a b t, s.parent.size ≤ b.parent.size → P a b →
      FW (old := old) (s₀ := s₀) b t (f x a) (fun next q => P next.value q)) :
    FW (old := old) (s₀ := s₀) s tr (forIn items v f) P :=
  Steps.loop (R := fun t x => P x t) start fun u tr' x b m le hx => body x m b u tr' le hx

end

end VerifierCircuit.Proof.Pins.Front
