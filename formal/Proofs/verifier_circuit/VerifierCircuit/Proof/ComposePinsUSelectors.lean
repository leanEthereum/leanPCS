module

public import VerifierCircuit.Proof.ComposePinsUForms
public import VerifierCircuit.Proof.StackUWeightReplay
import Mathlib.Order.Basic
import Std.Data.TreeMap.Lemmas
import Batteries.Control.Lemmas

/-! # Fenced selectors of the placements

The placements keep fenced kappa entries, masks, group highs, places and cached selector vectors
(`PlacementMarks`). The weight of a place and the bus selectors of a side are then fenced, and the placements stay
fenced after a cache update.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (Layout)

attribute [local instance] lexOrd
variable {old : List Word} {s₀ : Builder}

local notation "FV" => PV old s₀
local notation "FL" => PL old s₀

/-- A step over a state `σ` keeps the builder ready, the invariant `J` of the state and the bound `B` of its value. -/
def Sub {σ α : Type} (J : σ → Builder → Prop) (s : Builder) (x : σ) (f : StateT σ Build α)
    (B : α → Builder → Prop) : Prop :=
  SSteps old s₀ s x f fun t a y => J y t ∧ B a t

theorem Sub.pure {σ α : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ} {a : α}
    {B : α → Builder → Prop} (hx : J x s) (ha : B a s) : Sub (old := old) (s₀ := s₀) J s x (Pure.pure a) B :=
  SSteps.pure (p := x) (R := fun t a y => J y t ∧ B a t) (x := a) ⟨hx, ha⟩

theorem Sub.bind {σ α β : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ} {f : StateT σ Build α}
    {g : α → StateT σ Build β} {B : α → Builder → Prop} {C : β → Builder → Prop}
    (first : Sub (old := old) (s₀ := s₀) J s x f B)
    (next : ∀ a y t, s.parent.size ≤ t.parent.size → J y t → B a t → Sub (old := old) (s₀ := s₀) J t y (g a) C) :
    Sub (old := old) (s₀ := s₀) J s x (f >>= g) C := by
  exact SSteps.bind (f := f) (g := g) (p := x) (R := fun t a y => J y t ∧ B a t)
    (Q := fun t a y => J y t ∧ C a t) first fun t a y z h => next a y t z h.1 h.2

theorem Sub.lift {σ α : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ} {f : Build α}
    {B : α → Builder → Prop} (grow : ∀ {b c}, J x b → b.parent.size ≤ c.parent.size → J x c) (hx : J x s)
    (h : FB (old := old) (s₀ := s₀) s f B) : Sub (old := old) (s₀ := s₀) J s x (liftM f) B := by
  exact SSteps.lift (p := x) (f := f) (R := fun t a y => J y t ∧ B a t) (fun a t run r => by
    obtain ⟨r₁,le,h₁⟩ := h _ _ run r; exact ⟨r₁,le,grow hx le,h₁⟩)

theorem Sub.get {σ α : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ} {g : σ → StateT σ Build α}
    {B : α → Builder → Prop} (h : Sub (old := old) (s₀ := s₀) J s x (g x) B) :
    Sub (old := old) (s₀ := s₀) J s x (MonadState.get >>= g) B := h

theorem Sub.mapList {σ α β : Type} {J : σ → Builder → Prop} (xs : List α) {s : Builder} {x : σ}
    {f : α → StateT σ Build β} {B : β → Builder → Prop} (hx : J x s)
    (grow : ∀ {v b c}, B v b → b.parent.size ≤ c.parent.size → B v c)
    (each : ∀ a ∈ xs, ∀ y t, s.parent.size ≤ t.parent.size → J y t → Sub (old := old) (s₀ := s₀) J t y (f a) B) :
    Sub (old := old) (s₀ := s₀) J s x (xs.mapM f) (fun vs b => ∀ v ∈ vs, B v b) := by
  have list := SSteps.list (old := old) (s₀ := s₀) (f := f) (xs := xs) (fun b y => J y b)
    (Q := fun b v => B v b) (fun z h => grow h z) hx fun t a y m z hy =>
      BSteps.mono (each a m y t z hy) fun _ _ h => h.symm
  exact BSteps.mono list fun _ _ h => h.symm

theorem Sub.mapVector {σ α β : Type} {J : σ → Builder → Prop} {n : Nat} (xs : Vector α n) {s : Builder}
    {x : σ} {f : α → StateT σ Build β} {B : β → Builder → Prop} (hx : J x s)
    (grow : ∀ {v b c}, B v b → b.parent.size ≤ c.parent.size → B v c)
    (each : ∀ a ∈ xs.toList, ∀ y t, s.parent.size ≤ t.parent.size → J y t → Sub (old := old) (s₀ := s₀) J t y (f a) B) :
    Sub (old := old) (s₀ := s₀) J s x (xs.mapM f) (fun vs b => ∀ v ∈ vs.toList, B v b) := by
  intro r t run h
  have map : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  have list : ((xs.toList.mapM f).run x).run s = some ((r.1.toList, r.2), t) := by
    rw [← map]
    simp only [StateT.run_map]
    rw [run]
    rfl
  obtain ⟨a, b, c, d⟩ := (Sub.mapList (f := f) (B := B) xs.toList hx grow each) _ _ list h
  exact ⟨a, b, c, d⟩

theorem Sub.set {σ : Type} {J : σ → Builder → Prop} {s : Builder} {x y : σ} (h : J y s) :
    Sub (old := old) (s₀ := s₀) J s x (set y) (fun _ _ => True) :=
  fun _ _ run hs => by cases run; exact ⟨hs, le_rfl, h, trivial⟩


def PlaceMarks (p : Place) (b : Builder) : Prop :=
  match p with
  | .fixed bits _ => FL bits b
  | .grouped _ _ window carry => FL window b ∧ FV carry b
local notation "FPlace" => PlaceMarks (old := old) (s₀ := s₀)
structure PlacementMarks (P : Placements) (b : Builder) : Prop where
  kappas : ∀ (source : Source) (kappa : Kappa), P.kappas[source]? = some kappa → FL kappa.oneHot.entries b
  above : ∀ (source : Source) (above : List Val), P.aboveWindow[source]? = some above → FL above b
  groups : ∀ groups ∈ P.groups.toList, ∀ group ∈ groups, ∀ c : Fin 2, FL group.high[c] b
  sides : ∀ side ∈ P.sides.toList, ∀ places ∈ side.toList, ∀ place ∈ places, FPlace place b
  pushed : ∀ point selectors, P.pushed = some (point, selectors) → ∀ values ∈ selectors.toList, FL values b
local notation "FP" => PlacementMarks (old := old) (s₀ := s₀)

theorem PlaceMarks.grow {p : Place} {s t : Builder} (h : FPlace p s) (g : s.parent.size ≤ t.parent.size) :
    FPlace p t := by
  cases p with
  | fixed bits kappa => exact lg h g
  | grouped _ _ window carry => exact ⟨lg h.1 g, vg h.2 g⟩

theorem PlacementMarks.grow {P : Placements} {s t : Builder} (h : FP P s)
    (g : s.parent.size ≤ t.parent.size) : FP P t :=
  ⟨fun k x e => lg (h.kappas k x e) g, fun k x e => lg (h.above k x e) g,
    fun gs m group n c => lg (h.groups gs m group n c) g,
    fun v m ps n place o => (h.sides v m ps n place o).grow g,
    fun pt sels e l m => lg (h.pushed pt sels e l m) g⟩

theorem pg {P : Placements} {b c : Builder} (h : FP P b)
    (z : b.parent.size ≤ c.parent.size) : FP P c := h.grow z

def SharedMarks (shared : At) (b : Builder) : Prop :=
  FL shared.point b ∧ (∀ h ∈ shared.highs, ∀ v ∈ h.toList, FV v b) ∧
    ∀ (source : Source) ws, shared.windows[source]? = some ws → FL ws b

local notation "FAt" => SharedMarks (old := old) (s₀ := s₀)

theorem SharedMarks.grow {shared : At} {b c : Builder} (h : FAt shared b) (z : b.parent.size ≤ c.parent.size) :
    FAt shared c :=
  ⟨lg h.1 z, fun hs m v n => vg (h.2.1 hs m v n) z,
    fun source ws e => lg (h.2.2 source ws e) z⟩

/-- The masked coordinates of a bounded point are bounded. -/
theorem masked_fenced {above point : List Val} {s : Builder} (ha : FL above s) (hp : FL point s) :
    FB (old := old) (s₀ := s₀) s (Universal.masked above point) FL :=
  FB.mapList _ (P := FV) (fun h z => vg h z) fun _ m _ z =>
    fmul _ _ (vg (ha _ (List.of_mem_zip m).1) z) (vg (hp _ (List.of_mem_zip m).2) z)

/-- The stacked weight of bounded bits and points is bounded. -/
theorem stackedWeight_fenced {bits point x : List Val} {s : Builder} (hb : FL bits s)
    (hp : FL point s) (hx : FL x s) : FB (old := old) (s₀ := s₀) s (stackedWeight bits point x) FV := by
  unfold stackedWeight
  apply (fguard _ s).bind; intro _ _ z₀ _
  apply FB.foldList _ _ _ FV (cn _ _)
  rintro ⟨⟨bit, p⟩, y⟩ m acc _ z hacc
  have ⟨mbp, my⟩ := List.of_mem_zip m
  have ⟨mb, mp⟩ := List.of_mem_zip mbp
  apply (fadd _ _ (cn _ _) (vg (hp p mp) (z₀.trans z))).bind; intro a _ z₁ h₁
  apply (fadd _ _ h₁ (vg (hb bit mb) (by omega))).bind; intro a' _ z₂ h₂
  apply (fadd _ _ h₂ (vg (hx y my) (by omega))).bind; intro a'' _ z₃ h₃
  exact fmul _ _ (vg hacc (by omega)) h₃

private theorem fmapTrue {α β : Type} (f : α → β) (o : Option α) (s : Builder) :
    FB (old := old) (s₀ := s₀) s (f <$> (liftM o : Build α)) (fun _ _ => True) := by
  rw [map_eq_pure_bind]
  exact (fopt (P := fun _ _ => True) o s fun _ _ => trivial).bind fun _ _ _ _ => .pure trivial

private theorem vecGet {n : Nat} {xs : Vector Val n} {b : Builder} (h : ∀ v ∈ xs.toList, FV v b) (i : Nat)
    (hi : i < n) : FV xs[i] b :=
  h _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem hi))

/-- What the places of a cube of bounded placements share at a bounded point is bounded. -/
theorem Placements.atCube_fenced {P : Placements} {s : Builder} (hP : FP P s) (cube : Nat)
    {point : List Val} (hp : FL point s) : FB (old := old) (s₀ := s₀) s (P.atCube cube point) FAt := by
  unfold Placements.atCube
  dsimp only
  apply (fopt (P := fun g _ => P.groups[cube]? = some g) _ s fun _ e => e).bind; intro groups b z₁ hg
  apply (FB.mapList _ (P := fun (h : Vector Val 2) b => ∀ v ∈ h.toList, FV v b)
    (fun h z v m => vg (h v m) z) ?_).bind
  rotate_left
  · intro group mg c z
    have hgroup := hP.groups groups (Vector.mem_toList_iff.mpr (Vector.mem_of_getElem? hg)) group mg
    apply (fopt (P := fun a _ => P.aboveWindow[group.kappa]? = some a) _ _ fun _ e => e).bind
    intro above d w₀ ha
    have habove : FL above d := lg (hP.above _ _ ha) (by omega)
    apply (FB.mapList _ (P := FV) (fun h z => vg h z) fun k _ e w₁ => ?_).bind
    rotate_left
    · split
      · exact .pure (cn _ _)
      · exact (fget (lg habove w₁) _).bind fun a _ w₂ h₁ =>
          (fget (lg hp (by omega)) _).bind fun q _ w₃ h₂ => fmul _ _ (vg h₁ w₃) h₂
    intro masked e z₃ hm
    apply FB.mapVector _ (P := FV) (fun h z => vg h z)
    intro bits mb f z₄
    obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp mb)
    split
    · exact .pure (cn _ _)
    · exact stackedWeight_fenced (fun v m => vg (hgroup ⟨i, hi⟩ v (List.mem_of_mem_take m)) (by omega))
        (zs _ _) (lg hm z₄)
  intro highs c z₂ hhighs
  split
  all_goals
    first
    | apply (FB.pure (old := old) (s₀ := s₀) (P := fun (_ : List Place) _ => True) trivial).bind
    | apply (fmapTrue _ _ _).bind
    intro places d z₃ _
    apply (FB.mapList _ (P := fun (p : Source × List Val) b => FL p.2 b)
      (fun h z => lg h z) ?_).bind
    rotate_left
    · rintro ⟨source, width⟩ _ e z
      apply (fopt (P := fun k _ => P.kappas[source]? = some k) _ e fun _ e => e).bind
      intro kappa f w₀ hk
      have hkappa := lg (hP.kappas _ _ hk) (show s.parent.size ≤ f.parent.size by omega)
      apply (FB.mapList _ (P := FV) (fun h z => vg h z) fun m _ g w₁ =>
        (FB.mapList _ (P := FV) (fun h z => vg h z) fun k _ h w₂ =>
          fget (lg hp (by omega)) _).bind fun xs _ w₃ hxs =>
            fsel (lg hkappa (by omega)) hxs).bind
      intro shifted _ _ hshift
      exact .pure hshift
    intro windows _ z₄ hw
    exact .pure ⟨lg hp (by omega), fun h m v n => vg (hhighs h m v n) (by omega),
      fun _ _ e => ofList_value (P := fun ws => FL ws _) (ys := windows) hw e⟩

/-- The weight of a bounded place at a bounded shared point is bounded. -/
theorem Placements.weight_fenced {P : Placements} {s : Builder} (hP : FP P s) {place : Place}
    (hplace : FPlace place s) {shared : At} (hs : FAt shared s) :
    FB (old := old) (s₀ := s₀) s (P.weight place shared) FV := by
  unfold Placements.weight
  cases place with
  | fixed bits kappa =>
    dsimp only
    apply (fopt (P := fun a _ => P.aboveWindow[kappa]? = some a) _ s fun _ e => e).bind
    intro above b z ha
    apply (masked_fenced (lg (hP.above _ _ ha) z) (lg hs.1 z)).bind; intro m c w₀ hm
    exact stackedWeight_fenced (lg hplace (by omega)) (zs _ _) hm
  | grouped group kappa window carry =>
    dsimp only
    apply (fopt (P := fun h _ => shared.highs[group]? = some h) _ s fun _ e => e).bind
    intro highs b z hh
    have hhighs := hs.2.1 highs (List.mem_of_getElem? hh)
    apply (fopt (P := fun w _ => shared.windows[kappa]? = some w) _ b fun _ e => e).bind
    intro ws c w₀ hw
    have hws := hs.2.2 kappa ws hw
    apply (FB.foldList _ _ _ FV (cn _ _) ?_).bind
    · intro within d w₁ hwithin
      apply (fmux _ _ _ (vg hplace.2 (by omega)) (vg (vecGet hhighs 1 (by omega))
        (by omega)) (vg (vecGet hhighs 0 (by omega)) (by omega))).bind
      intro mx _ w hmx
      exact fmul _ _ hmx (vg hwithin w)
    · rintro ⟨bit, x⟩ m within d w₁ hwithin
      have ⟨mb, mx⟩ := List.of_mem_zip m
      apply (fadd _ _ (cn _ _) (vg (hplace.1 bit mb) (by omega))).bind
      intro a _ w₂ h₁
      apply (fadd _ _ h₁ (vg (hws x mx) (by omega))).bind; intro a' _ w₃ h₂
      exact fmul _ _ (vg hwithin (by omega)) h₂

private theorem selectors_fenced (side : Nat) {point : List Val} {s : Builder} {P : Placements}
    (hP : FP P s) (hp : FL point s) (c : Prop) [Decidable c] :
    Sub (old := old) (s₀ := s₀) FP s P (do
      let cube ← liftM [1, 1, 2][side]?
      let shared ← liftM (P.atCube cube point)
      let sides ← liftM P.sides[side]?
      let selectors ← Vector.mapM (fun x => List.mapM (fun x => liftM (P.weight x shared)) x) sides
      if c then do
        set { P with pushed := some (point, selectors) }
        pure selectors
      else pure selectors : StateT Placements Build (Vector (List Val) 2))
      (fun v b => ∀ l ∈ v.toList, FL l b) := by
  apply (Sub.lift pg hP (fopt (P := fun _ _ => True) _ s fun _ _ => trivial)).bind
  intro cube y t z hy _
  apply (Sub.lift pg hy (Placements.atCube_fenced (hP.grow z) cube (lg hp z))).bind
  intro shared y₁ t₁ z₁ hy₁ hs
  apply (Sub.lift pg hy₁ (fopt (P := fun v _ => P.sides[side]? = some v) _ _
    fun _ e => e)).bind
  intro sides y₂ t₂ z₂ hy₂ hsides
  apply (Sub.mapVector _ hy₂ (B := FL) (fun h z => lg h z) fun places mp y₃ t₃ z₃ hy₃ =>
    Sub.mapList _ hy₃ (B := FV) (fun h z => vg h z) fun place m y₄ t₄ z₄ hy₄ =>
      Sub.lift pg hy₄ (Placements.weight_fenced (hP.grow (by omega))
        ((hP.sides sides (Vector.mem_toList_iff.mpr (Vector.mem_of_getElem? hsides)) places mp place m).grow (by omega))
        (hs.grow (by omega)))).bind
  intro selectors y₃ t₃ z₃ hy₃ hsel
  have pushed : FP { P with pushed := some (point, selectors) } t₃ :=
    let h := hP.grow (show s.parent.size ≤ t₃.parent.size by omega)
    ⟨h.kappas, h.above, h.groups, h.sides, fun pt sels e => by
      cases e; exact hsel⟩
  split
  · apply (Sub.set (x := y₃) pushed).bind
    intro _ y₄ t₄ z₄ hy₄ _
    exact .pure hy₄ fun l m => lg (hsel l m) z₄
  · exact .pure hy₃ hsel

/-- The bus selectors of a side at a bounded point are bounded, and so are the placements after them. -/
theorem Placements.busSelectors_fenced (side : Nat) {point : List Val} {s : Builder} {P : Placements}
    (hP : FP P s) (hp : FL point s) :
    Sub (old := old) (s₀ := s₀) FP s P (Placements.busSelectors side point)
      (fun v b => ∀ l ∈ v.toList, FL l b) := by
  unfold Placements.busSelectors
  apply Sub.get
  dsimp only
  split
  · rename_i pushedAt selectors e
    split
    · rename_i same
      exact .pure hP fun l m => (hP.pushed _ _ e) l m
    · exact selectors_fenced side hP hp _
  · exact selectors_fenced side hP hp _




end VerifierCircuit.Proof.Pins.Front
