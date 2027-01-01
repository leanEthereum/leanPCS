module

public import VerifierCircuit.Proof.FinishUReadyPlace
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.StackUWeightReplay

/-! # Readiness of the weights of the placements

The masked point, the stacked weight, what the places of a cube share at a point, the weight of a place, the weights of
the claims on the stack and the bus selectors keep the builder ready for the finisher and are bounded, for bounded
placements and points.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (Source Place Placements At stackedWeight)

attribute [local instance] lexOrd

/-- The point, the eq weights of the group bits and the shifted windows of what the places of a cube share are
bounded. -/
def AtBound (shared : At) (b : Builder) : Prop :=
  ListBound shared.point b ∧ (∀ h ∈ shared.highs, ∀ v ∈ h.toList, ValBound v b) ∧
    ∀ (source : Source) ws, shared.windows[source]? = some ws → ListBound ws b

theorem AtBound.grow {shared : At} {b c : Builder} (h : AtBound shared b) (z : b.values.size ≤ c.values.size) :
    AtBound shared c :=
  ⟨listBound_grow h.1 z, fun hs m v n => valBound_grow (h.2.1 hs m v n) z,
    fun source ws e => listBound_grow (h.2.2 source ws e) z⟩

/-- The masked coordinates of a bounded point are bounded. -/
theorem masked_ready {above point : List Val} {s : Builder} (ha : ListBound above s) (hp : ListBound point s) :
    ReadyStep s (Universal.masked above point) ListBound :=
  StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun _ m _ z =>
    readyMul _ _ (valBound_grow (ha _ (List.of_mem_zip m).1) z) (valBound_grow (hp _ (List.of_mem_zip m).2) z)

/-- The stacked weight of bounded bits and points is bounded. -/
theorem stackedWeight_ready {bits point x : List Val} {s : Builder} (hb : ListBound bits s)
    (hp : ListBound point s) (hx : ListBound x s) : ReadyStep s (stackedWeight bits point x) ValBound := by
  unfold stackedWeight
  apply (guard_ready _ s).bind; intro _ _ _ z₀ _
  apply StateStep.foldList _ _ _ ValBound (constant_bound _ _)
  rintro ⟨⟨bit, p⟩, y⟩ m acc _ z hacc
  have ⟨mbp, my⟩ := List.of_mem_zip m
  have ⟨mb, mp⟩ := List.of_mem_zip mbp
  apply (readyAdd _ _ (constant_bound _ _) (valBound_grow (hp p mp) (z₀.trans z))).bind; intro a _ _ z₁ h₁
  apply (readyAdd _ _ h₁ (valBound_grow (hb bit mb) (by omega))).bind; intro a' _ _ z₂ h₂
  apply (readyAdd _ _ h₂ (valBound_grow (hx y my) (by omega))).bind; intro a'' _ _ z₃ h₃
  exact readyMul _ _ (valBound_grow hacc (by omega)) h₃

private theorem readyMapTrue {α β : Type} (f : α → β) (o : Option α) (s : Builder) :
    ReadyStep s (f <$> (liftM o : Build α)) (fun _ _ => True) := by
  rw [map_eq_pure_bind]
  exact (readyOption (P := fun _ _ => True) o s fun _ _ => trivial).bind fun _ _ _ _ _ => .pure trivial

private theorem vector_get {n : Nat} {xs : Vector Val n} {b : Builder} (h : ∀ v ∈ xs.toList, ValBound v b) (i : Nat)
    (hi : i < n) : ValBound xs[i] b :=
  h _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem hi))

/-- What the places of a cube of bounded placements share at a bounded point is bounded. -/
theorem Placements.atCube_ready {P : Placements} {s : Builder} (hP : PlacementsBound P s) (cube : Nat)
    {point : List Val} (hp : ListBound point s) : ReadyStep s (P.atCube cube point) AtBound := by
  unfold Placements.atCube
  dsimp only
  apply (readyOption (P := fun g _ => P.groups[cube]? = some g) _ s fun _ e => e).bind; intro groups b _ z₁ hg
  apply (StateStep.mapList _ (P := fun (h : Vector Val 2) b => ∀ v ∈ h.toList, ValBound v b)
    (fun h z v m => valBound_grow (h v m) z) ?_).bind
  rotate_left
  · intro group mg c z
    have hgroup := hP.groups groups (Vector.mem_toList_iff.mpr (Vector.mem_of_getElem? hg)) group mg
    apply (readyOption (P := fun a _ => P.aboveWindow[group.kappa]? = some a) _ _ fun _ e => e).bind
    intro above d _ w₀ ha
    have habove : ListBound above d := listBound_grow (hP.above _ _ ha) (by omega)
    apply (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun k _ e w₁ => ?_).bind
    rotate_left
    · split
      · exact .pure (constant_bound _ _)
      · exact (readyGet (listBound_grow habove w₁) _).bind fun a _ _ w₂ h₁ =>
          (readyGet (listBound_grow hp (by omega)) _).bind fun q _ _ w₃ h₂ => readyMul _ _ (valBound_grow h₁ w₃) h₂
    intro masked e _ z₃ hm
    apply StateStep.mapVector _ (P := ValBound) (fun h z => valBound_grow h z)
    intro bits mb f z₄
    obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp mb)
    split
    · exact .pure (constant_bound _ _)
    · exact stackedWeight_ready (fun v m => valBound_grow (hgroup ⟨i, hi⟩ v (List.mem_of_mem_take m)) (by omega))
        (zeros_bound _ _) (listBound_grow hm z₄)
  intro highs c _ z₂ hhighs
  split
  all_goals
    first
    | apply (StateStep.pure (I := FinishReady) (P := fun (_ : List Place) _ => True) trivial).bind
    | apply (readyMapTrue _ _ _).bind
    intro places d _ z₃ _
    apply (StateStep.mapList _ (P := fun (p : Source × List Val) b => ListBound p.2 b)
      (fun h z => listBound_grow h z) ?_).bind
    rotate_left
    · rintro ⟨source, width⟩ _ e z
      apply (readyOption (P := fun k _ => P.kappas[source]? = some k) _ e fun _ e => e).bind
      intro kappa f _ w₀ hk
      have hkappa := (hP.kappas _ _ hk).1.grow (show s.values.size ≤ f.values.size by omega)
      apply (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun m _ g w₁ =>
        (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun k _ h w₂ =>
          readyGet (listBound_grow hp (by omega)) _).bind fun xs _ _ w₃ hxs =>
            OneHot.select_ready (hkappa.grow (by omega)) hxs).bind
      intro shifted _ _ _ hshift
      exact .pure hshift
    intro windows _ _ z₄ hw
    exact .pure ⟨listBound_grow hp (by omega), fun h m v n => valBound_grow (hhighs h m v n) (by omega),
      fun _ _ e => ofList_value (P := fun ws => ListBound ws _) (ys := windows) hw e⟩

/-- The weight of a bounded place at a bounded shared point is bounded. -/
theorem Placements.weight_ready {P : Placements} {s : Builder} (hP : PlacementsBound P s) {place : Place}
    (hplace : PlaceBound place s) {shared : At} (hs : AtBound shared s) :
    ReadyStep s (P.weight place shared) ValBound := by
  unfold Placements.weight
  cases place with
  | fixed bits kappa =>
    dsimp only
    apply (readyOption (P := fun a _ => P.aboveWindow[kappa]? = some a) _ s fun _ e => e).bind
    intro above b _ z ha
    apply (masked_ready (listBound_grow (hP.above _ _ ha) z) (listBound_grow hs.1 z)).bind; intro m c _ w₀ hm
    exact stackedWeight_ready (listBound_grow hplace (by omega)) (zeros_bound _ _) hm
  | grouped group kappa window carry =>
    dsimp only
    apply (readyOption (P := fun h _ => shared.highs[group]? = some h) _ s fun _ e => e).bind
    intro highs b _ z hh
    have hhighs := hs.2.1 highs (List.mem_of_getElem? hh)
    apply (readyOption (P := fun w _ => shared.windows[kappa]? = some w) _ b fun _ e => e).bind
    intro ws c _ w₀ hw
    have hws := hs.2.2 kappa ws hw
    apply (StateStep.foldList _ _ _ ValBound (constant_bound _ _) ?_).bind
    · intro within d _ w₁ hwithin
      apply (readyMux _ _ _ (valBound_grow hplace.2 (by omega)) (valBound_grow (vector_get hhighs 1 (by omega))
        (by omega)) (valBound_grow (vector_get hhighs 0 (by omega)) (by omega))).bind
      intro mx _ _ w hmx
      exact readyMul _ _ hmx (valBound_grow hwithin w)
    · rintro ⟨bit, x⟩ m within d w₁ hwithin
      have ⟨mb, mx⟩ := List.of_mem_zip m
      apply (readyAdd _ _ (constant_bound _ _) (valBound_grow (hplace.1 bit mb) (by omega))).bind
      intro a _ _ w₂ h₁
      apply (readyAdd _ _ h₁ (valBound_grow (hws x mx) (by omega))).bind; intro a' _ _ w₃ h₂
      exact readyMul _ _ (valBound_grow hwithin (by omega)) h₂

private theorem column_place {P : Placements} {s : Builder} (hP : PlacementsBound P s) {column : Nat} {place : Place}
    (e : P.columns[column]?.join = some place) : PlaceBound place s := by
  cases found : P.columns[column]? with
  | none => simp [found] at e
  | some c =>
    have : c = some place := by simpa [found] using e
    subst this
    exact hP.columns _ (List.mem_of_getElem? found) place rfl

/-- What the places of the stack share at a bounded point is bounded. -/
theorem Placements.atStack_ready {P : Placements} {s : Builder} (hP : PlacementsBound P s) {x : List Val}
    (hx : ListBound x s) : ReadyStep s (P.atStack x) AtBound :=
  Placements.atCube_ready hP 0 hx

/-- The weight of the window above a column is bounded. -/
theorem Placements.above_ready {P : Placements} {s : Builder} (hP : PlacementsBound P s) (column : Nat)
    {shared : At} (hs : AtBound shared s) : ReadyStep s (P.above column shared) ValBound :=
  (readyOption (P := fun place _ => P.columns[column]?.join = some place) _ s fun _ e => e).bind
    fun _ _ _ z e => Placements.weight_ready (hP.grow z) ((column_place hP e).grow z) (hs.grow z)

/-- The weights of the claims of bounded points on the stack are bounded. -/
theorem Placements.onStack_ready {P : Placements} {s : Builder} (hP : PlacementsBound P s)
    {claims : List ColumnClaim} (hc : ∀ c ∈ claims, ListBound c.point s) {shared : At}
    (hs : AtBound shared s) : ReadyStep s (P.onStack claims shared) ListBound := by
  unfold Placements.onStack
  dsimp only
  apply (StateStep.foldList _ _ _ (fun (p : List Val × List (List Val × Source × Val)) b =>
    ListBound p.1 b ∧ ∀ q ∈ p.2, ValBound q.2.2 b) ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩ ?_).bind
  · rintro ⟨weights, _⟩ _ _ _ ⟨hw, _⟩
    exact .pure hw
  rintro claim mc ⟨weights, windows⟩ b z ⟨hw, hwin⟩
  apply (readyOption (P := fun place _ => P.columns[claim.column]?.join = some place) _ b fun _ e => e).bind
  intro place c _ z₁ hpl
  have hplace : PlaceBound place c := (column_place hP hpl).grow (by omega)
  have append {d : Builder} {x : Val} (hx : ValBound x d) (zd : c.values.size ≤ d.values.size) :
      ListBound (weights ++ [x]) d := fun v m => (List.mem_append.mp m).elim
        (fun m => valBound_grow (hw v m) (by omega)) (fun e => by cases List.mem_singleton.mp e; exact hx)
  split
  · rename_i bits _ _
    apply (stackedWeight_ready hplace (fun v m => (List.mem_append.mp m).elim
      (fun m => valBound_grow (hc claim mc v m) (by omega)) (fun m => (List.eq_of_mem_replicate m) ▸
        constant_bound _ _)) (listBound_grow hs.1 (by omega))).bind
    intro w d _ z₂ hw'
    exact .pure ⟨append hw' z₂, fun q m => valBound_grow (hwin q m) (by omega)⟩
  · split
    all_goals
      first
      | rename_i window found
        apply (StateStep.pure (I := FinishReady) (P := fun (r : Val × List (List Val × Source × Val)) d =>
          ValBound r.1 d ∧ ∀ q ∈ r.2, ValBound q.2.2 d) ⟨valBound_grow (hwin _ (List.mem_of_find?_eq_some found))
            (by omega), fun q m => valBound_grow (hwin q m) (by omega)⟩).bind
      | apply (readyOption _ c fun a e => listBound_grow (hP.above _ a e) (show s.values.size ≤ c.values.size by
          omega)).bind
        intro above d _ z₂ habove
        apply (StateStep.foldList _ _ _ ValBound (constant_bound _ _) ?_).bind
        rotate_left
        · rintro ⟨⟨p, a⟩, x⟩ m window e z₃ hwindow
          have ⟨mpa, mx⟩ := List.of_mem_zip m
          have ⟨mp, ma⟩ := List.of_mem_zip mpa
          apply (readyAdd _ _ (constant_bound _ _) (valBound_grow (habove a ma) z₃)).bind; intro below _ _ w₁ h₁
          apply (readyAdd _ _ (constant_bound _ _) (valBound_grow (hc claim mc p mp) (by omega))).bind
          intro q _ _ w₂ h₂
          apply (readyMul _ _ (valBound_grow h₁ w₂) (valBound_grow (hs.1 x mx) (by omega))).bind
          intro r _ _ w₃ h₃
          apply (readyAdd _ _ (valBound_grow h₂ w₃) h₃).bind; intro u _ _ w₄ h₄
          exact readyMul _ _ (valBound_grow hwindow (by omega)) h₄
        intro window e _ z₃ hwindow
        apply (StateStep.pure (I := FinishReady) (P := fun (r : Val × List (List Val × Source × Val)) d =>
          ValBound r.1 d ∧ ∀ q ∈ r.2, ValBound q.2.2 d) ⟨hwindow, fun q m => (List.mem_append.mp m).elim
            (fun m => valBound_grow (hwin q m) (by omega))
            (fun e => by cases List.mem_singleton.mp e; exact hwindow)⟩).bind
      rintro ⟨window, windows'⟩ d _ z₂ ⟨hwindow, hwin'⟩
      apply (Placements.weight_ready (hP.grow (by omega)) (hplace.grow (by omega)) (hs.grow (by omega))).bind
      intro w e _ z₃ hw'
      apply (readyMul _ _ (valBound_grow hwindow z₃) hw').bind; intro m f _ z₄ hm
      exact .pure ⟨append hm (by omega), fun q m => valBound_grow (hwin' q m) (by omega)⟩

theorem StateReady.mapVector {σ α β : Type} {J : σ → Builder → Prop} {n : Nat} (xs : Vector α n) {s : Builder}
    {x : σ} {f : α → StateT σ Build β} {B : β → Builder → Prop} (hx : J x s)
    (grow : ∀ {v b c}, B v b → b.values.size ≤ c.values.size → B v c)
    (each : ∀ a ∈ xs.toList, ∀ y t, s.values.size ≤ t.values.size → J y t → StateReady J t y (f a) B) :
    StateReady J s x (xs.mapM f) (fun vs b => ∀ v ∈ vs.toList, B v b) := by
  constructor; intro r t h run
  have map : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  have list : ((xs.toList.mapM f).run x).run s = some ((r.1.toList, r.2), t) := by
    rw [← map]
    simp only [StateT.run_map]
    rw [run]
    rfl
  obtain ⟨a, b, c, d⟩ := (StateReady.mapList (f := f) (B := B) xs.toList hx grow each).run h list
  exact ⟨a, b, c, d⟩

theorem StateReady.set {σ : Type} {J : σ → Builder → Prop} {s : Builder} {x y : σ} (h : J y s) :
    StateReady J s x (set y) (fun _ _ => True) :=
  ⟨fun hs run => by cases run; exact ⟨hs, le_rfl, h, trivial⟩⟩

private theorem selectors_ready (side : Nat) {point : List Val} {s : Builder} {P : Placements}
    (hP : PlacementsBound P s) (hp : ListBound point s) (c : Prop) [Decidable c] :
    StateReady PlacementsBound s P (do
      let cube ← liftM [1, 1, 2][side]?
      let shared ← liftM (P.atCube cube point)
      let sides ← liftM P.sides[side]?
      let selectors ← Vector.mapM (fun x => List.mapM (fun x => liftM (P.weight x shared)) x) sides
      if c then do
        set { P with pushed := some (point, selectors) }
        pure selectors
      else pure selectors : StateT Placements Build (Vector (List Val) 2))
      (fun v b => ∀ l ∈ v.toList, ListBound l b) := by
  apply (StateReady.lift placementsGrow hP (readyOption (P := fun _ _ => True) _ s fun _ _ => trivial)).bind
  intro cube y t z hy _
  apply (StateReady.lift placementsGrow hy (Placements.atCube_ready (hP.grow z) cube (listBound_grow hp z))).bind
  intro shared y₁ t₁ z₁ hy₁ hs
  apply (StateReady.lift placementsGrow hy₁ (readyOption (P := fun v _ => P.sides[side]? = some v) _ _
    fun _ e => e)).bind
  intro sides y₂ t₂ z₂ hy₂ hsides
  apply (StateReady.mapVector _ hy₂ (B := ListBound) (fun h z => listBound_grow h z) fun places mp y₃ t₃ z₃ hy₃ =>
    StateReady.mapList _ hy₃ (B := ValBound) (fun h z => valBound_grow h z) fun place m y₄ t₄ z₄ hy₄ =>
      StateReady.lift placementsGrow hy₄ (Placements.weight_ready (hP.grow (by omega))
        ((hP.sides sides (Vector.mem_toList_iff.mpr (Vector.mem_of_getElem? hsides)) places mp place m).grow (by omega))
        (hs.grow (by omega)))).bind
  intro selectors y₃ t₃ z₃ hy₃ hsel
  have pushed : PlacementsBound { P with pushed := some (point, selectors) } t₃ :=
    let h := hP.grow (show s.values.size ≤ t₃.values.size by omega)
    ⟨h.kappas, h.above, h.groups, h.columns, h.sides, fun pt sels e => by
      cases e; exact ⟨listBound_grow hp (by omega), hsel⟩⟩
  split
  · apply (StateReady.set (x := y₃) pushed).bind
    intro _ y₄ t₄ z₄ hy₄ _
    exact .pure hy₄ fun l m => listBound_grow (hsel l m) z₄
  · exact .pure hy₃ hsel

/-- The bus selectors of a side at a bounded point are bounded, and so are the placements after them. -/
theorem Placements.busSelectors_ready (side : Nat) {point : List Val} {s : Builder} {P : Placements}
    (hP : PlacementsBound P s) (hp : ListBound point s) :
    StateReady PlacementsBound s P (Placements.busSelectors side point)
      (fun v b => ∀ l ∈ v.toList, ListBound l b) := by
  unfold Placements.busSelectors
  apply StateReady.get
  dsimp only
  split
  · rename_i pushedAt selectors e
    split
    · rename_i same
      exact .pure hP fun l m => (hP.pushed _ _ e).2 l m
    · exact selectors_ready side hP hp _
  · exact selectors_ready side hP hp _

end VerifierCircuit.Proof
