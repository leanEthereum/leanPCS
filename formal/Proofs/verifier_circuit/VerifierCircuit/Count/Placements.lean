module

public import VerifierCircuit.Count.Stacking
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic
import Mathlib.Data.List.SplitBy
import LeanPcs.Field

/-!
# The sizes that the placements add

The graded lemmas of the places of the committed columns in the stack and of the bus blocks in their leaf cubes, and of
the eq weights that the claims put on them. A run of blocks of one kappa with constant indices records no gate. A run
with data indices is a group, with a fixed part and a part for each block.
-/

@[expose] public section

namespace VerifierCircuit.Count

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

attribute [local instance] lexOrd

/-- The window of a place has at most 8 bits. -/
def Narrow : Place → Prop
  | .fixed .. => True
  | .grouped _ _ window _ => window.length ≤ 8

/-- For each layout, each kappa of the placements is small and each place is narrow. -/
def PlacesBounded (p : Placements) : Prop :=
  KappasBounded p.kappas ∧ KappasLow p.kappas ∧ (∀ place ∈ p.columns.reduceOption, Narrow place) ∧
    ∀ c (h : c < 3), ∀ place ∈ (p.sides[c]).toList.flatten, Narrow place

instance : Counted (StateT Placements Build) := stateCounted PlacesBounded

/-- The placements of the layout `l`: each cube has at most a group for each run of one kappa of its blocks, and one
more for q_keccak in the stack, and each side has at most the blocks of its sources. -/
def PlacementsShape (l : LeanVM.Protocol.Verifier.Layout) (p : Placements) : Prop :=
  PlacesBounded p ∧ p.kappas.toList.length ≤ (stackingSources l).eraseDups.length ∧
    p.groups[0].length ≤ runs (stackedSources l) + 1 ∧ p.groups[1].length ≤ runs (sideSources l).1 ∧
    p.groups[2].length ≤ runs (sideSources l).2 ∧
    p.sides[0].toList.flatten.length ≤ (sideSources l).1.length ∧
    p.sides[1].toList.flatten.length ≤ (sideSources l).1.length ∧
    p.sides[2].toList.flatten.length ≤ (sideSources l).2.length ∧
    ∀ point selectors, p.pushed = some (point, selectors) → ∀ y ∈ selectors.toList, y.length ≤ (sideSources l).1.length

/-- The columns and the bus blocks of the layout `l` fit a window of 8 bits. -/
def PlacementsFit (l : LeanVM.Protocol.Verifier.Layout) : Prop :=
  (columnKappaSources l.logBytecode).length ≤ 256 ∧ (sideSources l).1.length ≤ 256 ∧ (sideSources l).2.length ≤ 256

/-! ## Steps -/

theorem option_some {α : Type} (o : Option α) : costs (liftM o : Build α) 0 fun x ↦ o = some x := by
  refine build_quiet fun s x t run ↦ ?_
  cases o <;> simp [liftM, monadLift, MonadLift.monadLift] at run
  obtain ⟨rfl, rfl⟩ := run; exact ⟨rfl, rfl, rfl, rfl⟩

theorem foldl_invariant {α β : Type} {f : β → α → β} {I : β → Prop} (xs : List α) {init : β} (hi : I init)
    (h : ∀ b, I b → ∀ x ∈ xs, I (f b x)) : I (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact hi
  | cons a xs ih => exact ih (h init hi a (by simp)) fun b hb x hx ↦ h b hb x (by simp [hx])

/-- A `mapM` whose body needs its element's key among `keys` runs at most once for each key. -/
theorem costs_mapM_keys {α β γ : Type} {f : α × β → Build γ} {c : Sizes} (keys : List α) (xs : List (α × β))
    (hnodup : (xs.map Prod.fst).Nodup) (h : ∀ x ∈ xs, costs (f x) c fun _ ↦ x.1 ∈ keys) :
    Costs (xs.mapM f) (keys.length • c) := by
  have all : ∀ ys : List (α × β), (∀ x ∈ ys, costs (f x) c fun _ ↦ x.1 ∈ keys) →
      costs (ys.mapM f) (ys.length • c) fun _ ↦ ∀ x ∈ ys, x.1 ∈ keys := by
    intro ys hys
    induction ys with
    | nil => exact costs_le (Counted.pure (by simp)) (by sizes_le)
    | cons a ys ih =>
      rw [List.mapM_cons]
      refine costs_le (Counted.bind (hys a (by simp)) fun _ ha ↦ Counted.bind (ih fun x hx ↦ hys x (by simp [hx]))
        fun _ hall ↦ Counted.pure (List.forall_mem_cons.mpr ⟨ha, hall⟩)) (by simp only [List.length_cons]; sizes_le)
  intro s ys t hs run
  obtain ⟨le, ht, hall⟩ := all xs h hs run
  have hlen : xs.length ≤ keys.length := by
    simpa using hnodup.length_le_of_subset fun a ha ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hall x hx
  exact ⟨by have := Sizes.smul_le_smul_right c hlen; sizes_le, ht, trivial⟩

/-- A lifted action keeps the state. -/
theorem state_lift {σ α : Type} {Inv : σ → Prop} {f : Build α} {n : Sizes} {P : α → Prop} (h : costs f n P) :
    (stateCounted Inv).costs (liftM (m := StateT Builder Option) f : StateT σ Build α) n P := by
  intro s hs
  show costs ((StateT.lift f : StateT σ Build α).run s) n _
  rw [StateT.run_lift]
  exact costs_le (Counted.bind h fun x hx ↦
    Counted.pure (m := Build) (P := fun y : α × σ ↦ Inv y.2 ∧ P y.1) ⟨hs, hx⟩) (by sizes_le)

theorem state_get {σ : Type} {Inv : σ → Prop} : (stateCounted Inv).costs (get : StateT σ Build σ) 0 Inv := by
  intro s hs b x b' hb run; cases run; exact ⟨by sizes_le, hb, hs, hs⟩

theorem state_set {σ : Type} {Inv : σ → Prop} {t : σ} (h : Inv t) :
    (stateCounted Inv).costs (set t : StateT σ Build PUnit) 0 fun _ ↦ True := by
  intro s _ b x b' hb run; cases run; exact ⟨by sizes_le, hb, h, trivial⟩

/-- A `mapM` of a vector has the bound and the facts of the `mapM` of its list. -/
theorem state_vector_mapM {σ α β : Type} {Inv : σ → Prop} {n : Nat} {f : α → StateT σ Build β} {k : Sizes}
    {Q : β → Prop} (xs : Vector α n) (h : (stateCounted Inv).costs (xs.toList.mapM f) k fun ys ↦ ∀ y ∈ ys, Q y) :
    (stateCounted Inv).costs (xs.mapM f) k fun ys ↦ ∀ y ∈ ys.toList, Q y := by
  intro s hs b ys b' hb run
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  have run' : ((xs.toList.mapM f).run s).run b = some ((ys.1.toList, ys.2), b') := by
    rw [← eq]; simp only [StateT.run_map, run]; rfl
  exact h s hs hb run'

/-- Nested `mapM`s run their body once for each element of the flattened list. -/
theorem costs_mapM_mapM {m : Type → Type} [Monad m] [LawfulMonad m] [Counted m] {α β : Type} {g : α → m β}
    {w : Sizes} : ∀ L : List (List α), (∀ x ∈ L.flatten, Costs (g x) w) →
      costs (L.mapM (·.mapM g)) (L.flatten.length • w) fun ys ↦ ∀ y ∈ ys, y.length ≤ L.flatten.length
  | [], _ => costs_le (Counted.pure (by simp)) (by sizes_le)
  | ps :: L, h => by
    rw [List.mapM_cons]
    refine costs_le (Counted.bind (costs_mapM (Q := fun _ ↦ True) ps fun x hx ↦ h x (by simp [hx])) fun y hy ↦
      Counted.bind (costs_mapM_mapM L fun x hx ↦ h x (by simp [hx])) fun ys hys ↦ Counted.pure ?_) ?_
    · simp only [List.flatten_cons, List.length_append, List.forall_mem_cons, hy.1]
      exact ⟨by omega, fun z hz ↦ by have := hys z hz; omega⟩
    · simp only [List.flatten_cons, List.length_append]; sizes_le

theorem state_mapM_mapM {σ α β : Type} {Inv : σ → Prop} {g : α → StateT σ Build β} {w : Sizes}
    (L : List (List α)) (h : ∀ x ∈ L.flatten, (stateCounted Inv).costs (g x) w fun _ ↦ True) :
    (stateCounted Inv).costs (L.mapM (·.mapM g)) (L.flatten.length • w)
      fun ys ↦ ∀ y ∈ ys, y.length ≤ L.flatten.length :=
  @costs_mapM_mapM (StateT σ Build) _ _ (stateCounted Inv) α β g w L h

/-- An action from a state with `Pre` to a state with `Post`, with the sizes `n` and a fact of its result. -/
def Step {σ α : Type} (Pre Post : σ → Prop) (f : StateT σ Build α) (n : Sizes) (P : α → Prop) : Prop :=
  ∀ s, Pre s → costs (f.run s) n fun r ↦ Post r.2 ∧ P r.1

section Step

variable {σ α β : Type} {Pre Mid Post : σ → Prop}

theorem step_bind {f : StateT σ Build α} {g : α → StateT σ Build β} {n k : Sizes} {P : α → Prop} {Q : β → Prop}
    (hf : Step Pre Mid f n P) (hg : ∀ x, P x → Step Mid Post (g x) k Q) : Step Pre Post (f >>= g) (n + k) Q := by
  intro s hs
  rw [StateT.run_bind]
  exact Counted.bind (hf s hs) fun r hr ↦ hg r.1 hr.2 r.2 hr.1

theorem step_le {f : StateT σ Build α} {n k : Sizes} {P Q : α → Prop} (h : Step Pre Post f n P) (hn : n ≤ k)
    (hq : ∀ x, P x → Q x) : Step Pre Post f k Q :=
  fun s hs ↦ Counted.mono (h s hs) hn fun r hr ↦ ⟨hr.1, hq r.1 hr.2⟩

theorem step_pure {x : α} {P : α → Prop} (h : ∀ s, Pre s → Post s) (hx : P x) :
    Step Pre Post (pure x : StateT σ Build α) 0 P := by
  intro s hs; rw [StateT.run_pure]; exact Counted.pure (m := Build) ⟨h s hs, hx⟩

theorem step_lift {f : Build α} {n : Sizes} {P : α → Prop} (hf : costs f n P) :
    Step Pre Pre (liftM (m := StateT Builder Option) f : StateT σ Build α) n P :=
  state_lift (Inv := Pre) hf

theorem step_get : Step Pre Pre (get : StateT σ Build σ) 0 Pre := state_get

theorem step_modify {F : σ → σ} (h : ∀ s, Pre s → Post (F s)) :
    Step Pre Post (modify F : StateT σ Build PUnit) 0 fun _ ↦ True := by
  intro s hs b x b' hb run; cases run; exact ⟨by sizes_le, hb, h s hs, trivial⟩

theorem step_forIn {f : α → β → StateT σ Build (ForInStep β)} {n : Sizes} {k : Nat} (xs : List α) (init : β)
    (hk : xs.length ≤ k) (h : ∀ x ∈ xs, ∀ b, Step Pre Pre (f x b) n fun _ ↦ True) :
    Step Pre Pre (forIn xs init f) (k • n) fun _ ↦ True :=
  @costs_forIn_le (StateT σ Build) _ (stateCounted Pre) _ _ f n k xs init hk h

theorem step_forIn_quiet {f : α → β → StateT σ Build (ForInStep β)} (xs : List α) (init : β)
    (h : ∀ x ∈ xs, ∀ b, Step Pre Pre (f x b) 0 fun _ ↦ True) : Step Pre Pre (forIn xs init f) 0 fun _ ↦ True :=
  step_le (step_forIn xs init (Nat.le_refl _) h) (by sizes_le) fun _ h ↦ h

theorem step_foldlM {f : β → α → StateT σ Build β} {n : Sizes} {k : Nat} (xs : List α) (init : β)
    (hk : xs.length ≤ k) (h : ∀ b, ∀ x ∈ xs, Step Pre Pre (f b x) n fun _ ↦ True) :
    Step Pre Pre (xs.foldlM f init) (k • n) fun _ ↦ True :=
  @costs_foldlM_le (StateT σ Build) _ (stateCounted Pre) _ _ f n k xs init hk h

theorem step_mapM {f : α → StateT σ Build β} {n : Sizes} {Q : β → Prop} (xs : List α)
    (h : ∀ x ∈ xs, Step Pre Pre (f x) n Q) :
    Step Pre Pre (xs.mapM f) (xs.length • n) fun ys ↦ ys.length = xs.length ∧ ∀ y ∈ ys, Q y :=
  @costs_mapM (StateT σ Build) _ (stateCounted Pre) _ _ _ f n Q xs h

theorem step_mapM_le {f : α → StateT σ Build β} {n : Sizes} {Q : β → Prop} {k : Nat} (xs : List α)
    (hk : xs.length ≤ k) (h : ∀ x ∈ xs, Step Pre Pre (f x) n Q) :
    Step Pre Pre (xs.mapM f) (k • n) fun ys ↦ ys.length = xs.length ∧ ∀ y ∈ ys, Q y :=
  step_le (step_mapM xs h) (Sizes.smul_le_smul_right n hk) fun _ h ↦ h

theorem step_post {f : StateT σ Build α} {n : Sizes} {P : α → Prop} (h : Step Pre Mid f n P)
    (hpost : ∀ s, Mid s → Post s) : Step Pre Post f n P :=
  fun s hs ↦ Counted.mono (h s hs) (Sizes.le_refl _) fun _ hr ↦ ⟨hpost _ hr.1, hr.2⟩

theorem step_pre {f : StateT σ Build α} {n : Sizes} {P : α → Prop} (h : Step Mid Post f n P)
    (hpre : ∀ s, Pre s → Mid s) : Step Pre Post f n P :=
  fun s hs ↦ h s (hpre s hs)

theorem step_discard {f : StateT σ Build α} {n : Sizes} {P : α → Prop} (h : Step Pre Post f n P) :
    Step Pre Post (discard f) n fun _ ↦ True := by
  show Step Pre Post ((fun _ ↦ PUnit.unit) <$> f) n _
  rw [← bind_pure_comp]
  exact step_le (step_bind h fun _ _ ↦ step_pure (P := fun _ ↦ True) (fun _ h ↦ h) trivial) (by sizes_le)
    fun _ _ ↦ trivial

theorem step_run {f : StateT σ Build α} {n : Sizes} {P : α → Prop} {s : σ} (h : Step Pre Post f n P)
    (hs : Pre s) : costs (f.run s) n fun r ↦ Post r.2 :=
  Counted.mono (h s hs) (Sizes.le_refl _) fun _ hr ↦ hr.1

theorem step_ite {c : Prop} [Decidable c] {f g : StateT σ Build α} {n k : Sizes} {P : α → Prop}
    (hf : Step Pre Post f n P) (hg : Step Pre Post g k P) : Step Pre Post (if c then f else g) (max n k) P := by
  split
  · exact step_le hf (by sizes_le) fun _ h ↦ h
  · exact step_le hg (by sizes_le) fun _ h ↦ h

end Step

theorem hints_width_costs (value start stop : Nat) {k : Nat} (hk : stop - start ≤ k) :
    costs (hints value start stop) (((k + 2) / 3) • ⟨5, 0, 0⟩) fun bits ↦ bits.length = start + (stop - start) := by
  unfold hints
  exact costs_le (Counted.bind (guard_costs _) fun _ _ ↦ Counted.bind (booleans_costs _ (by simpa using hk))
    fun bits hbits ↦ Counted.pure (by simp [hbits])) (by sizes_le)

/-! ## Weights -/

theorem masked_costs (above point : List Val) {k : Nat} (hk : point.length ≤ k) :
    costs (masked above point) (k • ⟨3, 0, 0⟩) fun xs ↦ xs.length ≤ point.length := by
  unfold masked
  have hzip : (above.zip point).length ≤ k := by simp only [List.length_zip]; omega
  exact Counted.mono (costs_mapM (Q := fun _ ↦ True) _ fun _ _ ↦ mul_costs _ _)
    (Sizes.smul_le_smul_right _ hzip) fun xs h ↦ by simp only [h.1, List.length_zip]; omega

theorem stackedWeight_costs (indexBits point x : List Val) {k : Nat} (hk : min point.length x.length ≤ k) :
    Costs (stackedWeight indexBits point x) (k • ⟨6, 0, 0⟩) := by
  unfold stackedWeight
  refine costs_le (costs_bind (guard_costs _) fun _ ↦ costs_foldlM_le (n := ⟨6, 0, 0⟩) (k := k) _ _ ?_
    fun _ _ _ ↦ by count_auto) (by sizes_le)
  simp only [List.length_zip]; omega

/-- The sizes of the eq weight of a block at a point of `k` coordinates. -/
def weightCost (k : Nat) : Sizes := ⟨9 * k + 48, 0, 0⟩

/-- The eq weight of a grouped block reads its window of at most 8 bits. -/
theorem grouped_weight_costs (p : Placements) (group : Nat) (kappa : Source) (window : List Val) (carry : Val)
    (shared : At) (hwindow : window.length ≤ 8) :
    Costs (p.weight (.grouped group kappa window carry) shared) ⟨48, 0, 0⟩ := by
  unfold Placements.weight
  refine costs_le (costs_bind (option_costs _) fun highs ↦ costs_bind (option_costs _) fun windows ↦
    costs_bind (costs_foldlM_le (n := ⟨5, 0, 0⟩) (k := 8) _ _ ?_ fun _ _ _ ↦ by count_auto) fun _ ↦
    (by count_auto : Costs _ ⟨8, 0, 0⟩)) (by sizes_le)
  simp only [List.length_zip]; omega

theorem weight_costs (p : Placements) (place : Place) (shared : At) {k : Nat} (hplace : Narrow place)
    (hk : shared.point.length ≤ k) : Costs (p.weight place shared) (weightCost k) := by
  cases place with
  | fixed bits kappa =>
    unfold Placements.weight
    refine costs_le (costs_bind (option_costs _) fun above ↦ Counted.bind (masked_costs above _ hk) fun x _ ↦
      stackedWeight_costs bits _ x (k := k) (by simp only [List.length_replicate]; omega))
      (by simp only [weightCost]; sizes_le)
  | grouped group kappa window carry =>
    exact costs_le (grouped_weight_costs p group kappa window carry shared hplace) (by simp only [weightCost]; sizes_le)
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply weight_costs)

/-- The sizes of what the places of a cube with `g` groups and `d` kappas share at a point of `k` coordinates. -/
def atCost (g d k : Nat) : Sizes := g • k • ⟨15, 0, 0⟩ + d • ⟨1280, 0, 0⟩

theorem atCube_costs (p : Placements) (cube : Nat) (point : List Val) {g d k : Nat} (hp : PlacesBounded p)
    (hg : ∀ h : cube < 3, p.groups[cube].length ≤ g) (hd : p.kappas.toList.length ≤ d) (hk : point.length ≤ k) :
    costs (p.atCube cube point) (atCost g d k) fun shared ↦ shared.point = point := by
  unfold Placements.atCube
  have high (group : Group) : Costs (do
      let above ← liftM p.aboveWindow[group.kappa]?
      let masked ← (List.range point.length).mapM fun k => do
        if k < group.width then return .constant 0
        (← liftM above[k - group.width]?).mul (← liftM point[k]?)
      group.high.mapM fun bits =>
        if bits.isEmpty then pure (.constant 0)
        else stackedWeight (bits.take point.length) (List.replicate point.length (.constant 0)) masked :
      Build (Vector Val 2)) (k • ⟨15, 0, 0⟩) := by
    refine costs_le (costs_bind (option_costs _) fun _ ↦ costs_bind (costs_mapM_le (n := ⟨3, 0, 0⟩) _
      (by simpa using hk) fun _ _ ↦ by count_auto) fun _ ↦ vector_mapM _ fun _ ↦ costs_ite (costs_pure _)
      (stackedWeight_costs _ _ _ (k := k) (by simp only [List.length_replicate]; omega))) (by sizes_le)
  have keys : p.kappas.keys.length ≤ d := by
    rw [← Std.TreeMap.map_fst_toList_eq_keys, List.length_map]; exact hd
  refine costs_le (n := 0 + (g • k • ⟨15, 0, 0⟩ + p.kappas.keys.length • ⟨1280, 0, 0⟩))
    (Counted.bind (option_some _) fun groups hgroups ↦ costs_bind (costs_mapM_le (k := g) groups ?_
    fun group _ ↦ high group) fun highs ↦
      (?_ : costs _ (p.kappas.keys.length • ⟨1280, 0, 0⟩) fun shared : At ↦ shared.point = point))
    (by have := Sizes.smul_le_smul_right ⟨1280, 0, 0⟩ keys; simp only [atCost]; sizes_le)
  · obtain ⟨hc, rfl⟩ := Vector.getElem?_eq_some_iff.mp hgroups; exact hg hc
  have windows : ∀ places : List Place, (∀ place ∈ places, Narrow place) → ∀ x ∈ (places.foldl (fun widths place =>
      match place with
      | .grouped _ kappa window _ => widths.insert kappa (max (widths.getD kappa 0) window.length)
      | .fixed .. => widths) ({} : Std.TreeMap Source Nat)).toList, x.2 ≤ 8 := by
    intro places hplaces x hx
    refine foldl_invariant (I := fun w : Std.TreeMap Source Nat ↦ ∀ a b, w[a]? = some b → b ≤ 8) places
      ?_ (fun w hw place hplace ↦ ?_) x.1 x.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx)
    · simp
    cases place with
    | fixed => exact hw
    | grouped _ kappa window _ =>
      have narrow : window.length ≤ 8 := hplaces _ hplace
      intro a v hv
      rw [Std.TreeMap.getElem?_insert] at hv
      split at hv
      · cases hv
        rw [Std.TreeMap.getD_eq_getD_getElem?]
        cases h : w[kappa]? with
        | none => simp only [Option.getD_none]; omega
        | some b => have := hw kappa b h; simp only [Option.getD_some]; omega
      · exact hw a v hv
  dsimp only
  split
  case' isTrue =>
    rw [pure_bind]
    have hn := hp.2.2.1
    generalize p.columns.reduceOption = places at hn ⊢
  case' isFalse =>
    rw [← bind_pure_comp, bind_assoc]
    refine costs_le (n := 0 + p.kappas.keys.length • ⟨1280, 0, 0⟩)
      (Counted.bind (option_some _) fun v hv ↦ ?_) (by sizes_le)
    obtain ⟨hc, rfl⟩ := Vector.getElem?_eq_some_iff.mp hv
    have hn := hp.2.2.2 cube hc
    rw [pure_bind]
    generalize p.sides[cube].toList.flatten = places at hn ⊢
  all_goals
    refine costs_le (n := p.kappas.keys.length • ⟨1280, 0, 0⟩ + 0) (costs_bind (costs_mapM_keys
      (c := ⟨1280, 0, 0⟩) p.kappas.keys _ ?_ fun x hx ↦ ?_) fun _ ↦
      Counted.pure (P := fun shared : At ↦ shared.point = point) rfl)
      (by sizes_le)
    · rw [Std.TreeMap.map_fst_toList_eq_keys]; exact Std.TreeMap.nodup_keys
    obtain ⟨source, width⟩ := x
    have hwidth : width ≤ 8 := windows places hn _ hx
    refine costs_le (n := 0 + (8 • (0 + 32 • ⟨5, 0, 0⟩) + 0)) (Counted.bind (option_some _) fun kappa hkappa ↦
      costs_bind (costs_mapM_le (k := 8) _
      (by simpa using hwidth) fun _ _ ↦ costs_bind (costs_mapM_le (n := 0) _ (Nat.le_refl _) fun _ _ ↦
      option_costs _) fun _ ↦ costs_le (oneHot_select_costs _ _) (Sizes.smul_le_smul_right _ (hp.1 _ _ hkappa).1))
      fun _ ↦ Counted.pure (Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [hkappa]))))
      (by sizes_le)

theorem atStack_costs (l : LeanVM.Protocol.Verifier.Layout) (p : Placements) (x : List Val) {k : Nat} (hp :
                                                                                                        PlacementsShape
                                                                                                            l p)
    (hk : x.length ≤ k) :
    costs (p.atStack x) (atCost (runs (stackedSources l) + 1) (stackingSources l).eraseDups.length k)
      fun shared ↦ shared.point = x :=
  atCube_costs p 0 x hp.1 (fun _ ↦ hp.2.2.1) hp.2.1 hk

theorem column_narrow {p : Placements} {column : Nat} {place : Place} (hp : PlacesBounded p)
    (h : p.columns[column]?.join = some place) : Narrow place := by
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (Option.join_eq_some_iff.mp h)
  have hmem : some place ∈ p.columns := by rw [← hget]; exact List.getElem_mem hi
  exact hp.2.2.1 place (List.mem_filterMap.mpr ⟨_, hmem, rfl⟩)

theorem above_costs (l : LeanVM.Protocol.Verifier.Layout) (p : Placements) (column : Nat) (shared : At) {k : Nat}
    (hp : PlacementsShape l p) (hk : shared.point.length ≤ k) : Costs (p.above column shared) (weightCost k) := by
  unfold Placements.above
  exact costs_le (Counted.bind (option_some _) fun place hplace ↦
    weight_costs p place shared (column_narrow hp.1 hplace) hk) (by sizes_le)

/-- The sizes of the weight of a claim on the stack at a point of `k` coordinates. -/
def claimCost (k : Nat) : Sizes := ⟨9 * k + 51, 0, 0⟩

theorem onStack_costs (l : LeanVM.Protocol.Verifier.Layout) (p : Placements) (claims : List ColumnClaim) (shared : At)
    {c k : Nat}
    (hp : PlacementsShape l p) (hc : claims.length ≤ c) (hk : shared.point.length ≤ k) :
    Costs (p.onStack claims shared) (c • claimCost k) := by
  unfold Placements.onStack
  refine costs_le (costs_bind (costs_foldlM_le (n := claimCost k) _ _ hc fun ⟨weights, windows⟩ claim _ ↦ ?_)
    fun _ ↦ costs_pure _) (by sizes_le)
  dsimp only
  refine costs_le (n := 0 + claimCost k) (Counted.bind (option_some _) fun place hplace ↦ ?_) (by sizes_le)
  have narrow := column_narrow hp.1 hplace
  cases place with
  | fixed bits kappa =>
    exact costs_le (costs_bind (stackedWeight_costs _ _ _ (k := k) (by omega)) fun _ ↦ costs_pure _)
      (by simp only [claimCost]; sizes_le)
  | grouped group kappa window carry =>
    have tail := grouped_weight_costs p group kappa window carry shared narrow
    dsimp only
    split
    · exact costs_le (n := 0 + (⟨48, 0, 0⟩ + (⟨3, 0, 0⟩ + 0))) (costs_bind (costs_pure _) fun _ ↦
        costs_bind tail fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦ costs_pure _)
        (by simp only [claimCost]; sizes_le)
    · refine costs_le (n := 0 + (k • ⟨9, 0, 0⟩ + (0 + (⟨48, 0, 0⟩ + (⟨3, 0, 0⟩ + 0)))))
        (costs_bind (option_costs _) fun _ ↦ costs_bind (costs_foldlM_le (n := ⟨9, 0, 0⟩) (k := k) _ _ ?_
        fun _ _ _ ↦ costs_le (costs_bind (add_costs _ _) fun _ ↦ costs_bind (add_costs _ _) fun _ ↦
          costs_bind (mul_costs _ _) fun _ ↦ costs_bind (add_costs _ _) fun _ ↦ mul_costs _ _) (by sizes_le))
        fun _ ↦ costs_bind (costs_pure _) fun _ ↦ costs_bind tail fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦
        costs_pure _) (by simp only [claimCost]; sizes_le)
      simp only [List.length_zip]; omega

/-- The most blocks of a bus side. -/
def sideBlocks (l : LeanVM.Protocol.Verifier.Layout) : Nat := max (sideSources l).1.length (sideSources l).2.length

/-- The sizes of the selectors of a bus side at a point of `k` coordinates. -/
def busCost (l : LeanVM.Protocol.Verifier.Layout) (k : Nat) : Sizes :=
  atCost (max (runs (sideSources l).1) (runs (sideSources l).2)) (stackingSources l).eraseDups.length k +
    sideBlocks l • weightCost k

theorem busSelectors_costs (l : LeanVM.Protocol.Verifier.Layout) (p : Placements) (side : Nat) (point : List Val) {k :
                                                                                                                    Nat}
    (hp : PlacementsShape l p) (hk : point.length ≤ k) :
    costs ((Placements.busSelectors side point).run p) (busCost l k)
      fun r ↦ PlacementsShape l r.2 ∧ r.1[0].length ≤ sideBlocks l ∧ r.1[1].length ≤ sideBlocks l := by
  let := stateCounted (PlacementsShape l)
  suffices h : costs (Placements.busSelectors side point) (busCost l k)
      fun selectors ↦ ∀ y ∈ selectors.toList, y.length ≤ sideBlocks l from
    Counted.mono (h p hp) (Sizes.le_refl _) fun r hr ↦
      ⟨hr.1, hr.2 _ (by simp [Vector.toList]), hr.2 _ (by simp [Vector.toList])⟩
  unfold Placements.busSelectors
  refine costs_le (n := 0 + busCost l k) (Counted.bind state_get fun placements hplace ↦ ?_) (by sizes_le)
  dsimp only
  have shape := hplace
  obtain ⟨hb, hd, -, hg1, hg2, hs0, hs1, hs2, hpushed⟩ := shape
  have wide : ∀ c (h : c < 3), placements.sides[c].toList.flatten.length ≤ sideBlocks l := by
    intro c h
    unfold sideBlocks
    rcases c with _ | _ | _ | c
    · exact Nat.le_trans hs0 (Nat.le_max_left _ _)
    · exact Nat.le_trans hs1 (Nat.le_max_left _ _)
    · exact Nat.le_trans hs2 (Nat.le_max_right _ _)
    · omega
  split
  case' h_1 => split
  all_goals first
    | exact costs_le (Counted.pure fun y hy ↦ Nat.le_trans (hpushed _ _ ‹_› y hy) (Nat.le_max_left _ _))
        (by sizes_le)
    | (refine costs_le (Counted.bind (state_lift (option_some _)) fun cube hcube ↦ Counted.bind
          (state_lift (atCube_costs placements cube point hb (g := max (runs (sideSources l).1)
            (runs (sideSources l).2)) ?_ hd hk)) fun shared hshared ↦ Counted.bind (state_lift (option_some _))
          fun sides hsides ↦ (?_ : costs _ (sideBlocks l • weightCost k) _)) (by simp only [busCost]; sizes_le)
       · obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.mp hcube
         intro _
         rcases side with _ | _ | _ | side
         · exact Nat.le_trans hg1 (Nat.le_max_left _ _)
         · exact Nat.le_trans hg1 (Nat.le_max_left _ _)
         · exact Nat.le_trans hg2 (Nat.le_max_right _ _)
         · simp only [List.length_cons, List.length_nil] at hs; omega
       obtain ⟨hs, rfl⟩ := Vector.getElem?_eq_some_iff.mp hsides
       refine costs_le (Counted.bind (state_vector_mapM _ (state_mapM_mapM (Inv := PlacementsShape l)
         (w := weightCost k) _ fun place hplace ↦ state_lift (Inv := PlacementsShape l)
           (weight_costs placements place shared (hb.2.2.2 side hs place hplace) (by rw [hshared]; exact hk))))
         fun selectors hselectors ↦ (?_ : costs _ 0 _))
         (by have := Sizes.smul_le_smul_right (weightCost k) (wide side hs); sizes_le)
       have bounded : ∀ y ∈ selectors.toList, y.length ≤ sideBlocks l := fun y hy ↦
         Nat.le_trans (hselectors y hy) (wide side hs)
       split
       · rename_i condition
         obtain ⟨rfl, -⟩ := condition
         refine costs_le (costs_bind (state_set ⟨hb, hd, hplace.2.2.1, hg1, hg2, hs0, hs1, hs2, ?_⟩) fun _ ↦
           Counted.pure bounded) (by sizes_le)
         rintro _ _ ⟨⟩ y hy
         exact Nat.le_trans (hselectors y hy) hs0
       · exact Counted.pure bounded)

/-- The sizes of a group of `n` blocks. -/
def groupCost (n : Nat) : Sizes := ⟨1300 + 90 * n, 0, 0⟩

/-- The placements `q` extend `p` by at most `d` groups in cube `cube` and keep the rest. -/
def Extends (cube d : Nat) (p q : Placements) : Prop :=
  q.kappas = p.kappas ∧ q.aboveWindow = p.aboveWindow ∧ q.columns = p.columns ∧ q.sides = p.sides ∧
    q.pushed = p.pushed ∧ ∀ c (h : c < 3), q.groups[c].length ≤ p.groups[c].length + if c = cube then d else 0

theorem log2Ceil_le_eight {n : Nat} (h : n ≤ 256) : log2Ceil n ≤ 8 := by
  unfold log2Ceil bitLength
  split
  · omega
  · have := (Nat.log2_lt (n := n - 1) (k := 8) (by omega)).mpr (by omega)
    omega

theorem group_costs (cube : Nat) (run : List Block) (top : Nat) (p : Placements) (hp : PlacesBounded p)
    (hrun : run.length ≤ 256) (htop : top ≤ 32) :
    costs ((Placements.group cube run top).run p) (groupCost run.length)
      fun r ↦ PlacesBounded r.2 ∧ Extends cube 1 p r.2 ∧ r.1.length = run.length ∧ ∀ place ∈ r.1, Narrow place := by
  suffices h : Step (· = p) (fun q ↦ PlacesBounded q ∧ Extends cube 1 p q) (Placements.group cube run top)
      (groupCost run.length) (fun places ↦ places.length = run.length ∧ ∀ place ∈ places, Narrow place) from
    Counted.mono (h p rfl) (Sizes.le_refl _) fun r hr ↦ ⟨hr.1.1, hr.1.2, hr.2⟩
  unfold Placements.group
  cases run with
  | nil => intro s _ b x b' _ run; simp [StateT.run_failure, Option.failure_eq_none] at run
  | cons first rest =>
  have hwidth := log2Ceil_le_eight hrun
  generalize log2Ceil (first :: rest).length = width at hwidth ⊢
  dsimp only
  apply step_le
  case h =>
    apply step_bind step_get; intro q hq
    apply step_bind (step_lift (option_some _)); intro x hx
    subst hq
    obtain ⟨kappa, mask, step⟩ := x
    obtain ⟨hentries, -⟩ := hp.1 _ _ hx
    have hlow := hp.2.1 _ _ hx
    have hhigh : kappa.high - kappa.low ≤ 31 := by simp only [OneHot.high] at hentries ⊢; omega
    dsimp only at hentries hlow ⊢
    apply step_bind step_get; intro q hq
    subst hq
    apply step_bind (step_lift (option_some _)); intro above _
    have body (bits : List Val) (k : Nat) : Step (· = q) (· = q) (do
        let a ← liftM (m := StateT Builder Option) (liftM (m := Option) above[k - width]?)
        let a ← liftM (m := StateT Builder Option) ((Val.constant 1).add a)
        let b ← liftM (m := StateT Builder Option) (liftM (m := Option) bits[k]?)
        liftM (m := StateT Builder Option) (assertEqIf a b (Val.constant 0))
        pure (ForInStep.yield PUnit.unit) : StateT Placements Build (ForInStep PUnit)) ⟨6, 0, 0⟩ fun _ ↦ True :=
      step_le (step_bind (step_lift (option_costs _)) fun _ _ ↦ step_bind (step_lift (add_costs _ _)) fun _ _ ↦
        step_bind (step_lift (option_costs _)) fun _ _ ↦ step_bind (step_lift (assertEqIf_costs _ _ _)) fun _ _ ↦
        step_pure (fun _ h ↦ h) trivial) (by sizes_le) fun _ h ↦ h
    apply step_bind (step_bind (step_lift (hints_width_costs _ _ _ (k := 33) ?h1)) fun bits hbits ↦ ?c1)
    case c1 =>
      apply step_bind (step_forIn (k := 31)
        (List.range' (kappa.low + width) (kappa.high - kappa.low)) _ (by rw [List.length_range']; exact hhigh)
        fun k _ _ ↦ body bits k)
      intro _ _
      exact step_pure (P := fun bits : List Val ↦ bits.length ≤ 48) (fun _ h ↦ h) (by omega)
    case h1 => omega
    intro low hlow
    apply step_ite
    case' hf =>
      apply step_bind (step_bind (step_lift (hints_width_costs _ _ _ (k := 33) (by omega))) fun bits hbits ↦
        step_bind (step_forIn (k := 31) (List.range' (kappa.low + width) (kappa.high - kappa.low)) _
          (by rw [List.length_range']; exact hhigh) fun k _ _ ↦ body bits k) fun _ _ ↦
        step_pure (P := fun bits : List Val ↦ bits.length ≤ 48) (fun _ h ↦ h) (by omega))
      intro high hhigh'
    case' hg =>
      apply step_bind (step_pure (P := fun bits : List Val ↦ bits.length ≤ 48) (fun _ h ↦ h) (by simp))
      intro high hhigh'
    all_goals
      apply step_bind (step_lift (powerOf_costs low (k := 48) hlow)); intro _ _
      apply step_bind (step_lift (powerOf_costs high (k := 48) hhigh')); intro _ _
      apply step_bind (step_foldlM (k := 8) _ _ (by simpa using hwidth) fun b _ _ ↦
        step_bind (step_lift (mul_costs _ _)) fun _ _ ↦ step_pure (fun _ h ↦ h) trivial)
      intro steps _
      apply step_bind step_get; intro q' hq'
      subst hq'
      apply step_bind (step_lift (option_some _)); intro groups hgroups
      apply step_bind (step_mapM_le (Q := Narrow) (n := ⟨88, 0, 0⟩) (k := rest.length + 1) _ (by simp) ?body)
      case body =>
        intro x _
        apply step_le
        case h =>
          apply step_bind (step_lift (hints_width_costs _ _ _ (k := 9) (by split <;> omega))); intro bits hbits
          apply step_bind (step_foldlM (k := 8) _ _ (by simp only [List.length_zip, List.length_take]; omega)
            fun b _ _ ↦ step_bind (step_lift (add_costs _ _)) fun _ _ ↦ step_bind (step_lift (mul_costs _ _))
              fun _ _ ↦ step_bind (step_lift (add_costs _ _)) fun _ _ ↦ step_lift (mul_costs _ _))
          intro _ _
          apply step_bind (step_lift (mux_costs _ _ _)); intro _ _
          apply step_bind (step_lift (mul_costs _ _)); intro _ _
          apply step_bind (step_lift (assertEq_costs _ _)); intro _ _
          exact step_pure (P := Narrow) (fun _ h ↦ h)
            (show (bits.take width).length ≤ 8 by simp only [List.length_take]; omega)
        all_goals first | sizes_le | exact fun _ h ↦ h
      intro places hplaces
      apply step_bind (step_modify ?modify)
      intro _ _
      exact step_pure (P := fun places : List Place ↦ places.length = (first :: rest).length ∧
        ∀ place ∈ places, Narrow place) (fun _ h ↦ h) ⟨by simpa using hplaces.1, hplaces.2⟩
      case modify =>
        intro s hs
        subst hs
        refine ⟨hp, rfl, rfl, rfl, rfl, rfl, fun c hc ↦ ?_⟩
        obtain ⟨hcube, rfl⟩ := Vector.getElem?_eq_some_iff.mp hgroups
        by_cases h : c = cube
        · subst h; simp
        · rw [Vector.getElem_setIfInBounds_ne hc (Ne.symm h)]; simp [h]
  all_goals first | exact fun _ h ↦ h | (simp only [groupCost, List.length_cons]; sizes_le)

/-- The value of a constant is the constant. -/
theorem value_constant (c : E) : costs (Val.constant c).value 0 fun v ↦ v = c :=
  build_quiet fun _ _ _ run ↦ by cases run; exact ⟨rfl, rfl, rfl, by simp [Val.assigned, Val.constant]⟩

/-- The bits of the exponent of a constant power are constants. -/
theorem exponentBits_constant (c : E) (exponent start stop : Nat) :
    Costs (exponentBits (Val.constant c) exponent start stop) 0 := by
  unfold exponentBits
  refine costs_le (Counted.bind (k := 0) (value_constant c) fun v hv ↦ ?_) (by sizes_le)
  subst hv
  rw [ite_eq_left rfl]
  exact costs_le (costs_bind (val_value_costs _) fun _ ↦ costs_bind (guard_costs _) fun _ ↦ costs_pure _)
    (by sizes_le)

/-- Each element that a check accepts has the fact `Q` when all the checks accept. -/
theorem step_allM {σ α : Type} {Pre : σ → Prop} {p : α → StateT σ Build Bool} {Q : α → Prop}
    (h : ∀ b, Step Pre Pre (p b) 0 fun r ↦ r = true → Q b) :
    ∀ run : List α, Step Pre Pre (run.allM p) 0 fun r ↦ r = true → ∀ b ∈ run, Q b
  | [] => by rw [List.allM_nil]; exact step_pure (fun _ h ↦ h) fun _ _ h ↦ by cases h
  | b :: run => by
    rw [List.allM_cons]
    refine step_le (step_bind (h b) fun x hx ↦ (?_ : Step Pre Pre _ 0 fun r ↦ r = true → ∀ c ∈ b :: run, Q c))
      (by sizes_le) fun _ h ↦ h
    cases x
    · exact step_pure (fun _ h ↦ h) fun h ↦ by cases h
    · exact step_le (step_allM h run) (Sizes.le_refl _) fun r hr hrt c hc ↦
        (List.mem_cons.mp hc).elim (fun e ↦ e ▸ hx rfl) fun hc ↦ hr hrt c hc

theorem extends_trans {cube d e : Nat} {p q r : Placements} (hpq : Extends cube d p q) (hqr : Extends cube e q r) :
    Extends cube (d + e) p r := by
  obtain ⟨k₁, a₁, c₁, s₁, u₁, g₁⟩ := hpq
  obtain ⟨k₂, a₂, c₂, s₂, u₂, g₂⟩ := hqr
  refine ⟨k₂.trans k₁, a₂.trans a₁, c₂.trans c₁, s₂.trans s₁, u₂.trans u₁, fun c hc ↦ ?_⟩
  have := g₁ c hc; have := g₂ c hc
  split <;> simp_all <;> omega

theorem extends_refl (cube d : Nat) (p : Placements) : Extends cube d p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ by omega⟩

theorem splitBy_map {α β : Type} [BEq β] (f : α → β) (l : List α) :
    (l.splitBy fun a b ↦ f a == f b).map (·.map f) = (l.map f).splitBy (· == ·) := by
  have loop : ∀ (as : List α) (b : α) (r : List α) (acc : List (List α)),
      (List.splitBy.loop (fun a b ↦ f a == f b) as b r acc).map (·.map f) =
        List.splitBy.loop (· == ·) (as.map f) (f b) (r.map f) (acc.map (·.map f)) := by
    intro as
    induction as with
    | nil => intro b r acc; simp [List.splitBy.loop, List.map_reverse]
    | cons a as ih =>
      intro b r acc
      simp only [List.splitBy.loop, List.map_cons]
      cases f b == f a
      · simpa [List.map_reverse] using ih a [] ((b :: r).reverse :: acc)
      · simpa using ih a (b :: r) acc
  cases l with
  | nil => rfl
  | cons a l => simpa [List.splitBy] using loop l a [] []

/-- The sizes of the places of the blocks `blocks`. -/
def placeCost (blocks : List Block) : Sizes := ⟨1300 * blockRuns blocks + 90 * blocks.length, 0, 0⟩

/-- A `mapM` over runs of blocks whose body adds a group at most, with the sizes `c + w` for each block. -/
theorem step_mapM_grow {F : List Block → StateT Placements Build (List Place)} (Pre : Nat → Placements → Prop)
    (c w : Nat) : ∀ runs : List (List Block), (∀ run ∈ runs, ∀ d, Step (Pre d) (Pre (d + 1)) (F run)
      ⟨c + w * run.length, 0, 0⟩ fun places ↦ places.length = run.length ∧ ∀ place ∈ places, Narrow place) →
      ∀ d, Step (Pre d) (Pre (d + runs.length)) (runs.mapM F)
        ⟨c * runs.length + w * (runs.map List.length).sum, 0, 0⟩
        fun places ↦ places.map List.length = runs.map List.length ∧ ∀ place ∈ places.flatten, Narrow place
  | [], _, d => by
    rw [List.mapM_nil]; exact step_le (step_pure (fun _ h ↦ h) (by simp)) (by sizes_le) fun _ h ↦ h
  | run :: runs, hF, d => by
    rw [List.mapM_cons]
    refine step_le (step_bind (hF run (by simp) d) fun places hplaces ↦ step_post (step_bind
      (step_mapM_grow Pre c w runs (fun r hr ↦ hF r (by simp [hr])) (d + 1)) fun rest hrest ↦
      step_pure (P := fun all : List (List Place) ↦ all.map List.length = (run :: runs).map List.length ∧
        ∀ place ∈ all.flatten, Narrow place) (fun _ h ↦ h) ?_) fun s hs ↦ by simpa [Nat.add_assoc, Nat.add_comm 1]
        using hs) (by simp only [List.length_cons, List.map_cons, List.sum_cons]; sizes_le) fun _ h ↦ h
    simp only [List.map_cons, List.flatten_cons, List.mem_append, hplaces.1, hrest.1, true_and]
    rintro place (h | h)
    exacts [hplaces.2 place h, hrest.2 place h]

theorem place_costs (cube : Nat) (blocks : List Block) (top : Nat) (p : Placements) (hp : PlacesBounded p)
    (hblocks : blocks.length ≤ 256) (htop : top ≤ 32) :
    costs ((Placements.place cube blocks top).run p) (placeCost blocks)
      fun r ↦ PlacesBounded r.2 ∧ Extends cube (blockRuns blocks) p r.2 ∧ r.1.length = blocks.length ∧
        ∀ place ∈ r.1, Narrow place := by
  let Pre := fun (d : Nat) (q : Placements) ↦ PlacesBounded q ∧ Extends cube d p q
  suffices h : Step (Pre 0) (Pre (blockRuns blocks)) (Placements.place cube blocks top) (placeCost blocks)
      fun places ↦ places.length = blocks.length ∧ ∀ place ∈ places, Narrow place from
    Counted.mono (h p ⟨hp, extends_refl cube 0 p⟩) (Sizes.le_refl _) fun r hr ↦ ⟨hr.1.1, hr.1.2, hr.2⟩
  unfold Placements.place
  have hruns : (blocks.splitBy fun a b ↦ a.kappa == b.kappa).length = blockRuns blocks := by
    rw [blockRuns, runs, ← splitBy_map, List.length_map]
  have hsum : ((blocks.splitBy fun a b ↦ a.kappa == b.kappa).map List.length).sum = blocks.length := by
    rw [← List.length_flatten, List.flatten_splitBy]
  have hshort : ∀ run ∈ blocks.splitBy (fun a b ↦ a.kappa == b.kappa), run.length ≤ 256 := fun run hrun ↦
    Nat.le_trans (List.sublist_flatten_of_mem hrun).length_le (by rw [List.flatten_splitBy]; exact hblocks)
  apply step_le
  case h =>
    apply step_bind (step_mapM_grow Pre 1300 90 _ ?body 0)
    case body =>
      intro run hrun d
      refine step_le (step_bind (k := groupCost run.length) (step_allM (fun b ↦ step_le (step_bind
        (step_lift (val_value_costs _)) fun v _ ↦ step_pure (P := fun r : Bool ↦ r = true → ∃ c, b.power = .constant c)
          (fun _ h ↦ h) fun h ↦ ⟨v, of_decide_eq_true h⟩) (by sizes_le) fun _ h ↦ h) run) fun c hc ↦ ?_)
        (by simp only [groupCost]; sizes_le) fun _ h ↦ h
      by_cases hct : c = true
      · rw [ite_eq_left hct]
        refine step_post (step_le (step_mapM (n := 0) (Q := Narrow) run fun block hb ↦ ?_) (by sizes_le)
          fun _ h ↦ h) fun s hs ↦ ⟨hs.1, extends_trans hs.2 (extends_refl cube 1 s)⟩
        obtain ⟨v, hv⟩ := hc hct block hb
        rw [hv]
        exact step_le (step_bind (step_lift (exponentBits_constant _ _ _ _)) fun _ _ ↦
          step_pure (P := Narrow) (fun _ h ↦ h) trivial) (by sizes_le) fun _ h ↦ h
      · rw [ite_eq_right hct]
        exact fun s hs ↦ Counted.mono (group_costs cube run top s hs.1 (hshort run hrun) htop) (Sizes.le_refl _)
          fun r hr ↦ ⟨⟨hr.1, extends_trans hs.2 hr.2.1⟩, hr.2.2⟩
    intro places hplaces
    refine step_pure (P := fun places : List Place ↦ places.length = blocks.length ∧ ∀ place ∈ places, Narrow place)
      (fun s hs ↦ by rw [Nat.zero_add, hruns] at hs; exact hs) ⟨?_, hplaces.2⟩
    rw [List.length_flatten, hplaces.1, hsum]
  all_goals first | exact fun _ h ↦ h | (simp only [placeCost, hruns, hsum]; sizes_le)

/-- The placements `q` keep the kappas, the sides and the cached selectors of `p` and the count of its columns, and
have at most `d` more groups in the stack. -/
def Slotted (d : Nat) (p q : Placements) : Prop :=
  PlacesBounded q ∧ q.kappas = p.kappas ∧ q.sides = p.sides ∧ q.pushed = p.pushed ∧
    q.columns.length = p.columns.length ∧
    ∀ c (h : c < 3), q.groups[c].length ≤ p.groups[c].length + if c = 0 then d else 0

/-- The place of a column set to a narrow place keeps the bounds of the placements. -/
theorem set_column {p : Placements} {column : Nat} {place : Place} (hp : PlacesBounded p) (hplace : Narrow place) :
    PlacesBounded { p with columns := p.columns.set column (some place) } := by
  refine ⟨hp.1, hp.2.1, fun x hx ↦ ?_, hp.2.2.2⟩
  obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact hp.2.2.1 x (List.mem_filterMap.mpr ⟨y, hy, hxy⟩)
  · cases hxy; exact hplace

theorem step_set_column {d : Nat} {p : Placements} {column : Nat} {place : Place} (hplace : Narrow place) :
    Step (Slotted d p) (Slotted d p)
      (modify fun q ↦ { q with columns := q.columns.set column (some place) } : StateT Placements Build PUnit) 0
      fun _ ↦ True :=
  step_modify fun _ ⟨hq, k, s, u, c, g⟩ ↦ ⟨set_column hq hplace, k, s, u, by simp [c], g⟩

theorem placeSlots_costs (slots : List (Nat × Block)) (qkeccak : Block) (width top : Nat) (p : Placements)
    (hp : PlacesBounded p) (hwidth : width ≤ 8) (htop : top ≤ 32) :
    costs ((Placements.placeSlots slots qkeccak width top).run p) (groupCost 1) fun r ↦ Slotted 1 p r.2 := by
  suffices h : Step (Slotted 0 p) (Slotted 1 p) (Placements.placeSlots slots qkeccak width top) (groupCost 1)
      fun _ ↦ True from
    Counted.mono (h p ⟨hp, rfl, rfl, rfl, rfl, fun _ _ ↦ by omega⟩) (Sizes.le_refl _) fun r hr ↦ hr.1
  have weaken : ∀ q, Slotted 0 p q → Slotted 1 p q := fun q ⟨hq, k, s, u, c, g⟩ ↦
    ⟨hq, k, s, u, c, fun c hc ↦ Nat.le_trans (g c hc) (by split <;> omega)⟩
  unfold Placements.placeSlots
  apply step_le
  case h =>
    apply step_bind (k := groupCost 1) (step_allM (Q := fun x : Nat × Block ↦ ∃ c, x.2.power = .constant c)
      (fun ⟨_, block⟩ ↦ step_le (step_bind (step_lift (val_value_costs _)) fun v _ ↦
        step_pure (P := fun r : Bool ↦ r = true → ∃ c, block.power = .constant c) (fun _ h ↦ h)
          fun h ↦ ⟨v, of_decide_eq_true h⟩) (by sizes_le) fun _ h ↦ h) _)
    intro c hc
    have grouped : Step (Slotted 0 p) (Slotted 1 p) (Placements.group 0 [qkeccak] top) (groupCost 1)
        fun _ ↦ True := fun q ⟨hq, k, sd, u, c, g⟩ ↦
      Counted.mono (group_costs 0 [qkeccak] top q hq (by simp) htop) (Sizes.le_refl _)
        fun r ⟨hr, ⟨k', _, c', s', u', g'⟩, _⟩ ↦ ⟨⟨hr, k'.trans k, s'.trans sd, u'.trans u, by rw [c', c],
          fun i hi ↦ by
            have := g i hi; have := g' i hi; by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] at * <;> omega⟩,
          trivial⟩
    by_cases hct : c = true
    · rw [ite_eq_left hct]
      refine step_le (P := fun _ ↦ True) (step_bind (step_forIn (Pre := Slotted 0 p) (n := 0) (k := slots.length)
        slots _ (Nat.le_refl _) fun x hx _ ↦ ?_) fun _ _ ↦ step_pure (P := fun _ ↦ True) (fun s hs ↦ weaken s hs)
          trivial) (by simp only [groupCost]; sizes_le) fun _ h ↦ h
      obtain ⟨column, block⟩ := x
      obtain ⟨v, hv⟩ := hc hct _ hx
      dsimp only at hv ⊢
      rw [hv]
      exact step_le (step_bind (step_lift (exponentBits_constant _ _ _ _)) fun _ _ ↦
        step_bind (step_set_column (place := .fixed _ _) trivial) fun _ _ ↦
          step_pure (P := fun _ ↦ True) (fun _ h ↦ h) trivial) (by sizes_le) fun _ _ ↦ trivial
    · rw [ite_eq_right hct]
      refine step_le (n := 0 + (0 + groupCost 1)) (P := fun _ ↦ True) ?_ (by sizes_le) fun _ h ↦ h
      apply step_bind step_get; intro q hq
      apply step_bind (step_lift (option_costs _)); intro place _
      dsimp only
      refine step_le (n := groupCost 1) ?_ (Sizes.le_refl _) fun _ h ↦ h
      split
      case' h_1 =>
        apply step_le
        case' h =>
          apply step_pre (Mid := Slotted 1 p) ?loop weaken
          case' loop =>
            rw [pure_bind]
            exact step_bind (step_forIn (Pre := Slotted 1 p) (n := 0) (k := slots.length) slots _
              (Nat.le_refl _)
              fun ⟨column, block⟩ _ _ ↦ step_le (step_bind (step_lift (option_costs _)) fun slot _ ↦
                step_bind (step_set_column (place := .grouped _ block.kappa ((List.range width).map fun m ↦
                  Val.constant (if slot.testBit m then 1 else 0)) (.constant 0))
                  (by simp only [Narrow, List.length_map, List.length_range]; exact hwidth))
                fun _ _ ↦ step_pure (P := fun _ ↦ True) (fun _ h ↦ h) trivial) (by sizes_le) fun _ _ ↦ trivial)
              fun _ _ ↦ step_pure (P := fun _ ↦ True) (fun _ h ↦ h) trivial
      case' h_2 =>
        apply step_le
        case' h =>
          apply step_bind (step_discard grouped); intro _ _
          apply step_bind step_get; intro q' hq'
          rw [pure_bind]
          exact step_bind (step_forIn (Pre := Slotted 1 p) (n := 0) (k := slots.length) slots _
            (Nat.le_refl _)
            fun ⟨column, block⟩ _ _ ↦ step_le (step_bind (step_lift (option_costs _)) fun slot _ ↦
              step_bind (step_set_column (place := .grouped _ block.kappa ((List.range width).map fun m ↦
                Val.constant (if slot.testBit m then 1 else 0)) (.constant 0))
                (by simp only [Narrow, List.length_map, List.length_range]; exact hwidth))
              fun _ _ ↦ step_pure (P := fun _ ↦ True) (fun _ h ↦ h) trivial) (by sizes_le) fun _ _ ↦ trivial)
            fun _ _ ↦ step_pure (P := fun _ ↦ True) (fun _ h ↦ h) trivial
      all_goals first | exact fun _ h ↦ h | (simp only [groupCost]; sizes_le)
  all_goals first | exact fun _ h ↦ h | (simp only [groupCost]; sizes_le)

/-- The sizes of the placements of the layout `l`. -/
def placementsCost (l : LeanVM.Protocol.Verifier.Layout) : Sizes :=
  ⟨32 * (stackingSources l).eraseDups.length +
      1300 * (runs (stackedSources l) + runs (sideSources l).1 + runs (sideSources l).2 + 1) +
      90 * ((stackedSources l).length + (sideSources l).1.length + (sideSources l).2.length + 1),
    0, 0⟩

/-- The placements during their construction are bounded and have the kappas of `s`, no cached selectors, `n` columns
and at most `groups c` groups in cube `c`. -/
def Stage (s : Stacking) (n : Nat) (groups : Nat → Nat) (q : Placements) : Prop :=
  PlacesBounded q ∧ q.kappas = s.kappas ∧ q.pushed = none ∧ q.columns.length = n ∧
    ∀ c (h : c < 3), q.groups[c].length ≤ groups c

theorem stage_extends {s : Stacking} {n cube d : Nat} {groups : Nat → Nat} {q r : Placements}
    (hq : Stage s n groups q) (hr : PlacesBounded r) (h : Extends cube d q r) :
    Stage s n (fun c ↦ groups c + if c = cube then d else 0) r := by
  obtain ⟨-, k, u, c, g⟩ := hq
  obtain ⟨k', -, c', -, u', g'⟩ := h
  exact ⟨hr, k'.trans k, u'.trans u, c' ▸ c, fun i hi ↦ by
    have := g i hi; have := g' i hi; show _ ≤ groups i + _; omega⟩

theorem step_guard {σ : Type} {Pre : σ → Prop} (c : Prop) [Decidable c] :
    Step Pre Pre (guard c : StateT σ Build Unit) 0 fun _ ↦ c := by
  unfold guard
  split
  · exact step_pure (fun _ h ↦ h) ‹c›
  · intro _ _ _ _ _ _ run; simp [StateT.run_failure, Option.failure_eq_none] at run

theorem step_guard_bind {σ α : Type} {Pre Post : σ → Prop} {c : Prop} [Decidable c] {f : StateT σ Build α}
    {n : Sizes} {P : α → Prop} (h : Step Pre Post f n P) : Step Pre Post (guard c >>= fun _ ↦ f) n P :=
  step_le (step_bind (step_guard c) fun _ _ ↦ h) (by sizes_le) fun _ h ↦ h

theorem step_place {s : Stacking} {n cube top : Nat} {groups : Nat → Nat} (blocks : List Block)
    (hblocks : blocks.length ≤ 256) (htop : top ≤ 32) :
    Step (Stage s n groups) (Stage s n fun c ↦ groups c + if c = cube then blockRuns blocks else 0)
      (Placements.place cube blocks top) (placeCost blocks)
      fun places ↦ places.length = blocks.length ∧ ∀ place ∈ places, Narrow place :=
  fun q hq ↦ Counted.mono (place_costs cube blocks top q hq.1 hblocks htop) (Sizes.le_refl _)
    fun _ hr ↦ ⟨stage_extends hq hr.1 hr.2.1, hr.2.2⟩

theorem step_stage_column {s : Stacking} {n : Nat} {groups : Nat → Nat} {column : Nat} {place : Place}
    (hplace : Narrow place) :
    Step (Stage s n groups) (Stage s n groups)
      (modify fun q ↦ { q with columns := q.columns.set column (some place) } : StateT Placements Build PUnit) 0
      fun _ ↦ True :=
  step_modify fun _ ⟨hq, k, u, c, g⟩ ↦ ⟨set_column hq hplace, k, u, by simp [c], g⟩

theorem step_slots {s : Stacking} {n width top : Nat} {groups : Nat → Nat} (slots : List (Nat × Block))
    (qkeccak : Block) (hwidth : width ≤ 8) (htop : top ≤ 32) :
    Step (Stage s n groups) (Stage s n fun c ↦ groups c + if c = 0 then 1 else 0)
      (Placements.placeSlots slots qkeccak width top) (groupCost 1) fun _ ↦ True :=
  fun q hq ↦ Counted.mono (placeSlots_costs slots qkeccak width top q hq.1 hwidth htop) (Sizes.le_refl _)
    fun r ⟨hr, k, _, u, c, g⟩ ↦ ⟨⟨hr, k.trans hq.2.1, u.trans hq.2.2.1, c.trans hq.2.2.2.1, fun i hi ↦ by
      have := hq.2.2.2.2 i hi; have := g i hi; show _ ≤ groups i + _; omega⟩, trivial⟩

theorem stacked_blocks (L : List (Option Block × Nat)) :
    ((L.filterMap fun x ↦ x.1.map (x.2, ·)).partition fun x ↦ (LeanVM.Protocol.Verifier.keccakSlot x.1).isSome).2.map
                                                           Prod.snd =
      L.filterMap fun (block, column) ↦ if (LeanVM.Protocol.Verifier.keccakSlot column).isSome then none else block :=
                       by
  rw [List.partition_eq_filter_filter]
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨block, column⟩ := x
    cases block <;> cases h : (LeanVM.Protocol.Verifier.keccakSlot column).isSome <;> simp_all

theorem placements_new_costs (s : Stacking) (l : LeanVM.Protocol.Verifier.Layout) (hs : StackingShape l s)
    (hfit : PlacementsFit l) : costs (Placements.new s l) (placementsCost l) (PlacementsShape l) := by
  obtain ⟨-, hstack, hdepth, -, hkb, hkl, hklen, hcols, hruns0, hlen1, hruns1, hlen2, hruns2, -, hlen0'⟩ := hs
  have hhigh : s.stack.high ≤ 32 := by simp only [OneHot.high]; omega
  obtain ⟨hfit0, hfit1, hfit2⟩ := hfit
  let blocks := s.columns.zipIdx.filterMap fun x ↦ x.1.map (x.2, ·)
  have hstacked : (blocks.partition fun x ↦ (LeanVM.Protocol.Verifier.keccakSlot x.1).isSome).2.map Prod.snd =
      stackedBlocks s.columns := stacked_blocks s.columns.zipIdx
  have hblocks : blocks.length ≤ (columnKappaSources l.logBytecode).length := by
    rw [← hcols, ← List.length_zipIdx (l := s.columns)]; exact List.length_filterMap_le _ _
  have hlen0 : (stackedBlocks s.columns).length ≤ (columnKappaSources l.logBytecode).length := by
    rw [← hcols, ← List.length_zipIdx (l := s.columns)]; exact List.length_filterMap_le _ _
  have vec : ∀ (framework : List Place) (k : Nat),
      (#v[framework.take k, framework.drop k] : Vector (List Place) 2).toList.flatten = framework := by
    intro framework k; simp [Vector.toList]
  let Side := fun (n : Nat) (v : Vector (List Place) 2) ↦ (∀ place ∈ v.toList.flatten, Narrow place) ∧
    v.toList.flatten.length ≤ n
  have inner : Step (Stage s s.columns.length fun _ ↦ 0) (PlacementsShape l) (do
      let places ← Placements.place 0 (List.map Prod.snd (blocks.partition fun x ↦ (LeanVM.Protocol.Verifier.keccakSlot
                                                                                     x.1).isSome).2)
        s.stack.high
      for x in (blocks.partition fun x ↦ (LeanVM.Protocol.Verifier.keccakSlot x.1).isSome).2.zip places do
        modify fun placements ↦ { placements with columns := placements.columns.set x.1.1 (some x.2) }
      let qkeccak ← liftM s.columns[LeanVM.Protocol.Verifier.qkeccak]?.join
      Placements.placeSlots (blocks.partition fun x ↦ (LeanVM.Protocol.Verifier.keccakSlot x.1).isSome).1 qkeccak
        LeanVM.Protocol.Verifier.qkeccakSlotBits s.stack.high
      let side := fun (cube : Nat) (blocks : List Block) (tables : Nat) => do
        guard (tables ≤ blocks.length)
        let framework ← Placements.place cube blocks s.depth.high
        return #v[framework.take (blocks.length - tables), framework.drop (blocks.length - tables)]
      let push ← side 1 s.sides[0] l.push.length
      let count ← side 2 s.sides[1] l.count.length
      modify fun placements ↦ { placements with sides := #v[push, push, count] } : StateT Placements Build Unit)
      (placeCost (stackedBlocks s.columns) + groupCost 1 + placeCost s.sides[0] + placeCost s.sides[1])
      fun _ ↦ True := by
    rw [hstacked]
    refine step_le (n := placeCost (stackedBlocks s.columns) + ((0 : Sizes) + ((0 : Sizes) + (groupCost 1 +
      ((placeCost s.sides[0] + (0 : Sizes)) + ((placeCost s.sides[1] + (0 : Sizes)) + (0 : Sizes)))))))
      ?_ (by sizes_le) fun _ h ↦ h
    apply step_bind (step_place (cube := 0) _ (by omega) (by omega)); intro places hplaces
    apply step_bind (step_forIn_quiet _ _ fun x hx _ ↦ step_le (step_bind
      (step_stage_column (hplaces.2 _ (List.of_mem_zip hx).2)) fun _ _ ↦
      step_pure (P := fun _ ↦ True) (fun _ h ↦ h) trivial) (by sizes_le) fun _ _ ↦ trivial); intro _ _
    apply step_bind (step_lift (option_costs _)); intro qkeccak _
    apply step_bind (step_slots _ qkeccak (by decide) (by omega)); intro _ _
    dsimp only
    apply step_bind (step_guard_bind (step_bind (step_place (cube := 1) _ (by omega) (by omega))
      fun framework hframework ↦ step_pure (P := Side (sideSources l).1.length) (fun _ h ↦ h)
        ⟨by rw [vec]; exact hframework.2, by rw [vec, hframework.1]; exact hlen1⟩)); intro push hpush
    apply step_bind (step_guard_bind (step_bind (step_place (cube := 2) _ (by omega) (by omega))
      fun framework hframework ↦ step_pure (P := Side (sideSources l).2.length) (fun _ h ↦ h)
        ⟨by rw [vec]; exact hframework.2, by rw [vec, hframework.1]; exact hlen2⟩)); intro count hcount
    refine step_modify fun q ⟨⟨hb, hl, hcolumns, _⟩, hkappas, hpushed, _, hgroups⟩ ↦ ⟨⟨hb, hl, hcolumns, ?_⟩, ?_⟩
    · intro c hc place hplace
      rcases c with _ | _ | _ | c
      · exact hpush.1 place hplace
      · exact hpush.1 place hplace
      · exact hcount.1 place hplace
      · omega
    · have h0 := hgroups 0 (by omega); have h1 := hgroups 1 (by omega); have h2 := hgroups 2 (by omega)
      simp only [↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_ne_one, Nat.one_ne_zero,
        show (0 : Nat) ≠ 2 by decide, show (2 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide,
        show (2 : Nat) ≠ 1 by decide] at h0 h1 h2
      refine ⟨by rw [hkappas]; exact hklen, show q.groups[0].length ≤ _ by omega,
        show q.groups[1].length ≤ _ by omega, show q.groups[2].length ≤ _ by omega, hpush.2, hpush.2, hcount.2, ?_⟩
      intro _ _ h
      simp only [hpushed] at h
      cases h
  have start : ∀ aboveWindow, Stage s s.columns.length (fun _ ↦ 0)
      { kappas := s.kappas, aboveWindow, groups := #v[[], [], []], columns := List.replicate s.columns.length none,
        sides := #v[#v[[], []], #v[[], []], #v[[], []]], pushed := none } := by
    intro aboveWindow
    refine ⟨⟨hkb, hkl, fun place h ↦ ?_, fun c hc place h ↦ ?_⟩, rfl, rfl, List.length_replicate, fun c hc ↦ ?_⟩
    · simp [List.reduceOption] at h
    · rcases c with _ | _ | _ | c <;> simp [Vector.toList] at h
      omega
    · rcases c with _ | _ | _ | c <;> simp
      omega
  unfold Placements.new
  dsimp only
  refine costs_le (Counted.bind (costs_mapM_le (n := ⟨32, 0, 0⟩) (k := (stackingSources l).eraseDups.length)
    s.kappas.toList hklen fun x _ ↦ costs_le (costs_bind (costs_mapM_le (n := ⟨1, 0, 0⟩) (k := 32) _
      (by simp only [List.length_range]; omega) fun k _ ↦ by count_auto) fun _ ↦ costs_pure _) (by sizes_le))
    fun aboveWindow _ ↦ Counted.bind (inner _ (start _))
      fun r hr ↦ Counted.pure hr.1) ?_
  simp only [placementsCost, placeCost, groupCost]
  sizes_le


end VerifierCircuit.Count

end
