module

public import VerifierCircuit.Proof.FinishUTopologySizes
public import VerifierCircuit.Proof.FinishUTopology
import Batteries.Control.Lemmas

/-! # Topology of the gadgets that read the placements

Two runs give like placements: the same places, groups and windows, and kappas that agree up to the values of their
one-hots. The weight of a block, the weight above a column, the weights of claims on the stack and the committed
columns read no kappa, so like placements give the same programs. What the places of a cube share at a point reads the
one-hots of the kappas only through their least values and entries (`atCube_topology`), and so do the bus selectors
(`busSelectors_topology`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

attribute [local instance] lexOrd

theorem weight_erase (p : Placements) : (Erase.placements p).weight = p.weight := rfl
theorem above_erase (p : Placements) : (Erase.placements p).above = p.above := rfl
theorem onStack_erase (p : Placements) : (Erase.placements p).onStack = p.onStack := rfl
theorem commits_erase (p : Placements) : (Erase.placements p).commits = p.commits := rfl

/-- Like placements give the same weight program. -/
theorem weight_like {p p' : Placements} (h : PlacementsLike p p') : p.weight = p'.weight := by
  rw [← weight_erase p, h.2, weight_erase]
/-- Like placements give the same program for the weight above a column. -/
theorem above_like {p p' : Placements} (h : PlacementsLike p p') : p.above = p'.above := by
  rw [← above_erase p, h.2, above_erase]
/-- Like placements give the same program for the weights of claims on the stack. -/
theorem onStack_like {p p' : Placements} (h : PlacementsLike p p') : p.onStack = p'.onStack := by
  rw [← onStack_erase p, h.2, onStack_erase]
/-- Like placements commit the same columns. -/
theorem commits_like {p p' : Placements} (h : PlacementsLike p p') : p.commits = p'.commits := by
  rw [← commits_erase p, h.2, commits_erase]

/-- The eq weight of a block records a topology that the hints do not change. -/
theorem stackedWeight_topology (bits point x : List Val) : FixedBuild (stackedWeight bits point x) :=
  (Mirrors.guard _).bindEq fun _ => Mirrors.foldEq _ _ fun _ _ =>
    (add_topology _ _).bindEq fun _ => (add_topology _ _).bindEq fun _ => (add_topology _ _).bindEq fun _ =>
      mul_topology _ _

/-- A map over a vector of steps with fixed topologies has a fixed topology. -/
theorem vector_fixed {α β : Type} {n : Nat} {f : α → Build β} (xs : Vector α n) (step : ∀ a, FixedBuild (f a)) :
    FixedBuild (xs.mapM f) := by
  have h := Mirrors.vector (R := Eq) (S := Eq) (f := f) (g := f) (fun x y e => by subst y; exact step x) (xs := xs)
    (ys := xs) (by rw [List.forall₂_eq_eq_eq])
  exact ⟨fun top run => by
    obtain ⟨a, b, e, s, eq⟩ := h.run top run
    exact ⟨a, b, e, s, Vector.toList_inj.mp (by simpa only [List.forall₂_eq_eq_eq] using eq)⟩⟩

local macro "fixed_build" : tactic => `(tactic|
  repeat first | exact .pure rfl | apply add_topology | apply mul_topology | apply select_topology |
    apply fixed_option | apply stackedWeight_topology | apply mux_topology | apply Mirrors.guard |
    apply Mirrors.mapListEq | apply Mirrors.foldEq | apply Mirrors.forInEq | apply vector_fixed |
    apply Mirrors.bindEq | intro x | split)

/-- The weight of a block records a topology that the hints do not change. -/
theorem weight_topology (p : Placements) (place : Place) (shared : At) : FixedBuild (p.weight place shared) := by
  unfold Placements.weight masked
  fixed_build

/-- The weight above a column records a topology that the hints do not change. -/
theorem above_topology (p : Placements) (column : Nat) (shared : At) : FixedBuild (p.above column shared) :=
  (fixed_option _).bindEq fun _ => weight_topology _ _ _

/-- The weights of the claims on the stack record a topology that the hints do not change. -/
theorem onStack_topology (p : Placements) (claims : List ColumnClaim) (shared : At) :
    FixedBuild (p.onStack claims shared) := by
  unfold Placements.onStack
  fixed_build

theorem kappa_parts {a b : Kappa} (h : Erase.kappa a = Erase.kappa b) :
    Erase.oneHot a.oneHot = Erase.oneHot b.oneHot ∧ a.mask = b.mask ∧ a.step = b.step := by
  obtain ⟨o, m, s⟩ := a
  obtain ⟨o', m', s'⟩ := b
  simpa [Erase.kappa] using h

/-- What the places of a cube share at a point records the same cells and values from like placements. -/
theorem atCube_topology {p p' : Placements} (h : PlacementsLike p p') (cube : Nat) (point : List Val) :
    SameRuns (p.atCube cube point) (p'.atCube cube point) Eq := by
  have field {α : Type} (f : Placements → α) (hf : ∀ q, f (Erase.placements q) = f q) : f p' = f p := by
    rw [← hf p', ← h.2, hf]
  unfold Placements.atCube
  rw [field Placements.groups fun _ => rfl, field Placements.aboveWindow fun _ => rfl,
    field Placements.columns fun _ => rfl, field Placements.sides fun _ => rfl]
  dsimp only
  apply SameRuns.bind (fixed_option _).sameRuns; rintro groups _ rfl
  apply SameRuns.bind (Mirrors.mapListEq _ fun _ => by fixed_build).sameRuns; rintro highs _ rfl
  have tail (places : List Place) : SameRuns (do
      let windows ← ((places.foldl (fun widths place => match place with
          | Place.grouped _ kappa window _ => widths.insert kappa (max (widths.getD kappa 0) window.length)
          | Place.fixed .. => widths) (∅ : Std.TreeMap Source Nat compare)).toList.mapM fun (source, width) => do
        let kappa := (← liftM p.kappas[source]?).oneHot
        let shifted ← (List.range width).mapM fun m => do
          kappa.select (← (List.range' kappa.low (kappa.high + 1 - kappa.low)).mapM fun k => liftM point[k + m]?)
        return (source, shifted))
      return (⟨point, highs, .ofList windows⟩ : At)) (do
      let windows ← ((places.foldl (fun widths place => match place with
          | Place.grouped _ kappa window _ => widths.insert kappa (max (widths.getD kappa 0) window.length)
          | Place.fixed .. => widths) (∅ : Std.TreeMap Source Nat compare)).toList.mapM fun (source, width) => do
        let kappa := (← liftM p'.kappas[source]?).oneHot
        let shifted ← (List.range width).mapM fun m => do
          kappa.select (← (List.range' kappa.low (kappa.high + 1 - kappa.low)).mapM fun k => liftM point[k + m]?)
        return (source, shifted))
      return (⟨point, highs, .ofList windows⟩ : At)) Eq := by
    apply SameRuns.bind (SameRuns.mapM (X := Eq) (Q := Eq) ?_ (List.forall₂_same.mpr fun _ _ => rfl))
    · intro windows windows' e
      rw [List.forall₂_eq_eq_eq] at e
      subst e
      exact SameRuns.pure rfl
    · rintro ⟨source, width⟩ _ rfl
      apply SameRuns.bind (SameRuns.option (h.1.getElem? source)); intro k k' hk
      dsimp only
      have ho := (kappa_parts hk).1
      simp only [OneHot.select_like ho, OneHot.low_like ho, OneHot.high_like ho]
      apply Mirrors.sameRuns
      fixed_build
  split
  · simp only [pure_bind]; apply tail
  · apply SameRuns.bind (Mirrors.mapEq _ (fixed_option _)).sameRuns; rintro places _ rfl
    apply tail

private theorem vector_pair {σ α β : Type} {S : σ → σ → Prop} {n : Nat} {f : α → StateT σ Build β}
    (xs : Vector α n) (step : ∀ a, StatePair S (f a) (f a) Eq) : StatePair S (xs.mapM f) (xs.mapM f) Eq := by
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  have list := StatePair.mapEq (X := Eq) (fun a _ e => by subst e; exact step a)
    (List.forall₂_same.mpr fun _ _ => rfl : List.Forall₂ Eq xs.toList xs.toList)
  constructor; intro x y st s t u v a b top left right
  have run (z : σ) (r : Builder) (w : Vector β n × σ) (r' : Builder) (h : ((xs.mapM f).run z).run r = some (w, r')) :
      ((xs.toList.mapM f).run z).run r = some ((w.1.toList, w.2), r') := by
    rw [← eq]; simp only [StateT.run_map, h]; rfl
  obtain ⟨top', same, st'⟩ := list.run st top (run _ _ _ _ left) (run _ _ _ _ right)
  exact ⟨top', Vector.toList_inj.mp same, st'⟩

private theorem set_pair {σ : Type} {S : σ → σ → Prop} {v v' : σ} (h : S v v') :
    StatePair S (set v : StateT σ Build PUnit) (set v') (fun _ _ => True) := by
  constructor; intro x y _; apply Mirrors.sameRuns; exact .pure ⟨trivial, h⟩

/-- The bus selectors of like placements record the same cells, return the same selectors and keep the placements
like. -/
theorem busSelectors_topology (side : Nat) (point : List Val) :
    StatePair PlacementsLike (Placements.busSelectors side point) (Placements.busSelectors side point) Eq := by
  unfold Placements.busSelectors
  apply StatePair.get.bind; intro p p' h
  have field {α : Type} (f : Placements → α) (hf : ∀ q, f (Erase.placements q) = f q) : f p' = f p := by
    rw [← hf p', ← h.2, hf]
  rw [field Placements.pushed fun _ => rfl, field Placements.sides fun _ => rfl, ← weight_like h]
  dsimp only
  have tail : StatePair PlacementsLike (do
      let c ← liftM [1, 1, 2][side]?
      let shared ← liftM (p.atCube c point)
      let blocks ← liftM p.sides[side]?
      let selectors ← Vector.mapM (fun x => List.mapM (fun x => liftM (p.weight x shared)) x) blocks
      if side = 0 ∧ p.sides[0].toList.flatten.all (fun place => match place with
          | Place.grouped .. => true
          | Place.fixed .. => false) = true then do
        set { p with pushed := some (point, selectors) }
        pure selectors
      else pure selectors) (do
      let c ← liftM [1, 1, 2][side]?
      let shared ← liftM (p'.atCube c point)
      let blocks ← liftM p.sides[side]?
      let selectors ← Vector.mapM (fun x => List.mapM (fun x => liftM (p.weight x shared)) x) blocks
      if side = 0 ∧ p.sides[0].toList.flatten.all (fun place => match place with
          | Place.grouped .. => true
          | Place.fixed .. => false) = true then do
        set { p' with sides := p.sides, pushed := some (point, selectors) }
        pure selectors
      else pure selectors) Eq := by
    apply (StatePair.lift (fixed_option _).sameRuns).bindEq; intro c
    apply (StatePair.lift (atCube_topology h c point)).bindEq; intro shared
    apply (StatePair.lift (fixed_option _).sameRuns).bindEq; intro blocks
    apply (vector_pair _ fun _ => StatePair.mapEq (X := Eq) (fun _ _ e => by
      subst e; exact StatePair.lift (weight_topology _ _ _).sameRuns) (List.forall₂_same.mpr fun _ _ => rfl)).bindEq
    intro selectors
    split
    · refine (set_pair ⟨h.1, ?_⟩).bind fun _ _ _ => .pure rfl
      have e := h.2
      simp only [Erase.placements, Placements.mk.injEq] at e
      simp only [Erase.placements, e]
    · exact .pure rfl
  split
  · split
    · exact .pure rfl
    · exact tail
  · exact tail
end VerifierCircuit.Proof
