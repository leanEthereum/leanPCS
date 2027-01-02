module

public import VerifierCircuit.Proof.StackUWeight
public import VerifierCircuit.Proof.BusOffsetsRange
import Mathlib.Data.List.Forall2

/-! # The bus selectors of the placements

The selectors of the framework blocks and of the table blocks of a bus side read as the selectors of the stock side
at the whole point (`busSelectors_reads`). The pull side takes the places of the push side, and the stock pull side
equals the stock push side, since each table has as many pull as push flushes (`stockSide_pull`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement Layout BusLayout busLayout buildLayout tables)

private theorem flushes_balanced : ∀ t ∈ tables, t.flushes.push.length = t.flushes.pull.length := by
  decide +kernel

/-- The stock pull side of a layout is its push side, since each table has as many pull as push flushes. -/
theorem stockSide_pull {code : List K} {m : Nat} {rows : List Nat} {l : Layout}
    (built : buildLayout code m rows = some l) : stockSide l 1 = stockSide l 0 := by
  obtain ⟨_, _, _, _, _, _, _, length, heights, _, _, _, blocks⟩ := buildLayout_parts built
  obtain ⟨push, pull, -⟩ := busBlocks_groups l.tableLogHeights rows (by rw [heights]; simp)
  rw [← blocks] at push pull
  have same : (tables.zip l.tableLogHeights).map (fun x => (x.1.flushes.pull.length, x.2)) =
      (tables.zip l.tableLogHeights).map (fun x => (x.1.flushes.push.length, x.2)) :=
    List.map_congr_left fun x hx => by rw [flushes_balanced x.1 (List.of_mem_zip hx).1]
  simp only [stockSide, busLayout]
  rw [pull, push, same]

private theorem run_listMapM {σ α β : Type} (f : α → Build β) (l : List α) (s : σ) :
    (l.mapM (fun x => (StateT.lift (f x) : StateT σ Build β))).run s = (fun r => (r, s)) <$> l.mapM f := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.mapM_cons, StateT.run_bind, StateT.run_lift, ih]

/-- The runs of a `mapM` over a vector of steps that leave the state are the runs of the `mapM` of the steps over its
list. -/
theorem stateVector_map {σ α β : Type} {n : Nat} (f : α → Build β) (v : Vector α n) (s : σ) (b : Builder) :
    (fun r => ((r.1.1.toList, r.1.2), r.2)) <$>
        ((v.mapM (fun x => (StateT.lift (f x) : StateT σ Build β))).run s).run b =
      (fun r => ((r.1, s), r.2)) <$> (v.toList.mapM f).run b := by
  have eq : Vector.toList <$> v.mapM (fun x => (StateT.lift (f x) : StateT σ Build β)) =
      v.toList.mapM (fun x => StateT.lift (f x)) := by
    rw [← show Array.toList <$> (Vector.toArray <$> v.mapM (fun x => (StateT.lift (f x) : StateT σ Build β))) =
      v.toList.mapM (fun x => StateT.lift (f x)) by rw [Vector.toArray_mapM, Array.toList_mapM]; rfl,
      Functor.map_map]
    rfl
  have := congrArg (fun m => (m.run s).run b) eq
  simpa only [StateT.run_map, run_listMapM, Functor.map_map] using this

/-- A run of a `mapM` over a vector of steps that leave the state is a run of the `mapM` of the steps over its list. -/
theorem stateVector_run {σ α β : Type} {n : Nat} {f : α → Build β} (v : Vector α n) (s : σ) {b t : Builder}
    {out : Vector β n × σ}
    (run : ((v.mapM (fun x => (StateT.lift (f x) : StateT σ Build β))).run s).run b = some (out, t)) :
    (v.toList.mapM f).run b = some (out.1.toList, t) ∧ out.2 = s := by
  have map := stateVector_map f v s b
  rw [run] at map
  cases e : (v.toList.mapM f).run b with
  | none => rw [e] at map; cases map
  | some r =>
    rw [e] at map
    simp only [Functor.map, Option.map, Option.some.injEq, Prod.mk.injEq] at map
    obtain ⟨⟨first, second⟩, third⟩ := map
    exact ⟨by rw [first, third], second⟩

/-- A `mapM` over a vector of steps that leave the state reads as the `mapM` of the steps over its list. -/
private theorem Reads.stateVector {σ α β : Type} {n : Nat} {w : Word → UInt64} {f : α → Build β}
    {P : List β → Prop} (v : Vector α n) (s : σ) (h : Reads w (v.toList.mapM f) P) :
    Reads w ((v.mapM (fun x => (StateT.lift (f x) : StateT σ Build β))).run s) (fun r => r.2 = s ∧ P r.1.toList) :=
  ⟨fun run raw => let list := stateVector_run v s run; let ⟨hs, hp⟩ := h.read list.1 raw; ⟨hs, list.2, hp⟩⟩

/-- A `mapM` of lifted steps is the lift of their `mapM`. -/
theorem listMapM_lift {σ α β : Type} (f : α → Build β) (l : List α) :
    l.mapM (fun x => (StateT.lift (f x) : StateT σ Build β)) = StateT.lift (l.mapM f) := by
  apply StateT.ext
  intro s
  rw [run_listMapM, StateT.run_lift, map_eq_pure_bind]

/-- The selectors of one part of a side read as the selectors of the stock placements of that part. -/
private theorem part_values {w : Word → UInt64} {value : Source → Nat} {groups : List Group} {places : List Place}
    {shared : At} {xs : List E} (sharedReads : AtReads w value groups places shared xs) :
    ∀ {part : List Place} {values : List Val} {stock : List Placement},
      List.Forall₂ (fun place v => AtReads w value groups places shared xs → ∀ p : Placement,
        PlaceReads w value groups place p → place ∈ places → 2 ^ p.variableCount ∣ p.index →
          eval w v = p.eqAbove xs) part values →
      List.Forall₂ (PlaceReads w value groups) part stock → (∀ place ∈ part, place ∈ places) →
      (∀ p ∈ stock, 2 ^ p.variableCount ∣ p.index) → values.map (eval w) = stock.map (·.eqAbove xs)
  | _, _, _, .nil, .nil, _, _ => rfl
  | _, _, _, .cons hv rest, .cons hp rest', member, aligned => by
    rw [List.map_cons, List.map_cons, hv sharedReads _ hp (member _ List.mem_cons_self)
      (aligned _ List.mem_cons_self), part_values sharedReads rest rest'
        (fun q hq => member q (List.mem_cons_of_mem _ hq)) (fun q hq => aligned q (List.mem_cons_of_mem _ hq))]

/-- The selectors of a side whose places are the places of its cube read as the selectors of the stock side. -/
private theorem side_values {w : Word → UInt64} {value : Source → Nat} {groups : List Group} {shared : At}
    {xs : List E} {parts : Vector (List Place) 2} {out : Vector (List Val) 2} {framework : List Nat}
    {blocks : List LeanVM.Protocol.Verifier.BusBlock}
    (sharedReads : AtReads w value groups parts.toList.flatten shared xs)
    (weights : List.Forall₂ (List.Forall₂ (fun place v => AtReads w value groups parts.toList.flatten shared xs →
      ∀ p : Placement, PlaceReads w value groups place p → place ∈ parts.toList.flatten →
        2 ^ p.variableCount ∣ p.index → eval w v = p.eqAbove xs)) parts.toList out.toList)
    (frameworkReads : List.Forall₂ (PlaceReads w value groups) parts[0] (busLayout framework blocks).framework)
    (tablesReads : List.Forall₂ (PlaceReads w value groups) parts[1] (busLayout framework blocks).tables) :
    out[0].map (eval w) = (busLayout framework blocks).framework.map (·.eqAbove xs) ∧
      out[1].map (eval w) = (busLayout framework blocks).tables.map (·.eqAbove xs) := by
  have member : ∀ (c : Fin 2), ∀ place ∈ parts[c], place ∈ parts.toList.flatten := fun c place h =>
    List.mem_flatten.mpr ⟨parts[c], by simp, h⟩
  exact ⟨part_values sharedReads (forall₂_vector weights 0) frameworkReads (member 0)
      fun p hp => (busLayout_aligned framework blocks p (List.mem_append_left _ hp)).1,
    part_values sharedReads (forall₂_vector weights 1) tablesReads (member 1)
      fun p hp => (busLayout_aligned framework blocks p (List.mem_append_right _ hp)).1⟩

/-- The selectors of side `side` from the places, where the condition `c` of keeping them holds only on the push
side. -/
private theorem selectors_value (w : Word → UInt64) (base : BaseWords w) (P : Placements) (l : Layout) {side : Nat}
    (hside : side < 3) (point : List Val) (c : Prop) [Decidable c] (push : c → side = 0) :
    Reads w ((do
      let cube ← liftM [1, 1, 2][side]?
      let shared ← liftM (P.atCube cube point)
      let sides ← liftM P.sides[side]?
      let selectors ← Vector.mapM (fun x => List.mapM (fun x => liftM (P.weight x shared)) x) sides
      if c then do
        set { P with pushed := some (point, selectors) }
        pure selectors
      else pure selectors : StateT Placements Build (Vector (List Val) 2)).run P)
      (fun r => ∀ value, PlacementsReads w value P l → r.1[0].map (eval w) =
          (stockSide l (if side = 2 then 2 else 0)).framework.map (·.eqAbove (point.map (eval w))) ∧
        r.1[1].map (eval w) = (stockSide l (if side = 2 then 2 else 0)).tables.map (·.eqAbove (point.map (eval w))) ∧
        PlacementsReads w value r.2 l ∧ r.2 = { P with pushed := r.2.pushed }) := by
  simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift, bind_assoc, pure_bind]
  let xs := point.map (eval w)
  let Weights := fun (cube : Nat) (shared : At) (sides : Vector (List Place) 2) (out : Vector (List Val) 2) =>
    List.Forall₂ (List.Forall₂ (fun place v => ∀ value l, PlacementsReads w value P l →
      AtReads w value (P.groups[cube]?.getD []) (cubePlaces P cube) shared xs →
        ∀ p : Placement, PlaceReads w value (P.groups[cube]?.getD []) place p → place ∈ cubePlaces P cube →
          2 ^ p.variableCount ∣ p.index → eval w v = p.eqAbove xs)) sides.toList out.toList
  have key : ∀ value, PlacementsReads w value P l → ∀ cube shared sides out, Weights cube shared sides out →
      P.sides[side]? = some sides → AtReads w value (P.groups[cube]?.getD []) (cubePlaces P cube) shared xs →
        [1, 1, 2][side]? = some cube →
          out[0].map (eval w) = (stockSide l (if side = 2 then 2 else 0)).framework.map (·.eqAbove xs) ∧
            out[1].map (eval w) = (stockSide l (if side = 2 then 2 else 0)).tables.map (·.eqAbove xs) := by
    intro value reads cube shared sides out weights sidesFound sharedReads cubeFound
    have weights := weights.imp fun _ _ h => h.imp fun _ _ g => g value l reads sharedReads
    match side, hside with
    | 0, _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at cubeFound
      subst cubeFound
      simp only [Vector.getElem?_eq_getElem (show 0 < 3 by decide), Option.some.injEq] at sidesFound
      subst sidesFound
      have places : cubePlaces P 1 = P.sides[0].toList.flatten := by simp [cubePlaces, reads.pull]
      simp only [places, show P.groups[1]?.getD [] = P.groups[1] by simp] at weights sharedReads
      exact side_values sharedReads (weights.imp fun _ _ h => h.imp fun _ _ g _ => g) reads.push.1 reads.push.2
    | 1, _ =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at cubeFound
      subst cubeFound
      simp only [Vector.getElem?_eq_getElem (show 1 < 3 by decide), Option.some.injEq, reads.pull] at sidesFound
      subst sidesFound
      have places : cubePlaces P 1 = P.sides[0].toList.flatten := by simp [cubePlaces, reads.pull]
      simp only [places, show P.groups[1]?.getD [] = P.groups[1] by simp] at weights sharedReads
      exact side_values sharedReads (weights.imp fun _ _ h => h.imp fun _ _ g _ => g) reads.push.1 reads.push.2
    | 2, _ =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at cubeFound
      subst cubeFound
      simp only [Vector.getElem?_eq_getElem (show 2 < 3 by decide), Option.some.injEq] at sidesFound
      subst sidesFound
      have places : cubePlaces P 2 = P.sides[2].toList.flatten := by simp [cubePlaces]
      simp only [places, show P.groups[2]?.getD [] = P.groups[2] by simp] at weights sharedReads
      exact side_values sharedReads (weights.imp fun _ _ h => h.imp fun _ _ g _ => g) reads.count.1 reads.count.2
  refine (Reads.option w [1, 1, 2][side]?).bind (fun cube => ?_) (Q := fun cube r => [1, 1, 2][side]? = some cube →
    _) fun cube r found k => k found
  refine (atCube_value w base P cube point).bind (fun shared => ?_) (Q := fun shared r =>
    (∀ value l, PlacementsReads w value P l → AtReads w value (P.groups[cube]?.getD []) (cubePlaces P cube) shared xs) →
      _) fun shared r h k => k h
  refine (Reads.option w P.sides[side]?).bind (fun sides => ?_) (Q := fun sides r => P.sides[side]? = some sides → _)
    fun sides r found k => k found
  simp only [listMapM_lift]
  refine (Reads.stateVector sides P (Reads.forall₂ sides.toList fun part _ => Reads.forall₂ part fun place _ =>
      weight_value w base P (P.groups[cube]?.getD []) (cubePlaces P cube) shared xs place)).bind
    (fun r => ?_) (Q := fun r r' => r.2 = P → Weights cube shared sides r.1 → _) fun r r' ⟨same, weights⟩ k =>
      k same weights
  split
  · rename_i pushing
    obtain rfl := push pushing
    refine Reads.pure w _ fun same weights sidesFound sharedReads cubeFound value reads => ?_
    obtain ⟨framework, tables⟩ :=
      key value reads cube shared sides r.1 weights sidesFound (sharedReads value l reads) cubeFound
    exact ⟨framework, tables, ⟨reads.kappas, reads.above, reads.aboveLength, reads.columns, reads.push, reads.pull,
      reads.count, fun pt sels e => by cases e; exact ⟨framework, tables⟩⟩, rfl⟩
  · refine Reads.pure w _ fun same weights sidesFound sharedReads cubeFound value reads => ?_
    obtain ⟨framework, tables⟩ :=
      key value reads cube shared sides r.1 weights sidesFound (sharedReads value l reads) cubeFound
    simp only [same]
    exact ⟨framework, tables, reads, trivial⟩

/-- The selectors of side `side` (push, pull, count) read as the selectors of the stock push side for the push and the
pull sides, and of the stock count side for the count side, at the whole point, where the placements read as the stock
placements of `l`. The placements after them read so again and differ only in the selectors that they keep. -/
theorem busSelectors_value (w : Word → UInt64) (base : BaseWords w) (P : Placements) (l : Layout) {side : Nat}
    (hside : side < 3) (point : List Val) :
    Reads w ((Placements.busSelectors side point).run P) (fun r => ∀ value, PlacementsReads w value P l →
      r.1[0].map (eval w) = (stockSide l (if side = 2 then 2 else 0)).framework.map (·.eqAbove (point.map (eval w))) ∧
      r.1[1].map (eval w) = (stockSide l (if side = 2 then 2 else 0)).tables.map (·.eqAbove (point.map (eval w))) ∧
      PlacementsReads w value r.2 l ∧ r.2 = { P with pushed := r.2.pushed }) := by
  unfold Placements.busSelectors
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · rename_i pushedAt selectors found
    split
    · rename_i same
      obtain ⟨rfl, rfl⟩ := same
      refine Reads.pure w _ fun value reads => ?_
      obtain ⟨framework, tables⟩ := reads.pushed _ _ found
      exact ⟨framework, tables, reads, rfl⟩
    · exact selectors_value w base P l hside point _ fun h => h.1
  · exact selectors_value w base P l hside point _ fun h => h.1

/-- The selectors of side `side` read as the selectors of the stock side `side` of a stock layout, in the form of the
bus sides. -/
theorem busSelectors_stock (w : Word → UInt64) (base : BaseWords w) {code : List K} {m : Nat} {rows : List Nat}
    {l : Layout} (built : buildLayout code m rows = some l) (P : Placements) {side : Nat} (hside : side < 3)
    (point : List Val) :
    Reads w ((Placements.busSelectors side point).run P) (fun r => (∃ value, PlacementsReads w value P l) →
      r.1[0].map (eval w) = (stockSide l side).framework.map (·.eqAbove (point.map (eval w))) ∧
      r.1[1].map (eval w) = (stockSide l side).tables.map (·.eqAbove (point.map (eval w))) ∧
      ∃ value, PlacementsReads w value r.2 l) := by
  refine (busSelectors_value w base P l hside point).imp fun r h ⟨value, reads⟩ => ?_
  obtain ⟨framework, tables, next, -⟩ := h value reads
  have stock : stockSide l (if side = 2 then 2 else 0) = stockSide l side := by
    match side, hside with
    | 0, _ => rfl
    | 1, _ => exact (stockSide_pull built).symm
    | 2, _ => rfl
  rw [stock] at framework tables
  exact ⟨framework, tables, value, next⟩

end VerifierCircuit.Proof
