module

public import VerifierCircuit.Proof.StackUWeightReplay
public import VerifierCircuit.Proof.StackUBus
public import VerifierCircuit.Proof.StackUPlace
public import VerifierCircuit.Proof.BusSidesUForward
import Batteries.Control.Lemmas

/-! # The allocation of the bus selectors

The recording of the bus selectors at a bounded point extends an allocated builder and keeps the selectors and the
placements bounded (`busSelectors_partial`). Where its lookups succeed (`SelectorsFit`), it runs
(`busSelectors_replay`). With the reading of the selectors (`busSelectors_stock`), this gives the selectors that the bus
sides take (`selectorReads`, `selectorReplay`, `selectorRecords`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout buildLayout)

private theorem PartialReplay.stateVector {σ α β : Type} {n : Nat} {s : Builder} {f : α → Build β}
    {P : List β → Builder → Prop} (v : Vector α n) (state : σ) (h : PartialReplay s (v.toList.mapM f) P) :
    PartialReplay s ((v.mapM (fun x => (StateT.lift (f x) : StateT σ Build β))).run state)
      (fun r b => r.2 = state ∧ P r.1.toList b) :=
  ⟨fun run => let list := stateVector_run v state run; let ⟨hb, e, hp⟩ := h.run list.1; ⟨hb, e, list.2, hp⟩⟩

private theorem Replay.stateVector {σ α β : Type} {n : Nat} {s : Builder} {f : α → Build β}
    {P : List β → Builder → Prop} (v : Vector α n) (state : σ) (h : Replay s (v.toList.mapM f) P) :
    Replay s ((v.mapM (fun x => (StateT.lift (f x) : StateT σ Build β))).run state)
      (fun r b => r.2 = state ∧ P r.1.toList b) := by
  obtain ⟨ys, t, run, ht, e, p⟩ := h
  have map := stateVector_map f v state s
  rw [run] at map
  cases found : ((v.mapM (fun x => (StateT.lift (f x) : StateT σ Build β))).run state).run s with
  | none => rw [found] at map; cases map
  | some r =>
    obtain ⟨list, same⟩ := stateVector_run v state found
    rw [run] at list
    cases list
    exact ⟨r.1, r.2, found, ht, e, same, p⟩

/-- The lookups of the bus selectors succeed at a point of `n` coordinates. The push and the pull sides take cube 1 and
the count side cube 2, and each place of a side fits in its cube. The push and the pull sides have four framework
blocks and the count side none, and the selectors that the placements keep have four framework selectors. -/
structure SelectorsFit (P : Placements) (n : Nat) : Prop where
  push : CubeFits P 1 n
  count : CubeFits P 2 n
  places : ∀ side sides, P.sides[side]? = some sides → ∀ part ∈ sides.toList, ∀ place ∈ part,
    PlaceFits P (if side = 2 then 2 else 1) n place
  framework : ∀ side sides, P.sides[side]? = some sides → sides[0].length = if side = 2 then 0 else 4
  pushed : ∀ point selectors, P.pushed = some (point, selectors) → selectors[0].length = 4

/-- The selectors of side `side` from the places, where the condition `c` of keeping them holds only on the push
side. -/
private theorem selectors_partial {s : Builder} (hs : Allocated s) {P : Placements} (hP : PlacementsBound P s)
    (side : Nat) {point : List Val} (hp : ListBound point s) (c : Prop) [Decidable c] :
    PartialReplay s ((do
      let cube ← liftM [1, 1, 2][side]?
      let shared ← liftM (P.atCube cube point)
      let sides ← liftM P.sides[side]?
      let selectors ← Vector.mapM (fun x => List.mapM (fun x => liftM (P.weight x shared)) x) sides
      if c then do
        set { P with pushed := some (point, selectors) }
        pure selectors
      else pure selectors : StateT Placements Build (Vector (List Val) 2)).run P)
      (fun r b => ListBound r.1[0] b ∧ ListBound r.1[1] b ∧ PlacementsBound r.2 b) := by
  simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift, bind_assoc, pure_bind]
  refine (option_partial hs _).next fun cube b hb sb _ => ?_
  refine (atCube_partial hb (hP.grow sb) cube (listBound_grow hp sb)).next fun shared c hc bc hshared => ?_
  refine (option_partial hc _).next fun sides d hd cd sidesFound => ?_
  simp only [listMapM_lift]
  refine (PartialReplay.stateVector sides P (PartialReplay.listMap sides.toList hd (P := ListBound)
    (fun h e => h.lift e) fun part mpart e he de => PartialReplay.listMap part he (P := ValBound)
      (fun h e => h.lift e) fun place mplace f hf ef => weight_partial hf (hP.grow (by omega))
        ((hP.sides _ (Vector.mem_toList_iff.mpr (Vector.mem_of_getElem? sidesFound)) part mpart place mplace).grow
          (by omega)) (hshared.grow (by omega)))).next fun r e he de ⟨same, hr⟩ => ?_
  have bound (k : Fin 2) : ListBound r.1[k] e := hr _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))
  have grown := hP.grow (show s.values.size ≤ e.values.size by omega)
  split
  · exact (Replay.pure he ⟨bound 0, bound 1, ⟨grown.kappas, grown.above, grown.groups, grown.columns, grown.sides,
      fun pt sels e => by cases e; exact ⟨listBound_grow hp (by omega), fun l m => hr l m⟩⟩⟩).partial
  · exact (Replay.pure he ⟨bound 0, bound 1, same ▸ grown⟩).partial

/-- The recording of the bus selectors at a bounded point keeps the selectors and the placements bounded. -/
theorem busSelectors_partial {s : Builder} (hs : Allocated s) {P : Placements} (hP : PlacementsBound P s)
    (side : Nat) {point : List Val} (hp : ListBound point s) :
    PartialReplay s ((Placements.busSelectors side point).run P)
      (fun r b => ListBound r.1[0] b ∧ ListBound r.1[1] b ∧ PlacementsBound r.2 b) := by
  unfold Placements.busSelectors
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · rename_i pushedAt selectors found
    split
    · have bounds := (hP.pushed _ _ found).2
      exact (Replay.pure hs ⟨bounds _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _)),
        bounds _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _)), hP⟩).partial
    · exact selectors_partial hs hP side hp _
  · exact selectors_partial hs hP side hp _

/-- The selectors of side `side` from fitting places run, where the condition `c` of keeping them holds only on the push
side. -/
private theorem selectors_replay {s : Builder} (hs : Allocated s) {P : Placements} (hP : PlacementsBound P s)
    {point : List Val} (fit : SelectorsFit P point.length) {side : Nat} (hside : side < 3) (hp : ListBound point s)
    (c : Prop) [Decidable c] (push : c → side = 0) :
    Replay s ((do
      let cube ← liftM [1, 1, 2][side]?
      let shared ← liftM (P.atCube cube point)
      let sides ← liftM P.sides[side]?
      let selectors ← Vector.mapM (fun x => List.mapM (fun x => liftM (P.weight x shared)) x) sides
      if c then do
        set { P with pushed := some (point, selectors) }
        pure selectors
      else pure selectors : StateT Placements Build (Vector (List Val) 2)).run P)
      (fun r b => ListBound r.1[0] b ∧ ListBound r.1[1] b ∧ r.1[0].length = (if side = 2 then 0 else 4) ∧
        PlacementsBound r.2 b ∧ SelectorsFit r.2 point.length) := by
  simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift, bind_assoc, pure_bind]
  have cubeFound : [1, 1, 2][side]? = some (if side = 2 then 2 else 1) := by
    match side, hside with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  have cubeFits : CubeFits P (if side = 2 then 2 else 1) point.length := by
    split
    · exact fit.count
    · exact fit.push
  refine (option_replay hs cubeFound (P := fun cube _ => cube = if side = 2 then 2 else 1) rfl).next
    fun cube b hb sb e => ?_
  subst cube
  refine (atCube_replay hb (hP.grow sb) cubeFits (listBound_grow hp sb)).next
    fun shared c hc bc ⟨hshared, sharedFits⟩ => ?_
  refine (option_replay hc (show P.sides[side]? = some (P.sides[side]'hside) by simp [hside])
    (P := fun x _ => P.sides[side]? = some x) (by simp [hside])).next fun sides d hd cd sidesFound => ?_
  simp only [listMapM_lift]
  refine (Replay.stateVector sides P (Replay.forall₂ _ (fun part out => out.length = part.length) ListBound
    (fun h g => listBound_grow h g) _ hd fun part mpart e he de => ?_)).next fun r e he de ⟨same, rel, hr⟩ => ?_
  · refine (Replay.forall₂ _ (fun _ _ => True) ValBound (fun h g => valBound_grow h g) part he
      fun place mplace f hf ef => ?_).imp fun _ _ _ _ ⟨rel, h⟩ => ⟨rel.length_eq.symm, h⟩
    have hplace := hP.sides _ (Vector.mem_toList_iff.mpr (Vector.mem_of_getElem? sidesFound)) part mpart place mplace
    exact (weight_replay hf (hP.grow (by omega)) (hplace.grow (by omega))
      (fit.places side sides sidesFound part mpart place mplace) (hshared.grow (by omega)) sharedFits).imp
        fun _ _ _ _ h => ⟨trivial, h⟩
  have bound (k : Fin 2) : ListBound r.1[k] e := hr _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))
  have count : r.1[0].length = if side = 2 then 0 else 4 :=
    (forall₂_vector rel 0).trans (fit.framework side sides sidesFound)
  have grown := hP.grow (show s.values.size ≤ e.values.size by omega)
  split
  · rename_i pushing
    exact Replay.pure he ⟨bound 0, bound 1, count, ⟨grown.kappas, grown.above, grown.groups, grown.columns,
      grown.sides, fun pt sels e => by cases e; exact ⟨listBound_grow hp (by omega), fun l m => hr l m⟩⟩,
      ⟨⟨fit.push.1, fit.push.2, fit.push.3⟩, ⟨fit.count.1, fit.count.2, fit.count.3⟩, fit.places, fit.framework,
        fun pt sels e => by
        cases e
        simpa [push pushing] using count⟩⟩
  · exact Replay.pure he ⟨bound 0, bound 1, count, same ▸ grown, same ▸ fit⟩

/-- The recording of the bus selectors at a bounded point of `n` coordinates runs where its lookups succeed. It keeps
the selectors and the placements bounded, gives four framework selectors on the push and the pull sides and none on
the count side, and the lookups of the next placements succeed again. -/
theorem busSelectors_replay {s : Builder} (hs : Allocated s) {P : Placements} (hP : PlacementsBound P s) {n : Nat}
    (fit : SelectorsFit P n) {side : Nat} (hside : side < 3) {point : List Val} (hp : ListBound point s)
    (length : point.length = n) :
    Replay s ((Placements.busSelectors side point).run P) (fun r b => ListBound r.1[0] b ∧ ListBound r.1[1] b ∧
      r.1[0].length = (if side = 2 then 0 else 4) ∧ PlacementsBound r.2 b ∧ SelectorsFit r.2 n) := by
  subst length
  unfold Placements.busSelectors
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · rename_i pushedAt selectors found
    split
    · rename_i cached
      have bounds := (hP.pushed _ _ found).2
      exact Replay.pure hs ⟨bounds _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _)),
        bounds _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _)), by simpa [cached.1] using fit.pushed _ _ found,
        hP, fit⟩
    · exact selectors_replay hs hP fit hside hp _ fun h => h.1
  · exact selectors_replay hs hP fit hside hp _ fun h => h.1

/-- The bus selectors of bounded placements read as the selectors of the stock sides of `lc` where the placements read
as those of `lc`. -/
theorem selectorReads {code : List K} {m : Nat} {rows : List Nat} (lc : Layout)
    (built : buildLayout code m rows = some lc) :
    SelectorReads PlacementsBound (fun w P => ∃ value, PlacementsReads w value P lc) lc where
  checked side point hside hs hP hp :=
    checked_ofPartial (busSelectors_partial hs hP side hp) fun w base => busSelectors_stock w base built _ hside point
  grow := PlacementsBound.grow

/-- The bus selectors of bounded placements whose lookups succeed at points of `n` coordinates run. -/
theorem selectorReplay (n : Nat) : SelectorReplay (fun P s => PlacementsBound P s ∧ SelectorsFit P n) n where
  run _ _ hside hs hinv hp length := busSelectors_replay hs hinv.1 hinv.2 hside hp length
  grow h g := ⟨h.1.grow g, h.2⟩

/-- The bus selectors of bounded placements whose lookups succeed at points of `n` coordinates record. -/
theorem selectorRecords (n : Nat) : SelectorRecords (fun P s => PlacementsBound P s ∧ SelectorsFit P n) n :=
  (selectorReplay n).records

end VerifierCircuit.Proof
