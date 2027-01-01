module

public import VerifierCircuit.Proof.StackUPlace
public import VerifierCircuit.Proof.SizesUStack
import Batteries.Control.Lemmas

open LeanPCS

/-! # Steps and list facts for the placements of the universal circuit

The readings of the windows above (`above_checked`), the build-level steps of `Placements.new` (a pure state change, a
guard, a lifted option) and the list facts of the columns that the stack places and the slot places set.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanPCS.Spec.Verifier (Placement Layout gpow)

attribute [local instance] lexOrd

/-- The keys of `ofList` with distinct keys are looked up as in the list. -/
theorem treeMap_ofList_getElem? {β : Type} {ys : List (Source × β)} (distinct : ys.Pairwise fun a b => a.1 ≠ b.1)
    {k : Source} {v : β} : (Std.TreeMap.ofList ys compare)[k]? = some v ↔ (k, v) ∈ ys := by
  have pairwise : ys.Pairwise fun a b => ¬ compare a.1 b.1 = .eq :=
    distinct.imp fun h e => h (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
  refine ⟨fun h => ?_, Std.TreeMap.getElem?_ofList_of_mem Std.ReflCmp.compare_self pairwise⟩
  by_cases mem : k ∈ ys.map Prod.fst
  · obtain ⟨⟨k', v'⟩, hm, rfl⟩ := List.mem_map.mp mem
    rw [Std.TreeMap.getElem?_ofList_of_mem Std.ReflCmp.compare_self pairwise hm] at h
    cases h
    exact hm
  · rw [Std.TreeMap.getElem?_ofList_of_contains_eq_false (by simpa using mem)] at h
    cases h

/-- Each output of a map that reads as the image of its input. -/
private theorem forall₂_map {α β : Type} {f : α → E} {g : β → E} {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun x y => g y = f x) xs ys) : ys.map g = xs.map f := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [List.map_cons, List.map_cons, e, ih]

theorem forall₂_keys {α β γ : Type} {xs : List (α × β)} {ys : List (α × γ)}
    (h : List.Forall₂ (fun x y => y.1 = x.1) xs ys) : ys.map Prod.fst = xs.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [List.map_cons, List.map_cons, e, ih]

theorem forall₂_and {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (r : List.Forall₂ R xs ys) (q : List.Forall₂ S xs ys) : List.Forall₂ (fun x y => R x y ∧ S x y) xs ys := by
  induction r with
  | nil => exact .nil
  | cons a _ ih => cases q with | cons b rest => exact .cons ⟨a, b⟩ (ih rest)

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons r _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨x, hx, rx⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, rx⟩

/-- The window above of a kappa: `[k ≥ v]` for each `k` below `top`. -/
theorem above_checked {s : Builder} (hs : Allocated s) (kappa : Kappa) (hm : ListBound kappa.mask s)
    (top : Nat) :
    Checked s ((List.range top).mapM fun k =>
        if k < kappa.oneHot.low then pure (Val.constant 0)
        else if k ≥ kappa.oneHot.high then pure (Val.constant 1)
        else do (Val.constant 1).add (← liftM kappa.mask[k]?))
      (fun above t => above.length = top ∧ ∀ v ∈ above, ValBound v t)
      (fun w above => ∀ v, OneHotReads w kappa.oneHot v →
        kappa.mask.map (eval w) = (List.range kappa.oneHot.high).map (fun k => if k < v then 1 else 0) →
        above.map (eval w) = (List.range top).map fun k => if v ≤ k then 1 else 0) := by
  refine (Checked.mapM _ ValBound (fun w k a => ∀ v, OneHotReads w kappa.oneHot v →
      kappa.mask.map (eval w) = (List.range kappa.oneHot.high).map (fun k => if k < v then 1 else 0) →
      eval w a = if v ≤ k then 1 else 0) (fun _ _ _ h g => valBound_grow h g) _ hs ?_).imp
    (fun _ _ _ _ ⟨l, b⟩ => ⟨by simpa using l, b⟩) fun w above _ rel v reads mask => ?_
  · intro k _ t ht st
    split
    · exact Checked.pure ht (constant_bound _ t) fun w _ v reads _ => by
        have := reads.1
        simp only [eval_constant]
        split <;> first | rfl | omega
    split
    · exact Checked.pure ht (constant_bound _ t) fun w _ v reads _ => by
        have := reads.high
        simp only [eval_constant]
        split <;> first | rfl | omega
    rename_i low high
    cases e : kappa.mask[k]? with
    | none => exact ⟨fun run => by simp at run⟩
    | some m =>
      have hm' : ValBound m t := valBound_grow (hm m (List.mem_of_getElem? e)) st
      have run : (do (Val.constant 1).add (← (liftM (some m) : Build Val))) = (Val.constant 1).add m := rfl
      simp only [run]
      refine (add_checked ht (constant_bound 1 t) hm').imp (fun _ _ _ _ h => h) fun w a _ ha v reads mask => ?_
      have entry := congrArg (·[k]?) mask
      simp only [List.getElem?_map, e, Option.map_some, List.getElem?_range (by omega : k < kappa.oneHot.high)]
        at entry
      rw [ha, eval_constant, Option.some.inj entry]
      split <;> split <;> first | omega | simp [CharTwo.add_self_eq_zero]
  · exact forall₂_map (rel.imp fun {_ _} h => h v reads mask)

/-- A lifted option fails at `none` and goes on with the value at `some`. -/
theorem Checked.liftOption' {α β : Type} {s : Builder} {Q : Placements} {o : Option α}
    {g : α × Placements → Build β} {B : β → Builder → Prop} {R : (Word → UInt64) → β → Prop}
    (h : ∀ a, o = some a → Checked s (g (a, Q)) B R) :
    Checked s ((liftM o : StateT Placements Build α).run Q >>= g) B R := by
  cases o with
  | none => exact ⟨fun run => nomatch run⟩
  | some a => exact ⟨fun run => (h a rfl).check run⟩

/-- A guard of the placements, run at the build level, fails or goes on. -/
theorem Checked.guardRun {β : Type} {s : Builder} {P : Placements} {p : Prop} [Decidable p]
    {g : Unit × Placements → Build β} {B : β → Builder → Prop} {R : (Word → UInt64) → β → Prop}
    (h : p → Checked s (g ((), P)) B R) :
    Checked s ((_root_.guard p : StateT Placements Build Unit).run P >>= g) B R := by
  by_cases hp : p
  · have run : (((_root_.guard p : StateT Placements Build Unit).run P).run s) = some (((), P), s) := by
      simp only [_root_.guard, hp, ite_true]; rfl
    constructor
    intro r t he
    rw [StateT.run_bind] at he
    change (((_root_.guard p : StateT Placements Build Unit).run P).run s).bind _ = _ at he
    rw [run] at he
    exact (h hp).check he
  · have e : (_root_.guard p : StateT Placements Build Unit) = failure := by simp [_root_.guard, hp]
    refine ⟨fun run => ?_⟩
    rw [e] at run
    simp [StateT.run_failure] at run

/-- Setting columns keeps the others. -/
theorem foldlSet_other {α : Type} (xs : List (Nat × α)) (cols : List (Option α)) (c : Nat)
    (hc : c ∉ xs.map Prod.fst) : (xs.foldl (fun cols x => cols.set x.1 (some x.2)) cols)[c]? = cols[c]? := by
  induction xs generalizing cols with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hc
    rw [List.foldl_cons, ih _ hc.2, List.getElem?_set_ne (Ne.symm hc.1)]

theorem foldlSet_length {α : Type} (xs : List (Nat × α)) (cols : List (Option α)) :
    (xs.foldl (fun cols x => cols.set x.1 (some x.2)) cols).length = cols.length := by
  induction xs generalizing cols with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, List.length_set]

/-- Setting columns with distinct indices sets each. -/
theorem foldlSet_mem {α : Type} (xs : List (Nat × α)) (cols : List (Option α)) (nodup : (xs.map Prod.fst).Nodup)
    (x : Nat × α) (hx : x ∈ xs) (lt : x.1 < cols.length) :
    (xs.foldl (fun cols x => cols.set x.1 (some x.2)) cols)[x.1]? = some (some x.2) := by
  induction xs generalizing cols with
  | nil => cases hx
  | cons y xs ih =>
    simp only [List.map_cons, List.nodup_cons] at nodup
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [foldlSet_other _ _ _ nodup.1, List.getElem?_set_self lt]
    · exact ih _ nodup.2 hx (by rw [List.length_set]; exact lt)

/-- A relation of each output with the image of its input. -/
theorem forall₂_zip_map {α β γ : Type} {R : β → γ → Prop} (f : α → γ) {xs : List α} {ys : List β}
    (h : List.Forall₂ R ys (xs.map f)) : ∀ p ∈ xs.zip ys, R p.2 (f p.1) := by
  induction xs generalizing ys with
  | nil => intro p hp; cases hp
  | cons x xs ih =>
    cases h with
    | cons r rest =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact r
      · exact ih rest p hp

/-- The committed columns of a list of optional blocks, with their indices. -/
theorem committed_mem {β : Type} (l : List (Option β)) (c : Nat) (b : β) :
    (c, b) ∈ l.zipIdx.filterMap (fun x => Option.map (fun b => (x.2, b)) x.1) ↔ l[c]? = some (some b) := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨o, i⟩, hm, e⟩
    cases o with
    | none => cases e
    | some b' =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact List.mem_zipIdx_iff_getElem?.mp hm
  · intro h
    exact ⟨(some b, c), List.mem_zipIdx_iff_getElem?.mpr h, rfl⟩

private theorem filterMap_map_sublist {α β γ : Type} (f : α → Option β) (g : β → γ) (h : α → γ)
    (same : ∀ x y, f x = some y → g y = h x) (l : List α) : ((l.filterMap f).map g).Sublist (l.map h) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons x l ih =>
    rw [List.filterMap_cons, List.map_cons]
    cases e : f x with
    | none => exact ih.cons _
    | some y =>
      rw [List.map_cons, same x y e]
      exact ih.cons_cons _

/-- The committed columns are distinct. -/
theorem committed_nodup {β : Type} (l : List (Option β)) :
    ((l.zipIdx.filterMap (fun x => Option.map (fun b => (x.2, b)) x.1)).map Prod.fst).Nodup := by
  refine (filterMap_map_sublist _ Prod.fst Prod.snd (fun x y e => ?_) _).nodup ?_
  · obtain ⟨o, i⟩ := x
    cases o <;> simp at e
    obtain ⟨rfl, -⟩ := e
    rfl
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'

/-- Columns set to bounded places keep the placements bounded. -/
theorem PlacementsBound.setColumns {P : Placements} {s : Builder} (h : PlacementsBound P s) (xs : List (Nat × Place))
    (hx : ∀ x ∈ xs, PlaceBound x.2 s) :
    PlacementsBound { P with columns := xs.foldl (fun cols x => cols.set x.1 (some x.2)) P.columns } s := by
  induction xs generalizing P with
  | nil => exact h
  | cons x xs ih =>
    exact ih (h.setColumn x.1 (hx x List.mem_cons_self)) fun y hy => hx y (List.mem_cons_of_mem _ hy)

/-- Two indices of a list with distinct entries that hold the same entry are equal. -/
theorem nodup_getElem?_inj {α : Type} {l : List α} (nodup : l.Nodup) {i j : Nat} {a : α} (hi : l[i]? = some a)
    (hj : l[j]? = some a) : i = j := by
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  exact (nodup.getElem_inj_iff (hi := li) (hj := lj)).mp (ei.trans ej.symm)

/-- The framework and the table placements of a stock bus layout have one entry for each framework size and each
block. -/
theorem busLayout_lengths (framework : List Nat) (blocks : List Spec.Verifier.BusBlock) :
    (Spec.Verifier.busLayout framework blocks).framework.length = framework.length ∧
      (Spec.Verifier.busLayout framework blocks).tables.length = blocks.length := by
  obtain ⟨fw, whole, -⟩ := busLayout_closed framework blocks
  have := congrArg List.length whole
  simp only [List.length_append, List.length_map, List.length_range] at this
  exact ⟨fw, by omega⟩

/-- A reading of the kappas and the windows above depends on these only. -/
theorem KappasRead.frame {w : Word → UInt64} {value : Source → Nat} {P Q : Placements} (h : KappasRead w value P)
    (frame : SameFrame P Q) : KappasRead w value Q := by
  obtain ⟨kappas, above, -, -⟩ := frame
  exact ⟨fun k x e => h.1 k x (kappas ▸ e), fun k x e => h.2 k x (above ▸ e)⟩

/-- A first build step that keeps the builder gives the reading of the rest at its value. -/
theorem Checked.runPure {α β : Type} {s : Builder} {f : Build α} {g : α → Build β} {B : β → Builder → Prop}
    {R : (Word → UInt64) → β → Prop} {a : α} (run : f.run s = some (a, s)) (h : Checked s (g a) B R) :
    Checked s (f >>= g) B R := by
  constructor
  intro r t he
  rw [StateT.run_bind] at he
  change (f.run s).bind _ = _ at he
  rw [run] at he
  exact h.check he

/-- The loop of the stack places sets one column for each place. -/
theorem setColumns_run (xs : List ((Nat × Block) × Place)) (P : Placements) (s : Builder) :
    ((forIn xs PUnit.unit fun x _ => do
        modify fun (placements : Placements) =>
          { placements with columns := placements.columns.set x.1.1 (some x.2) }
        pure (ForInStep.yield PUnit.unit) : StateT Placements Build PUnit).run P).run s =
      some (((), { P with columns := xs.foldl (fun columns x => columns.set x.1.1 (some x.2)) P.columns }), s) := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact ih _

end VerifierCircuit.Proof
