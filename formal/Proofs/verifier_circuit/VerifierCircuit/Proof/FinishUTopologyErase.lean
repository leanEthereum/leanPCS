module

public import VerifierCircuit.Proof.ComposeTopology
public import Spec.VerifierCircuit.Universal.Counts
import Batteries.Control.Lemmas

/-! # The sizes of two runs up to their hint values

The sizes of a range hold the values of the class as natural numbers: the value of a one-hot, the index of a block, the
total of a stack. Two runs with different hints differ in these numbers and agree in each cell, so they are related by
equality after `Erase` sets the numbers to zero. A map of kappas is compared up to `Std.TreeMap.Equiv`, since two trees
with the same entries can differ in shape. The gadgets that read a one-hot only through its least value and its entries
are equal at a one-hot and at its erasure.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] lexOrd

namespace Erase

/-- A one-hot without its value. -/
def oneHot (o : OneHot) : OneHot := { o with value := 0 }

/-- A kappa without the value of its one-hot. -/
def kappa (k : Kappa) : Kappa := { k with oneHot := oneHot k.oneHot }

/-- A block without its index. -/
def block (b : Block) : Block := { b with index := 0 }

/-- A total without the total of the class. -/
def total (t : Total) : Total := { t with value := 0 }

/-- A map of kappas without the values of their one-hots. -/
def kappas (m : Std.TreeMap Source Kappa) : Std.TreeMap Source Kappa := m.map fun _ => kappa

/-- An order without its kappas. -/
def order (o : Order) : Order := { o with kappas := {} }

/-- A stacking without its kappas and the values of its one-hots and blocks. -/
def stacking (s : Stacking) : Stacking :=
  { s with stack := oneHot s.stack, lanes := oneHot s.lanes, depth := oneHot s.depth, kappas := {},
           columns := s.columns.map (Option.map block), sides := s.sides.map (List.map block) }

/-- A level of the ladder without the value of its height. -/
def level (v : Universal.Whir.Level) : Universal.Whir.Level := { v with height := oneHot v.height }

/-- A ladder without the values of its one-hots. -/
def ladder (l : Whir.Ladder) : Whir.Ladder :=
  { l with stack := oneHot l.stack, rate := oneHot l.rate, lanes := oneHot l.lanes, levels := l.levels.map level }

/-- The sizes of a class without its kappas and the values of its one-hots and blocks. -/
def counts (c : Counts) : Counts :=
  { c with memory := oneHot c.memory, heights := c.heights.map oneHot, rate := oneHot c.rate,
           stacking := stacking c.stacking, ladder := ladder c.ladder }

/-- Placements without their kappas. -/
def placements (p : Placements) : Placements := { p with kappas := {} }

end Erase

/-- Two maps of kappas with the same entries up to the values of their one-hots. -/
def KappasLike (m n : Std.TreeMap Source Kappa) : Prop := (Erase.kappas m).Equiv (Erase.kappas n)

/-- Two orders with like kappas and the same comparisons. -/
def OrderLike (a b : Order) : Prop := KappasLike a.kappas b.kappas ∧ Erase.order a = Erase.order b

/-- Two stackings that agree up to their hint values. -/
def StackingLike (a b : Stacking) : Prop := KappasLike a.kappas b.kappas ∧ Erase.stacking a = Erase.stacking b

/-- Two sizes of a class that agree up to their hint values. -/
def CountsLike (a b : Counts) : Prop := KappasLike a.stacking.kappas b.stacking.kappas ∧ Erase.counts a = Erase.counts b

/-- Two placements with like kappas that agree in each other field. -/
def PlacementsLike (a b : Placements) : Prop := KappasLike a.kappas b.kappas ∧ Erase.placements a = Erase.placements b

theorem KappasLike.getElem? {m n : Std.TreeMap Source Kappa} (h : KappasLike m n) (k : Source) :
    m[k]?.map Erase.kappa = n[k]?.map Erase.kappa := by
  have e : (Erase.kappas m)[k]? = (Erase.kappas n)[k]? := Std.TreeMap.Equiv.getElem?_eq h
  simp only [Erase.kappas, Std.TreeMap.getElem?_map] at e
  exact e

theorem KappasLike.toList {m n : Std.TreeMap Source Kappa} (h : KappasLike m n) :
    m.toList.map (fun p => (p.1, Erase.kappa p.2)) = n.toList.map (fun p => (p.1, Erase.kappa p.2)) := by
  have e : (Erase.kappas m).toList = (Erase.kappas n).toList := Std.TreeMap.Equiv.toList_eq h
  simp only [Erase.kappas, Std.TreeMap.toList_map] at e
  exact e

private theorem foldl_like {xs ys : List (Source × Kappa)}
    (h : xs.map (fun p => (p.1, Erase.kappa p.2)) = ys.map (fun p => (p.1, Erase.kappa p.2)))
    {t u : Std.TreeMap Source Kappa} (start : ∀ k : Source, t[k]?.map Erase.kappa = u[k]?.map Erase.kappa)
    (k : Source) :
    (xs.foldl (fun acc p => acc.insert p.1 p.2) t)[k]?.map Erase.kappa =
      (ys.foldl (fun acc p => acc.insert p.1 p.2) u)[k]?.map Erase.kappa := by
  induction xs generalizing ys t u with
  | nil => cases ys with
    | nil => exact start k
    | cons _ _ => simp at h
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨key, value⟩, rest⟩ := h
      apply ih rest
      intro j
      simp only [Std.TreeMap.getElem?_insert, key]
      split
      · simp [value]
      · exact start j

/-- Maps of lists that agree up to the values of the one-hots are like. -/
theorem KappasLike.ofList {xs ys : List (Source × Kappa)}
    (h : xs.map (fun p => (p.1, Erase.kappa p.2)) = ys.map (fun p => (p.1, Erase.kappa p.2))) :
    KappasLike (Std.TreeMap.ofList xs) (Std.TreeMap.ofList ys) := by
  unfold KappasLike
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro k
  simp only [Erase.kappas, Std.TreeMap.getElem?_map]
  rw [(Std.TreeMap.ofList_equiv_foldl (l := xs)).getElem?_eq, (Std.TreeMap.ofList_equiv_foldl (l := ys)).getElem?_eq]
  exact foldl_like h (fun _ => rfl) k

theorem OneHot.mask_erase (o : OneHot) : (Erase.oneHot o).mask = o.mask := rfl
theorem OneHot.select_erase (o : OneHot) (values : List Val) : (Erase.oneHot o).select values = o.select values := rfl
theorem OneHot.high_erase (o : OneHot) : (Erase.oneHot o).high = o.high := rfl

/-- Two one-hots with the same erasure have the same mask. -/
theorem OneHot.mask_like {a b : OneHot} (h : Erase.oneHot a = Erase.oneHot b) : a.mask = b.mask := by
  rw [← OneHot.mask_erase a, h, OneHot.mask_erase]

theorem OneHot.select_like {a b : OneHot} (h : Erase.oneHot a = Erase.oneHot b) (values : List Val) :
    a.select values = b.select values := by
  rw [← OneHot.select_erase a, h, OneHot.select_erase]

theorem OneHot.high_like {a b : OneHot} (h : Erase.oneHot a = Erase.oneHot b) : a.high = b.high := by
  rw [← OneHot.high_erase a, h, OneHot.high_erase]

theorem OneHot.low_like {a b : OneHot} (h : Erase.oneHot a = Erase.oneHot b) : a.low = b.low :=
  have e := congrArg OneHot.low h; e

theorem OneHot.entries_like {a b : OneHot} (h : Erase.oneHot a = Erase.oneHot b) : a.entries = b.entries :=
  have e := congrArg OneHot.entries h; e

theorem rowCount_erase (count : Val) (height : OneHot) (floor : Nat) :
    rowCount count (Erase.oneHot height) floor = rowCount count height floor := rfl

/-- `SameRuns` from two runs that keep the builder. -/
theorem SameRuns.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    SameRuns (pure a : Build α) (pure b) R := (Mirrors.pure h).sameRuns

theorem SameRuns.imp {α β : Type} {f : Build α} {g : Build β} {R S : α → β → Prop} (h : SameRuns f g R)
    (weaker : ∀ a b, R a b → S a b) : SameRuns f g S := fun top left right =>
  let ⟨t, r⟩ := h top left right
  ⟨t, weaker _ _ r⟩

theorem SameRuns.guard (p q : Prop) [Decidable p] [Decidable q] :
    SameRuns (_root_.guard p : Build Unit) (_root_.guard q) (fun _ _ => p ∧ q) := by
  intro s t u v a b top left right
  by_cases hp : p
  · by_cases hq : q
    · simp only [hp, hq, guard_true, StateT.run_pure] at left right
      cases left; cases right
      exact ⟨top, hp, hq⟩
    · simp [hq, Option.failure_eq_none] at right
  · simp [hp, Option.failure_eq_none] at left

theorem SameRuns.option {α : Type} {β : Type} {E : α → β} {o o' : Option α} (h : o.map E = o'.map E) :
    SameRuns (liftM o : Build α) (liftM o') (fun a b => E a = E b) := by
  intro s t u v a b top left right
  cases o with
  | none => cases left
  | some x => cases o' with
    | none => cases right
    | some y =>
      cases left; cases right
      exact ⟨top, by simpa using h⟩

theorem SameRuns.mapM {α β γ δ : Type} {X : α → β → Prop} {Q : γ → δ → Prop} {f : α → Build γ} {g : β → Build δ}
    (step : ∀ x y, X x y → SameRuns (f x) (g y) Q) {xs : List α} {ys : List β} (rel : List.Forall₂ X xs ys) :
    SameRuns (xs.mapM f) (ys.mapM g) (List.Forall₂ Q) := by
  induction rel with
  | nil => exact SameRuns.pure .nil
  | cons r _ ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact SameRuns.bind (step _ _ r) fun _ _ head => SameRuns.bind ih fun _ _ tail => SameRuns.pure (.cons head tail)

/-- Two lists with the same image are related pointwise by their images. -/
theorem Erase.forall₂_of_map {α β : Type} {f : α → β} :
    ∀ {xs ys : List α}, xs.map f = ys.map f → List.Forall₂ (fun a b => f a = f b) xs ys
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (Erase.forall₂_of_map h.2)

theorem Erase.map_of_forall₂ {α β : Type} {f : α → β} :
    ∀ {xs ys : List α}, List.Forall₂ (fun a b => f a = f b) xs ys → xs.map f = ys.map f
  | _, _, .nil => rfl
  | _, _, .cons h rest => by simp only [List.map_cons, h, Erase.map_of_forall₂ rest]

end VerifierCircuit.Proof
