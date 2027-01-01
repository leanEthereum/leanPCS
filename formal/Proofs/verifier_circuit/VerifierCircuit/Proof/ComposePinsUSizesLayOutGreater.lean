module

public import VerifierCircuit.Proof.ComposePinsUSizesLayOutSelect
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # The comparisons of the kappas

`Order.greater` records each comparison of two kappas once. A comparison is a selection of the mask of one kappa by the
one-hot of the other, so it is the constant 0, the constant 1 or has cells. `layOut` reads `[h before g]` of two groups
from one recorded comparison and its sum with 1, so the two are never both the constant 0.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] lexOrd

/-- A comparison is the constant 0, the constant 1 or a value with cells. -/
def Three (v : Val) : Prop := v = .constant 0 ∨ v = .constant 1 ∨ v.cells ≠ none

/-- `greater a b` as the order records it, which is the constant 0 for equal sources. -/
def recorded (O : Order) (a b : Source) : Option Val := if a = b then some (.constant 0) else O.compared[(a,b)]?

/-- The later order keeps each recorded comparison. -/
def KeepsCompared (O O' : Order) : Prop :=
  ∀ (c : Source × Source) (v : Val), O.compared[c]? = some v → O'.compared[c]? = some v

/-- An order keeps its own comparisons. -/
theorem KeepsCompared.refl (O : Order) : KeepsCompared O O := fun _ _ h => h

/-- Kept comparisons stay kept. -/
theorem KeepsCompared.trans {O O' O'' : Order} (a : KeepsCompared O O') (b : KeepsCompared O' O'') :
    KeepsCompared O O'' := fun c v h => b c v (a c v h)

/-- A later order reads each kept comparison as before. -/
theorem KeepsCompared.lookup {O O' : Order} (k : KeepsCompared O O') {a b : Source} {v : Val}
    (h : recorded O a b = some v) :
    recorded O' a b = some v := by
  unfold recorded at h ⊢
  by_cases e : a = b
  · simp_all
  · simp only [e,↓reduceIte] at h ⊢; exact k _ _ h

/-- The kappas of the order are as `layOut` reads them, and each recorded comparison is three-valued. -/
structure OrderOk (s : Builder) (O : Order) : Prop where
  kappas : ∀ (a : Source) (k : Kappa), O.kappas[a]? = some k → KappaOk s k
  compared : ∀ (c : Source × Source) (v : Val), O.compared[c]? = some v → Three v

/-- An order of `OrderOk` stays one in a larger builder. -/
theorem OrderOk.grow {s t : Builder} {O : Order} (h : OrderOk s O) (le : s.parent.size ≤ t.parent.size) :
    OrderOk t O :=
  ⟨fun a k e => (h.kappas a k e).grow le,h.compared⟩

/-- `greater` records a three-valued comparison and keeps the kappas and the other comparisons. -/
theorem greater_ok (a b : Source) {old : List Word} {s₀ s : Builder} {O : Order} (ho : OrderOk s O) :
    SSteps old s₀ s O (Order.greater a b) fun t v O' =>
      Quiet s t ∧ OrderOk t O' ∧ O'.kappas = O.kappas ∧ KeepsCompared O O' ∧ recorded O' a b = some v ∧ Three v := by
  unfold Order.greater
  by_cases ne : a = b
  · simp only [ne,↓reduceIte]
    exact SSteps.pure ⟨Quiet.refl s,ho,rfl,KeepsCompared.refl O,by simp [recorded],.inl rfl⟩
  simp only [ne,↓reduceIte]
  apply SSteps.get
  cases hn : O.compared[(a,b)]? with
  | some g => exact SSteps.pure ⟨Quiet.refl s,ho,rfl,KeepsCompared.refl O,by simp [recorded,ne,hn],ho.compared _ _ hn⟩
  | none =>
  apply SSteps.get
  refine SSteps.bind (SSteps.option (R := fun t k p => s = t ∧ O = p ∧ O.kappas[a]? = some k)
    fun k e => ⟨rfl,rfl,e⟩) fun u1 kA p1 _ ⟨e1,ep1,ea⟩ => ?_
  subst u1 p1
  obtain ⟨kappaA,maskA,stepA⟩ := kA
  dsimp only
  apply SSteps.get
  refine SSteps.bind (SSteps.option (R := fun t k p => s = t ∧ O = p ∧ O.kappas[b]? = some k)
    fun k e => ⟨rfl,rfl,e⟩) fun u2 kB p2 _ ⟨e2,ep2,eb⟩ => ?_
  subst u2 p2
  have mA := (ho.kappas a _ ea).mask
  refine SSteps.bind (SSteps.list (fun t p => s = t ∧ O = p) (Q := fun _ v => Three v)
    (fun _ h => h) ⟨rfl,rfl⟩ fun u3 k p3 _ _ ⟨e3,ep3⟩ => ?_) fun u4 below p4 _ ⟨hbelow,e4,ep4⟩ => ?_
  · subst u3 p3
    split
    · exact SSteps.option fun v e => ⟨(mA v (List.mem_of_getElem? e)).elim (.inr ∘ .inl) (.inr ∘ .inr),rfl,rfl⟩
    · exact SSteps.pure ⟨.inl rfl,rfl,rfl⟩
  subst u4 p4
  refine SSteps.bind (SSteps.late (Q := fun t x => Quiet s t ∧ Three x) (OneHot.select_quiet _ _)
    fun g t run st _ => ?_) fun u5 g p5 _ ⟨e5,q5,hg⟩ => ?_
  · obtain ⟨q,cls⟩ := select_class run st (ho.kappas b _ eb).separate fun v m =>
      (hbelow v m).imp_right fun h => h.elim .inl fun h => .inr (.inr h)
    refine ⟨q,?_⟩
    rcases cls with all | ⟨zc,_⟩
    · obtain ⟨first,mf⟩ :=
        List.exists_mem_of_ne_nil below (_root_.VerifierCircuit.Proof.Pins.Front.OneHot.select_ne_nil run)
      rw [← all first mf]
      exact hbelow first mf
    · exact zc.imp id fun h => .inr h
  subst p5
  refine SSteps.bind (SSteps.modify (Q := fun t _ p => u5 = t ∧ p = { O with compared := O.compared.insert (a,b) g })
    ⟨rfl,rfl⟩) fun u6 _ p6 _ ⟨e6,ep6⟩ => ?_
  subst u6 p6
  refine SSteps.pure ⟨q5,⟨fun a' k e => (ho.kappas a' k e).grow q5.size,fun c v e => ?_⟩,rfl,fun c v e => ?_,?_,hg⟩
  · rw [Std.TreeMap.getElem?_insert] at e
    split at e
    · cases e; exact hg
    · exact ho.compared c v e
  · rw [Std.TreeMap.getElem?_insert]
    split
    · rename_i h
      rw [← Std.TreeMap.getElem?_congr h,hn] at e; cases e
    · exact e
  · simp [recorded,ne]

end VerifierCircuit.Proof.Pins.Front
