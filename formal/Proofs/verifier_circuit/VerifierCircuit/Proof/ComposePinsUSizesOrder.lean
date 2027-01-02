module

public import VerifierCircuit.Proof.ComposePinsUSizesOneHot
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # Pins of the order of the kappas

`Order.new` takes the one-hots of the sizes as kappas, with their masks and steps. The comparisons of two kappas and
the blocks that `Order.layOut` lays end to end are selections, products and sums of these. So the order, the
comparisons, the powers of the blocks and the totals have marked cells where the one-hots of the sizes have them.
The kappas of the order keep their least value below their value.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] lexOrd

/-- A value of a map of a list is a value of the list. -/
theorem ofList_mem {β : Type} {ys : List (Source × β)} {k : Source} {v : β}
    (e : (Std.TreeMap.ofList ys compare)[k]? = some v) : ∃ a, (a,v) ∈ ys := by
  rw [Std.TreeMap.ofList_eq_insertMany_empty,Std.TreeMap.getElem?_insertMany_list] at e
  simp only [Std.TreeMap.getElem?_emptyc,Option.or_none,List.findSomeRev?_eq_findSome?_reverse] at e
  obtain ⟨⟨k',v'⟩,m,hv⟩ := List.exists_of_findSome?_eq_some e
  split at hv
  · cases hv; exact ⟨k',List.mem_reverse.mp m⟩
  · cases hv

/-- The kappas and the comparisons of an order have marked cells. -/
def OrderMarked (n : Nat) (s : Builder) (order : Order) : Prop :=
  (∀ (a : Source) (k : Kappa), order.kappas[a]? = some k →
    Marks (Late n) s k.oneHot.entries ∧ Marks (Late n) s k.mask ∧ Marked (Late n) s k.step) ∧
    ∀ (c : Source × Source) (v : Val), order.compared[c]? = some v → Marked (Late n) s v

/-- Marks of an order stay in a larger builder. -/
theorem OrderMarked.grow {n : Nat} {s t : Builder} {order : Order} (h : OrderMarked n s order)
    (le : s.parent.size ≤ t.parent.size) : OrderMarked n t order :=
  ⟨fun a k e => let ⟨he,hm,hs⟩ := h.1 a k e; ⟨he.grow le,hm.grow le,hs.grow le⟩,fun c v e => (h.2 c v e).grow le⟩

/-- The order of the one-hots of the sizes has marked kappas, each with its least value below its value. -/
theorem order_new_steps {old : List Word} {s₀ s : Builder} {memory : OneHot} {heights : List OneHot}
    (sources : Std.TreeSet Source compare)
    (hm : memory.low ≤ memory.value ∧ Marks (Late s₀.parent.size) s memory.entries)
    (hh : ∀ o ∈ heights, o.low ≤ o.value ∧ Marks (Late s₀.parent.size) s o.entries) :
    BSteps old s₀ s (Order.new memory heights sources) fun t order =>
      OrderMarked s₀.parent.size t order ∧
        ∀ (a : Source) (k : Kappa), order.kappas[a]? = some k → k.oneHot.low ≤ k.oneHot.value := by
  have M := late_mark s₀.parent.size
  unfold Order.new
  dsimp only
  refine BSteps.bind (BSteps.list (R := fun t (p : Source × Kappa) =>
      (Marks (Late s₀.parent.size) t p.2.oneHot.entries ∧
      Marks (Late s₀.parent.size) t p.2.mask ∧ Marked (Late s₀.parent.size) t p.2.step) ∧
      p.2.oneHot.low ≤ p.2.oneHot.value) (fun le h => ⟨let ⟨he,hm,hs⟩ := h.1; ⟨he.grow le,hm.grow le,hs.grow le⟩,h.2⟩)
    fun u src _ le => ?_) fun t kappas _ hk => BSteps.pure ⟨⟨fun a k e => ?_,fun c v e => by simp at e⟩,fun a k e => ?_⟩
  rotate_left
  · obtain ⟨a',m⟩ := ofList_mem e
    exact (hk _ m).1
  · obtain ⟨a',m⟩ := ofList_mem e
    exact (hk _ m).2
  obtain ⟨source,offset⟩ := src
  dsimp only
  refine BSteps.bind (R := fun t (o : OneHot) => o.low ≤ o.value ∧ Marks (Late s₀.parent.size) t o.entries) ?_
    fun u1 o le1 ⟨lv,ho⟩ => ?_
  · split
    · exact (oneHot_steps _ _ _).mono fun _ _ h => ⟨h.1,h.2.2.1⟩
    split
    · exact BSteps.bind (BSteps.pure (R := fun _ (x : OneHot) => x = memory) rfl) fun _ _ le' e => BSteps.pure (by
        subst e; exact ⟨Nat.add_le_add_right hm.1 _,hm.2.grow (Nat.le_trans le le')⟩)
    · refine BSteps.bind (R := fun t (o : OneHot) => o.low ≤ o.value ∧ Marks (Late s₀.parent.size) t o.entries)
        (fun x t run r => ?_) fun u' o le' ho => BSteps.pure ⟨Nat.add_le_add_right ho.1 _,ho.2⟩
      obtain ⟨e,rfl⟩ := option_run run
      have ho := hh x (List.mem_of_getElem? e)
      exact ⟨r,Nat.le_refl _,ho.1,ho.2.grow le⟩
  refine BSteps.bind (BSteps.lateQ (OneHot.mask_quiet _) (OneHot.mask_marked M ho)) fun u2 mask le2 ⟨_,hmask⟩ => ?_
  refine BSteps.bind (BSteps.lateQ (R := fun t v => Marked (Late s₀.parent.size) t v)
    (by unfold Universal.power; exact OneHot.select_quiet _ _)
    (by
      unfold Universal.power
      exact OneHot.select_marked M (ho.grow le2) fun v m => by
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp m; exact Marked.constant _))
    fun u3 step le3 ⟨_,hstep⟩ => ?_
  exact BSteps.pure ⟨⟨ho.grow (Nat.le_trans le2 le3),hmask.grow le3,hstep⟩,lv⟩

section
variable {old : List Word} {s₀ : Builder}

/-- A comparison of two kappas of a marked order is marked, and so is the order after it. -/
private theorem greater_steps (a b : Source) {s : Builder} {order : Order} (ho : OrderMarked s₀.parent.size s order) :
    SSteps old s₀ s order (Order.greater a b) fun t v order' =>
      Marked (Late s₀.parent.size) t v ∧ OrderMarked s₀.parent.size t order' ∧ order'.kappas = order.kappas := by
  have M := late_mark s₀.parent.size
  unfold Order.greater
  split
  · exact SSteps.pure ⟨Marked.constant 0,ho,rfl⟩
  apply SSteps.get
  split
  next g e => exact SSteps.pure ⟨ho.2 _ _ e,ho,rfl⟩
  apply SSteps.get
  refine SSteps.bind (SSteps.option (R := fun _ k p => p = order ∧ order.kappas[a]? = some k)
    fun k e => ⟨rfl,e⟩) fun u1 kA p1 le1 ⟨e1,ea⟩ => ?_
  subst p1
  obtain ⟨kappaA,maskA,stepA⟩ := kA
  dsimp only
  apply SSteps.get
  refine SSteps.bind (SSteps.option (R := fun _ k p => p = order ∧ order.kappas[b]? = some k)
    fun k e => ⟨rfl,e⟩) fun u2 kB p2 le2 ⟨e2,eb⟩ => ?_
  subst p2
  have mA := (ho.1 a _ ea).2.1
  refine SSteps.bind (SSteps.list (fun _ p => p = order) (Q := fun t v => Marked (Late s₀.parent.size) t v)
    (fun le h => h.grow le) rfl fun u3 k p3 _ le3 e3 => ?_) fun u4 below p4 le4 ⟨hbelow,e4⟩ => ?_
  · subst p3
    split
    · exact SSteps.option fun v e => ⟨(mA v (List.mem_of_getElem? e)).grow (by omega),rfl⟩
    · exact SSteps.pure ⟨Marked.constant 0,rfl⟩
  subst p4
  refine SSteps.bind (SSteps.late (OneHot.select_quiet _ _)
    (OneHot.select_marked M ((ho.1 b _ eb).1.grow (by omega)) hbelow)) fun u5 g p5 le5 ⟨e5,hg⟩ => ?_
  subst p5
  refine SSteps.bind (SSteps.modify (Q := fun _ _ p => p = { order with compared := order.compared.insert (a,b) g })
    rfl) fun u6 _ p6 le6 e6 => ?_
  subst p6
  have ho' := ho.grow (show s.parent.size ≤ u6.parent.size by omega)
  refine SSteps.pure ⟨hg.grow le6,⟨ho'.1,fun c v e => ?_⟩,rfl⟩
  rw [Std.TreeMap.getElem?_insert] at e
  split at e
  · cases e; exact hg.grow le6
  · exact ho'.2 c v e

/-- The blocks that `layOut` lays end to end from a marked order have marked powers, and so has their total. The order
keeps its kappas. -/
theorem layOut_steps (kappas : List Source) {s : Builder} {order : Order} (ho : OrderMarked s₀.parent.size s order) :
    SSteps old s₀ s order (Order.layOut kappas) fun t r order' =>
      (∀ b ∈ r.1, Marked (Late s₀.parent.size) t b.power) ∧ Marked (Late s₀.parent.size) t r.2.power ∧
        OrderMarked s₀.parent.size t order' ∧ order'.kappas = order.kappas := by
  have M := late_mark s₀.parent.size
  unfold Order.layOut
  apply SSteps.get
  dsimp only
  refine SSteps.bind (SSteps.option (R := fun _ _ p => p = order) fun _ _ => rfl) fun u1 sizes p1 le1 e1 => ?_
  subst p1
  refine SSteps.bind (SSteps.option (R := fun _ _ p => p = order) fun _ _ => rfl) fun u2 groups p2 le2 e2 => ?_
  subst p2
  have table {u : Builder} {p : Order} (kappa : Source) (le : s.parent.size ≤ u.parent.size) :
      SSteps old s₀ u p (liftM order.kappas[kappa]? : StateT Order Build Kappa) fun t k p' =>
        p' = p ∧ Marks (Late s₀.parent.size) t k.oneHot.entries ∧ Marked (Late s₀.parent.size) t k.step :=
    SSteps.option fun k e => ⟨rfl,(ho.1 kappa k e).1.grow le,(ho.1 kappa k e).2.2.grow le⟩
  refine SSteps.bind (SSteps.list (fun _ p => p = order) (Q := fun t v => Marked (Late s₀.parent.size) t v)
    (fun le h => h.grow le) rfl fun u3 ⟨kappa,count⟩ p3 _ le3 e3 => ?_) fun u4 spans p4 le4 ⟨hspans,e4⟩ => ?_
  · subst p3
    dsimp only
    refine SSteps.bind (table kappa (by omega)) fun u5 k p5 le5 ⟨e5,hk,_⟩ => ?_
    subst p5
    exact BSteps.mono (SSteps.late (by unfold Universal.power; exact OneHot.select_quiet _ _) (by
      unfold Universal.power
      exact OneHot.select_marked M hk fun v m => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; exact Marked.constant _))
        fun _ _ h => ⟨h.2,h.1⟩
  subst p4
  refine SSteps.bind (SSteps.loop (R := fun t (powers : Array Val) p => Marks (Late s₀.parent.size) t powers.toList ∧
      OrderMarked s₀.parent.size t p ∧ p.kappas = order.kappas) ⟨fun _ m => by simp at m,ho.grow (by omega),rfl⟩
    fun u5 x powers p5 _ le5 ⟨hps,h5,e5⟩ => ?_) fun u6 powers p6 le6 ⟨hps,h6,e6⟩ => ?_
  · obtain ⟨⟨kappa,count⟩,g⟩ := x
    dsimp only
    refine SSteps.bind (SSteps.fold (R := fun t (start : Val) p => Marked (Late s₀.parent.size) t start ∧
        OrderMarked s₀.parent.size t p ∧ p.kappas = order.kappas) ⟨Marked.constant 1,h5,e5⟩
      fun u7 start y p7 my le7 ⟨hst,h7,e7⟩ => ?_) fun u8 start p8 le8 ⟨hst,h8,e8⟩ => ?_
    · obtain ⟨⟨⟨other,_⟩,span⟩,h⟩ := y
      have hspan : Marked (Late s₀.parent.size) u7 span :=
        (hspans span (List.of_mem_zip (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp my).1)).2).grow (by omega)
      have tail {u : Builder} {p : Order} (before : Val) (hb : Marked (Late s₀.parent.size) u before)
          (hp : OrderMarked s₀.parent.size u p) (ep : p.kappas = order.kappas) (le : u7.parent.size ≤ u.parent.size) :
          SSteps old s₀ u p (do
            let m ← liftM (mux before span (Val.constant 1))
            liftM (start.mul m) : StateT Order Build Val) fun t start p =>
              Marked (Late s₀.parent.size) t start ∧ OrderMarked s₀.parent.size t p ∧ p.kappas = order.kappas :=
        SSteps.bind (SSteps.late (mux_quiet _ _ _) (mux_marked M hb (hspan.grow le) (Marked.constant 1)))
          fun u9 m p9 le9 ⟨e9,hm⟩ => by
            subst p9
            exact SSteps.lift (BSteps.mono (BSteps.lateQ (Val.mul_quiet _ _) (Ends.mul M (hst.grow (by omega)) hm))
              fun _ _ h => ⟨h.2,hp.grow (by have := h.1.size; omega),ep⟩)
      dsimp only
      split
      · refine SSteps.bind (greater_steps kappa other h7) fun u9 v p9 le9 ⟨hv,h9,e9⟩ => ?_
        refine SSteps.bind (SSteps.late (Val.add_quiet _ _) (Ends.add M (Marked.constant 1) hv))
          fun u10 before p10 le10 ⟨e10,hb⟩ => ?_
        subst p10
        exact tail before hb (h9.grow le10) (e9.trans e7) (by omega)
      · exact SSteps.bind (greater_steps other kappa h7) fun u9 v p9 le9 ⟨hv,h9,e9⟩ =>
          tail v hv h9 (e9.trans e7) (by omega)
    refine SSteps.bind (table kappa (by omega)) fun u9 k p9 le9 ⟨e9,_,hstep⟩ => ?_
    subst p9
    refine SSteps.bind (SSteps.range (R := fun t (q : Array Val × Val) p => Marks (Late s₀.parent.size) t q.1.toList ∧
        Marked (Late s₀.parent.size) t q.2 ∧ OrderMarked s₀.parent.size t p ∧ p.kappas = order.kappas) _
      ⟨hps.grow (by omega),hst.grow le9,h8.grow le9,e8⟩ fun u10 _ ⟨ps,pw⟩ p10 le10 ⟨hps',hpw,h10,e10⟩ => ?_)
      fun u11 q p11 le11 ⟨hq,_,h11,e11⟩ => SSteps.pure ⟨hq,h11,e11⟩
    dsimp only
    refine SSteps.bind (SSteps.late (Val.mul_quiet _ _) (Ends.mul M hpw (hstep.grow (by omega))))
      fun u12 next p12 le12 ⟨e12,hnext⟩ => ?_
    subst p12
    exact SSteps.pure ⟨(hps'.push hpw).grow le12,hnext,h10.grow le12,e10⟩
  refine SSteps.bind (SSteps.late (product_quiet _) (product_marked M (Marks.grow hspans (by omega))))
    fun u7 total p7 le7 ⟨e7,htotal⟩ => ?_
  subst p7
  refine SSteps.pure ⟨fun b m => ?_,htotal,h6.grow le7,e6⟩
  obtain ⟨⟨⟨kappa,power⟩,index⟩,m',rfl⟩ := List.mem_map.mp m
  exact (hps power (List.of_mem_zip (List.of_mem_zip m').1).2).grow le7

end

end VerifierCircuit.Proof.Pins.Front
