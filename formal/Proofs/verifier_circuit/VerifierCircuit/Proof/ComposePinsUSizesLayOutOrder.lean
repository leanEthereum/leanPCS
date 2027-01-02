module

public import VerifierCircuit.Proof.ComposePinsUSizesLayOutSelect
import VerifierCircuit.Proof.ComposePinsUTableRound
import Batteries.Control.Lemmas

/-! # The kappas of the order

`Order.new` takes separate one-hots of the sizes as kappas. Each entry of the mask of a separate one-hot is the
constant 1 or has cells. The step of a kappa is a constant other than 0 and 1, or a new gate output.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] lexOrd

/-- The mask of a separate one-hot has the constant 1 or cells in each entry. -/
theorem OneHot.mask_ok {o : OneHot} {s t : Builder} {m : List Val} (run : o.mask.run s = some (m,t))
    (st : PinState s) (h : OneHot.Separate s o) : ∀ v ∈ m, v = .constant 1 ∨ v.cells ≠ none := by
  by_cases one : o.entries.length = 1
  · unfold OneHot.mask at run
    rw [List.drop_eq_nil_of_le (by omega)] at run
    cases run
    exact fun v m => .inl (List.eq_of_mem_replicate (by simpa using m))
  refine (OneHot.mask_cells run st (fun v m x hx => ?_) h.distinct).2
  obtain ⟨x',hx',b⟩ := (h.resolve_left one).1 v m
  rw [hx'] at hx; cases hx; exact b

/-- The kappas of the order of separate one-hots are separate, have the constant 1 or cells in each mask entry, and a
step that is a constant other than 0 and 1 or new cells. The order has no comparison yet. -/
theorem order_new_ok {old : List Word} {s₀ s : Builder} {memory : OneHot} {heights : List OneHot}
    (sources : Std.TreeSet Source compare)
    (hm : memory.low ≤ memory.value ∧ OneHot.Separate s memory)
    (hh : ∀ o ∈ heights, o.low ≤ o.value ∧ OneHot.Separate s o) :
    BSteps old s₀ s (Order.new memory heights sources) fun t order =>
      order.compared = {} ∧ ∀ (a : Source) (k : Kappa), order.kappas[a]? = some k → KappaOk t k := by
  unfold Order.new
  dsimp only
  refine BSteps.bind (BSteps.list (R := fun t (p : Source × Kappa) => KappaOk t p.2) (fun le h => h.grow le)
    fun u src _ le => ?_) fun t kappas _ hk => BSteps.pure ⟨rfl,fun a k e => ?_⟩
  rotate_left
  · obtain ⟨a',m⟩ := ofList_mem e
    exact hk _ m
  obtain ⟨source,offset⟩ := src
  dsimp only
  refine BSteps.bind (R := fun t (o : OneHot) => o.low ≤ o.value ∧ OneHot.Separate t o) ?_
    fun u1 o le1 ⟨lv,sep⟩ => ?_
  · split
    · exact (oneHot_steps _ _ _).mono fun _ _ h => ⟨h.1,h.2.2.2⟩
    split
    · exact BSteps.bind (BSteps.pure (R := fun _ (x : OneHot) => x = memory) rfl) fun _ _ le' e => BSteps.pure (by
        subst e; exact ⟨Nat.add_le_add_right hm.1 _,hm.2.grow (Nat.le_trans le le')⟩)
    · refine BSteps.bind (R := fun t (o : OneHot) => o.low ≤ o.value ∧ OneHot.Separate t o)
        (fun x t run r => ?_) fun u' o le' ho => BSteps.pure ⟨Nat.add_le_add_right ho.1 _,ho.2⟩
      obtain ⟨e,rfl⟩ := option_run run
      have ho := hh x (List.mem_of_getElem? e)
      exact ⟨r,Nat.le_refl _,ho.1,ho.2.grow le⟩
  refine BSteps.bind (BSteps.with (R' := fun _ m => ∀ v ∈ m, v = .constant 1 ∨ v.cells ≠ none)
    (BSteps.calm (OneHot.mask_quiet _)) fun m t run st => OneHot.mask_ok run st sep) fun u2 mask le2 ⟨_,hmask⟩ => ?_
  refine BSteps.bind (BSteps.with (R' := fun t v => (∃ c, v = .constant c ∧ c ≠ 0 ∧ c ≠ 1) ∨
      v.cells ≠ none ∧ Marked Bound t v)
    (BSteps.calm (by unfold Universal.power; exact OneHot.select_quiet _ _)) fun v t run st => ?_)
    fun u3 step le3 ⟨_,hstep⟩ => ?_
  · obtain ⟨q,cls⟩ := power_class run st (sep.grow le2) Nat.one_pos (by decide)
    rcases cls with ⟨_,rfl⟩ | gate
    · refine .inl ⟨_,rfl,gpow_ne_zero _,?_⟩
      rw [Nat.one_mul]; exact gpow_two_pow_ne_one _
    · exact .inr ⟨by obtain ⟨d,hd,_⟩ := gate; rw [hd]; exact Option.some_ne_none _,GateOut.bound gate (q.state st)⟩
  exact BSteps.pure ⟨sep.grow (by omega),lv,hmask,hstep⟩

end VerifierCircuit.Proof.Pins.Front
