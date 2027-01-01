module

public import VerifierCircuit.Proof.FinishPortArithmetic

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)


@[instance_reducible] private def sizeInvariant : BuilderInvariant where
  rel s t := s.values.size ≤ t.values.size
  refl _ := le_rfl
  trans := Nat.le_trans
  free := by rintro _ _ _ _ ⟨⟩; simp
  constant := by
    intro s t v i run
    cases h : s.constants[v]? <;> simp [Word.constant,h,Word.free] at run <;> obtain ⟨_,rfl⟩ := run <;> simp
  join := by rintro _ _ _ _ ⟨⟩; exact le_rfl
  gate _ earlier _ _ := earlier


def recordValues (r : Record) := (Val.fromLimbs r.1,Val.fromLimbs r.2)
def materialize (p : Val × Val) : Build Record := do return (← p.1.limbs, ← p.2.limbs)

theorem materialize_fresh (rs : List Record) :
    (rs.map recordValues).mapM materialize = (pure rs : Build _) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.mapM_cons,ih]; simp [recordValues,materialize,Val.fromLimbs,Val.limbs]

attribute [local instance] sizeInvariant in
private theorem fresh_pair {s t : Builder} {p : E × E} {q : Val × Val} (run : (freeRecord p).run s = some (q,t)) :
    ∃ r, q = recordValues r ∧ Bounded r.1 t ∧ Bounded r.2 t := by
  cases ha : ((words p.1).mapM Word.free).run s with
  | none => simp [freeRecord,Val.free,StateT.run_bind,StateT.run_map,ha] at run
  | some left =>
    obtain ⟨a,u⟩ := left
    cases hb : ((words p.2).mapM Word.free).run u with
    | none => simp [freeRecord,Val.free,StateT.run_bind,StateT.run_map,ha,hb] at run
    | some right =>
      obtain ⟨b,v⟩ := right
      simp [freeRecord,Val.free,StateT.run_bind,StateT.run_map,ha,hb] at run
      obtain ⟨rfl,rfl⟩ := run
      have size := (show KeepsPorts ((words p.2).mapM Word.free) from keepPorts_vec _ KeepsPorts.free).eq hb
      exact ⟨(a,b),rfl,fun j hj => (free_vector_bounds ha j hj).trans_le size,free_vector_bounds hb⟩

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
private theorem allocate_ports [inv : BuilderInvariant] (ps : List (E × E)) : @KeepsPorts inv _
    (ps.mapM freeRecord) := by
  change PortsKept (ps.mapM freeRecord)
  unfold freeRecord
  repeat port_step

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
private theorem materialize_ports [inv : BuilderInvariant] (src : List (Val × Val)) : @KeepsPorts inv _
    (src.mapM materialize) := by
  change PortsKept (src.mapM materialize)
  unfold materialize
  repeat port_step

attribute [local instance] sizeInvariant in
theorem fresh_records (vs : List (E × E)) {s t : Builder} {ys : List (Val × Val)}
    (run : (vs.mapM freeRecord).run s = some (ys,t)) :
    ∃ rs : List Record, ys = rs.map recordValues ∧ ∀ r ∈ rs, Bounded r.1 t ∧ Bounded r.2 t := by
  induction vs generalizing s ys with
  | nil => cases run; exact ⟨[],rfl,by simp⟩
  | cons p ps ih =>
    rw [List.mapM_cons] at run
    change ((freeRecord p).run s).bind _ = _ at run
    obtain ⟨⟨q,u⟩,alloc,run⟩ := Option.bind_eq_some_iff.mp run
    change ((ps.mapM freeRecord).run u).bind _ = _ at run
    obtain ⟨⟨qs,v⟩,more,last⟩ := Option.bind_eq_some_iff.mp run
    cases last
    obtain ⟨r,rfl,lo,hi⟩ := fresh_pair alloc
    obtain ⟨rs,rfl,tail⟩ := ih more
    have le := (allocate_ports (inv := sizeInvariant) ps).eq more
    refine ⟨r::rs,rfl,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hit
    · exact ⟨fun i h => (lo i h).trans_le le,fun i h => (hi i h).trans_le le⟩
    · exact tail x hit

attribute [local instance] sizeInvariant in
theorem materialize_size {xs : List (Val × Val)} {s t : Builder} {rs}
    (run : (xs.mapM materialize).run s = some (rs,t)) : s.values.size ≤ t.values.size :=
  (materialize_ports xs).eq run

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
/-- A recording of a shuffle allocates both limbs of every destination record before appending it. -/
theorem assignShuffle_growth [inv : BuilderInvariant] [si : ShuffleInvariant inv] (src : List (Val × Val))
    (values : List (E × E)) :
    @KeepsPorts inv _ (assignShuffle src values) := by
  constructor
  intro s t ys run
  change ((values.mapM freeRecord).run s).bind _ = _ at run
  obtain ⟨⟨dst,u⟩,fresh,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨rs,rfl,bounds⟩ := fresh_records values fresh
  simp only [recordShuffle,bind_assoc] at run
  change ((src.mapM materialize).run u).bind _ = _ at run
  obtain ⟨⟨a,v⟩,inputs,run⟩ := Option.bind_eq_some_iff.mp run
  change (((rs.map recordValues).mapM materialize).run v).bind _ = _ at run
  rw [materialize_fresh] at run
  cases run
  have le := materialize_size inputs
  apply inv.trans ((allocate_ports (inv := inv) values).eq fresh) (inv.trans
      ((materialize_ports (inv := inv) src).eq inputs) (si.shuffle _ _ ?_))
  intro r hr
  exact ⟨fun j h => ((bounds r hr).1 j h).trans_le le,fun j h => ((bounds r hr).2 j h).trans_le le⟩

end VerifierCircuit.Proof
