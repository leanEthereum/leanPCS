module

public import VerifierCircuit.Proof.BusOffsetPolynomials
public import VerifierCircuit.Proof.WalkForwardAssert

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem freeWire (x : E) : BuildReturns (Val.free x) (fun v => v.cells.isSome) := by
  unfold Val.free
  rw [← bind_pure_comp]
  exact BuildReturns.skip _ (fun _ => BuildReturns.pure rfl)

private theorem fromGate (x y z : Ext) :
    BuildReturns (do return Val.fromLimbs (← gate x y z)) (fun v => v.cells.isSome) :=
  BuildReturns.skip _ (fun _ => BuildReturns.pure rfl)

theorem mul_wires (a b : Val) (ha : a.cells.isSome) (hb : b.cells.isSome) :
    BuildReturns (a.mul b) (fun v => v.cells.isSome) := by
  obtain ⟨ac,k⟩ := a; obtain ⟨bc,l⟩ := b
  cases ac <;> cases bc <;> try contradiction
  simp only [Val.mul]
  split
  · exact fromGate _ _ _
  split
  · exact fromGate _ _ _
  apply BuildReturns.skip; intro x
  split
  · exact fromGate _ _ _
  apply BuildReturns.skip; intro y
  exact fromGate _ _ _

/-- The inverse witness can always be allocated for a wire-valued count. -/
theorem assertNonzero_wire_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (a : Val) (ha : ValBound a s) (wire : a.cells.isSome) :
    RecordingStage s t (liftM a.assertNonzero) (fun _ _ => True) := by
  let k := (eval (hints s) a)⁻¹
  obtain ⟨inv,d,raw,hd,sd,⟨hi,_⟩,wi⟩ := (val_free_replay hs k).withResult (freeWire k)
  obtain ⟨v,e,mul,he,de,hm,wm⟩ := (mul_replay hd a inv (ha.lift sd) hi).withResult (mul_wires a inv wire wi)
  obtain ⟨⟨⟩,u,b,re,hb,eb,hu,_⟩ := assertEq_cells_records he (ht.lift (sd.trans de)) hm
    (show ValBound (.constant 1) e from fun _ h => by cases h) (.inl wm)
  change ((v.assertEq (.constant 1)).run e).bind _ = _ at re
  obtain ⟨⟨⟨⟩,z⟩,last,eq⟩ := Option.bind_eq_some_iff.mp re
  cases eq
  have whole : a.assertNonzero.run s=some ((),b) := by
    change (do let (i,d) ← (Val.free k).run s; let (v,e) ← (a.mul i).run d; (v.assertEq (.constant 1)).run e)=_
    simp [raw,mul,last]
  exact ⟨(),t,b,Option.bind_eq_some_iff.mpr ⟨_,whole,rfl⟩,hb,(sd.size.trans de.size).trans eb,hu,trivial⟩

end VerifierCircuit.Proof
