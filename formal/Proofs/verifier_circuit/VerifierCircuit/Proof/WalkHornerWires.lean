module

public import VerifierCircuit.Proof.WalkGateWires
public import VerifierCircuit.Proof.WalkRecordNonzero

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Any limb vector carried by this value starts at or after the given allocation boundary. -/
def WiresAfter (k : Nat) (v : Val) := ∀ d, v.cells=some d → k≤d[0]

private theorem afterConstant (k : Nat) (x : E) : WiresAfter k (.constant x) := fun _ h => by cases h

private theorem gateAfter {s : Builder} (hs : Allocated s) {a b c : Ext}
    (ha : Bounded a s) (hb : Bounded b s) (hc : Bounded c s) (k : Nat) (le : k≤s.values.size) :
    Replay s (do return Val.fromLimbs (← gate a b c)) (fun v t => ValBound v t ∧ WiresAfter k v) := by
  obtain ⟨d,t,raw,ht,st,hd,_⟩ := gate_replay hs a b c ha hb hc
  have fresh := gate_first raw
  exact ⟨.fromLimbs d,t,Option.bind_eq_some_iff.mpr ⟨_,raw,rfl⟩,ht,st,fun _ e => by cases e; exact hd,
    fun _ e => by cases e; exact fresh ▸ le⟩

private theorem scaleAfter {s : Builder} (hs : Allocated s) {d : Ext} (hd : Bounded d s) (x y : E)
    (k : Nat) (le : k≤s.values.size) (cut : k≤d[0] ∨ y=0) :
    Replay s (Val.scale d x y) (fun v t => ValBound v t ∧ WiresAfter k v) := by
  unfold Val.scale
  split
  · exact Replay.pure hs ⟨(fun _ h => by cases h),afterConstant _ _⟩
  rename_i nz
  split
  · exact Replay.pure hs ⟨fun _ e => by cases e; exact hd,fun _ e => by cases e; exact cut.resolve_right nz⟩
  apply (limbs_replay hs (.constant y) (fun _ h => by cases h)).bind
  intro a t ht st ha
  obtain ⟨g,b,raw,hb,tb,hg,_⟩ := gate_replay ht d a zeroExt (hd.lift st) ha (base_bounds ht).2
  exact ⟨⟨some g,x*y⟩,b,Option.bind_eq_some_iff.mpr ⟨_,raw,rfl⟩,hb,tb,fun _ e => by cases e; exact hg,
    fun _ e => by cases e; rw [gate_first raw]; exact le.trans st.size⟩

theorem mul_after {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s)
    (k : Nat) (le : k≤s.values.size) (left : a.cells=none → WiresAfter k b ∨ a.offset=0)
    (right : b.cells=none → WiresAfter k a ∨ b.offset=0) :
    Replay s (a.mul b) (fun v t => ValBound v t ∧ WiresAfter k v) := by
  obtain ⟨ac,x⟩ := a; obtain ⟨bc,y⟩ := b
  cases ac <;> cases bc
  · exact Replay.pure hs ⟨(fun _ h => by cases h),afterConstant _ _⟩
  · exact scaleAfter hs (hb _ rfl) _ _ k le ((left rfl).imp_left (fun h => h _ rfl))
  · exact scaleAfter hs (ha _ rfl) _ _ k le ((right rfl).imp_left (fun h => h _ rfl))
  · simp only [Val.mul]
    split
    · exact gateAfter hs (ha _ rfl) (hb _ rfl) (ha _ rfl) k le
    split
    · exact gateAfter hs (ha _ rfl) (hb _ rfl) (hb _ rfl) k le
    apply (limbs_replay hs _ ha).bind
    intro d t ht st hd
    split
    · exact gateAfter ht hd ((hb _ rfl).lift st) hd k (le.trans st.size)
    apply (limbs_replay ht _ (hb.lift st)).bind
    intro e u hu tu he
    exact gateAfter hu (hd.lift tu) he (base_bounds hu).2 k ((le.trans st.size).trans tu.size)

theorem add_separate_wires (a b : Val) (has : a.cells.isSome ∨ b.cells.isSome)
    (apart : ∀ d, a.cells=some d → b.cells≠some d) :
    BuildReturns (a.add b) (fun v => v.cells.isSome) := by
  obtain ⟨ac,k⟩ := a; obtain ⟨bc,l⟩ := b
  cases ac <;> cases bc
  · simp at has
  · exact BuildReturns.pure rfl
  · exact BuildReturns.pure rfl
  · rename_i a b
    have ne : a≠b := fun h => apart a rfl (by rw [h])
    simp only [Val.add,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false,← bind_pure_comp,bind_assoc,pure_bind]
    exact BuildReturns.skip _ (fun _ => BuildReturns.pure rfl)

/-- The constant coefficient keeps its wires when Horner evaluation uses a fresh or zero challenge. -/
theorem polyEval_wire {s : Builder} (hs : Allocated s) (c : Val) (cs : List Val) (r : Val)
    (hc : ValBound c s) (hcs : ListBound cs s) (hr : ValBound r s) (wire : c.cells.isSome)
    (k : Nat) (le : k≤s.values.size) (low : ∀ d, c.cells=some d → d[0]<k) (new : WiresAfter k r) (zero : r.offset=0) :
    Replay s (polyEval (c::cs) r) (fun v b => ValBound v b ∧ v.cells.isSome) := by
  have form : polyEval (c::cs) r = (do let a ← polyEval cs r; (← a.mul r).add c) := by
    simp only [polyEval,List.reverse_cons,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure]
  rw [form]
  apply (polyEval_replay hs cs hcs r hr).bind
  intro a b hb sb ha
  apply (mul_after hb a r ha (hr.lift sb) k (le.trans sb.size) (fun _ => .inl new) (fun _ => .inr zero)).bind
  intro v d hd bd ⟨hv,after⟩
  apply (add_replay hd v c hv ((hc.lift sb).lift bd)).withResult
  exact add_separate_wires v c (.inr wire) (fun vs e h => Nat.not_le_of_gt (low vs h) (after vs e))

end VerifierCircuit.Proof
