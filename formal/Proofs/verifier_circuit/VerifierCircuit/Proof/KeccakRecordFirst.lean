module

public import VerifierCircuit.Proof.KeccakRecordLocal

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr

private theorem firstWord {s b : Builder} {t u : Transcript} {a : Word}
    (raw : (Transcript.word.run t).run s=some ((a,u),b)) : a=s.values.size := by
  simp only [Transcript.word,Transcript.read,StateT.run_bind,StateT.run_get,StateT.run_pure,StateT.run_set,
    StateT.run_modify,StateT.run_monadLift,bind_assoc,pure_bind] at raw
  cases raw
  rfl

theorem nextScalar_first {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Stage s t Transcript.nextScalar (fun v b => ValBound v b ∧ ∃ x, v.cells=some x ∧ x[0]=s.values.size) := by
  obtain ⟨⟨v,u⟩,b,raw,hb,sb,hu,hv⟩ := nextScalar_stage hs ht
  refine ⟨(v,u),b,raw,hb,sb,hu,hv,?_⟩
  simp only [Transcript.nextScalar,Transcript.next,bind_assoc,pure_bind] at raw
  obtain ⟨i,_,_,first,raw⟩ := splitRecordedWalk Transcript.word _ raw
  obtain ⟨j,_,_,_,raw⟩ := splitRecordedWalk Transcript.word _ raw
  obtain ⟨k,_,_,_,raw⟩ := splitRecordedWalk Transcript.word _ raw
  obtain ⟨_,_,_,_,last⟩ := splitRecordedWalk (Transcript.observe _) _ raw
  cases last
  exact ⟨_,rfl,firstWord first⟩

private theorem firstBasis (seg : Val) : BuildReturns (eqKernel [seg]) (fun xs => xs[1]!.cells=seg.cells) := by
  have unit : BuildReturns ((Val.constant 1).mul seg) (fun v => v.cells=seg.cells) := by
    obtain ⟨c,k⟩ := seg
    cases c <;> simp only [Val.mul,Val.constant,Val.scale,one_ne_zero,ite_false,
        ite_true] <;> exact BuildReturns.pure rfl
  simp only [eqKernel,List.foldlM_cons,List.foldlM_nil,List.mapM_cons,List.mapM_nil,bind_assoc,pure_bind,bind_pure]
  apply unit.bind
  intro v eq
  apply BuildReturns.skip; intro u
  exact BuildReturns.pure eq

private def Avoids (i : Word) (v : Val) := ∀ d, v.cells=some d → d[0]≠i

private theorem scaleAvoid {s : Builder} (hs : Allocated s) {d : Ext} (hd : Bounded d s) (x y : E)
    (i : Word) (old : i<s.values.size) (safe : d[0]≠i) :
    Replay s (Val.scale d x y) (fun v b => ValBound v b ∧ Avoids i v) := by
  unfold Val.scale
  split
  · exact Replay.pure hs ⟨(fun _ e => by cases e),fun _ e => by cases e⟩
  split
  · exact Replay.pure hs ⟨(fun _ e => by cases e; exact hd),fun _ e => by cases e; exact safe⟩
  apply (limbs_replay hs (.constant y) (fun _ h => by cases h)).bind
  intro a b hb sb ha
  obtain ⟨g,t,raw,ht,bt,hg,_⟩ := gate_replay hb d a zeroExt (hd.lift sb) ha (base_bounds hb).2
  exact ⟨⟨some g,x*y⟩,t,Option.bind_eq_some_iff.mpr ⟨_,raw,rfl⟩,ht,bt,(fun _ e => by cases e; exact hg),
    fun _ e => by cases e; rw [gate_first raw]; exact (old.trans_le sb.size).ne'⟩

private theorem mulAvoid {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s)
    (i : Word) (old : i<s.values.size) (sa : Avoids i a) (sb : Avoids i b) :
    Replay s (a.mul b) (fun v t => ValBound v t ∧ Avoids i v) := by
  obtain ⟨ac,x⟩ := a; obtain ⟨bc,y⟩ := b
  cases ac <;> cases bc
  · exact Replay.pure hs ⟨(fun _ e => by cases e),fun _ e => by cases e⟩
  · exact scaleAvoid hs (hb _ rfl) _ _ i old (sb _ rfl)
  · exact scaleAvoid hs (ha _ rfl) _ _ i old (sa _ rfl)
  · exact (mul_after hs _ _ ha hb _ (Nat.le_refl _) (by simp) (by simp)).imp
      (fun v _ _ _ h => ⟨h.1,fun d e => (old.trans_le (h.2 d e)).ne'⟩)

theorem firstCells_wire_replay {s : Builder} (hs : Allocated s) (inst out seg : List Val) (ov cv : Val)
    (hi : ListBound inst s) (ho : ListBound out s) (hg : ListBound seg s) (hv : ValBound ov s) (hc : ValBound cv s)
    (len : seg.length=1) (i : Nat) (cell : ∃ x, cv.cells=some x ∧ x[0]=i)
    (oldSeg : ∀ v ∈ seg, ∀ d, v.cells=some d → d[0]<i) (oldOut : ∀ d, ov.cells=some d → d[0]<i) :
    Replay s (firstCells inst out seg ov cv) (fun q b => FirstBound inst out seg q b ∧ q.value.cells.isSome) := by
  obtain ⟨g,rfl⟩ := List.length_eq_one_iff.mp len
  obtain ⟨c,cc,ci⟩ := cell
  have past : i<s.values.size := ci ▸ hc c cc _ (by simp)
  apply ((eqKernel_replay hs [g] hg).withResult (firstBasis g)).bind
  rintro xs b hb sb ⟨hx,basis⟩
  have skip : Avoids i xs[Spec.Verifier.keccakSegments-1]! := by
    intro d eq
    change xs[1]!.cells=some d at eq
    exact (oldSeg g (by simp) d (basis.symm.trans eq)).ne
  apply (mulAvoid hb _ ov (listBound_index hx _) (hv.lift sb) i (past.trans_le sb.size) skip
    (fun d h => (oldOut d h).ne)).bind
  rintro y d hd bd ⟨hy,avoid⟩
  let sd := sb.trans bd
  have cvWire : cv.cells.isSome := by simp [cc]
  have separate : ∀ d, cv.cells=some d → y.cells≠some d := by
    intro x h eq
    obtain rfl := Option.some.inj (cc.symm.trans h)
    exact avoid _ eq ci
  apply ((add_replay hd cv y (hc.lift sd) hy).withResult (add_separate_wires cv y (.inl cvWire) separate)).bind
  rintro val f hf df ⟨hval,wire⟩
  let sf := sd.trans df
  apply (eqKernel_replay hf (inst.take 4) (fun x h => (hi x (List.mem_of_mem_take h)).lift sf)).bind
  intro mu q hq fq hm
  let sq := sf.trans fq
  refine Replay.pure hq ⟨⟨⟨hval.lift fq,hm,?_,ho.lift sq⟩,rfl,rfl⟩,wire⟩
  exact fun x h =>
      (List.mem_append.mp h).elim (fun h => (hi x (List.mem_of_mem_drop h)).lift sq) (fun h => (hg x h).lift sq)

end VerifierCircuit.Proof
