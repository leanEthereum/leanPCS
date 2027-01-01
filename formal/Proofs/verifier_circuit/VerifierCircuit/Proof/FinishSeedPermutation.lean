module

public import VerifierCircuit.Proof.FinishHashWires
public import VerifierCircuit.Proof.FinishInputSources
public import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishFrontCoverage
import VerifierCircuit.Proof.FinishTopology

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

attribute [local instance] growthInvariant

private theorem publicRead {bytes : Vector UInt8 32} {ds : Digest} {b : Builder}
    (pub : (publicWords bytes).run {} = some (ds,b)) (w : Word → UInt64) (agree : Agrees w b) :
    ds.map w = Vector.ofFn (fun k => littleEndianLane bytes.toList k) := by
  obtain ⟨ps,os,t,re,alloc,_,_,back,forward⟩ := publicWords_spec bytes initial_allocated
  rw [pub] at re; cases re
  have base : Base w := ⟨(agree 0 (Nat.zero_lt_of_lt alloc.base)).trans alloc.zero,(agree 1 alloc.base).trans alloc.one⟩
  have init : Agrees w ({} : Builder) := by
    intro i hi; change i < 2 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> first | exact base.1 | exact base.2
  obtain ⟨hw,ps⟩ := forward w agree (initial_honest w init)
  exact (back w base hw).2 bytes ps

/-- Loading the static IV cannot turn the first public-input lane into a cached constant.
    The lane has the same address for every public input, and its value can be either zero or nonzero. -/
theorem public_lane_uncached {bytes : Vector UInt8 32} {ds ws : Digest} {b a : Builder} {iv : Digest256}
    (pub : (publicWords bytes).run {} = some (ds,b)) (loadIv : (iv.mapM Word.constant).run b = some (ws,a))
    (k : UInt64) : a.constants[k]? ≠ some ds[0] := by
  intro cached
  have sameRead (input : Vector UInt8 32) : littleEndianLane input.toList 0 = k := by
    obtain ⟨out,t,other,top,rfl⟩ := (publicWords_topology bytes input).run SameTopology.initial pub
    obtain ⟨_,t',loads,top',_⟩ := (const_vec iv).run top loadIv
    obtain ⟨_,_,_,re,alloc,_,_,_,_⟩ := publicWords_spec input initial_allocated
    rw [other] at re; cases re
    obtain ⟨_,_,re,final,ext,_⟩ := constants_replay iv alloc
    rw [loads] at re; cases re
    have value := congrArg (fun (v : Vector UInt64 4) => v[0])
      (publicRead other (hints t') (ext.agrees (fun _ _ => rfl)))
    have pin := final.pin k ds[0] (top'.constants ▸ cached)
    simp only [Vector.getElem_map,Vector.getElem_ofFn] at value
    exact value.symm.trans pin.2
  have zero := sameRead (Vector.replicate 32 0)
  have ones := sameRead (Vector.replicate 32 1)
  have different : littleEndianLane (Vector.replicate 32 (0:UInt8)).toList 0 ≠
      littleEndianLane (Vector.replicate 32 (1:UInt8)).toList 0 := by decide
  exact different (zero.trans ones.symm)

private theorem dynamic_inputs {s t : Builder} {lanes out : Lanes}
    (dynamic : lanes.toList.all (fun i => s.constants[s.values[i]!]? == some i) ≠ true)
    (run : (keccak_f lanes).run s = some (out,t)) : ∀ w ∈ lanes.toList, w ∈ externalSlots t.circuit := by
  simp only [keccak_f,StateT.run_bind,StateT.run_get,pure_bind,ite_eq_right dynamic] at run
  change ((_ : Build Lanes).run s).bind _ = _ at run
  obtain ⟨⟨ys,b⟩,_,done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  intro w hw
  simp only [externalSlots,Circuit.slots,Array.toList_push,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.nil_append,List.mem_append]
  tauto

private theorem finish_sponge {s t : Builder} {f : Build Lanes} {sp : Sponge}
    (run : ((do let lanes ← f; pure ({state := lanes} : Sponge)) : Build Sponge).run s = some (sp,t)) :
    ∃ out, f.run s = some (out,t) := by
  simp only [StateT.run_bind,StateT.run_pure] at run
  obtain ⟨⟨lanes,b⟩,a,e⟩ := Option.bind_eq_some_iff.mp run
  cases e; exact ⟨lanes,a⟩

/-- The very first transcript permutation is actually emitted and its padding references word zero. -/
theorem seed_zero_external {i : Security.Pi1.Input} {iv : Digest256} {u ds b t a}
    (pub : (publicWords i).run {} = some (ds,b)) (seed : (Transcript.new u iv ds).run b = some (t,a)) :
    0 ∈ externalSlots a.circuit := by
  change ((Sponge.new iv ds).run b).bind _ = _ at seed
  obtain ⟨⟨sp,c⟩,sponge,done⟩ := Option.bind_eq_some_iff.mp seed
  cases done
  change ((iv.mapM Word.constant).run b).bind _ = _ at sponge
  obtain ⟨⟨ws,q⟩,constants,rest⟩ := Option.bind_eq_some_iff.mp sponge
  obtain ⟨out,perm⟩ := finish_sponge (f := keccak_f (Sponge.seedLanes 0 ws ds)) rest
  let lanes := Sponge.seedLanes 0 ws ds
  have member (j : Fin 25) : lanes[j] ∈ lanes.toList := by simp
  have first : ds[0] ∈ lanes.toList := by simpa [lanes,Sponge.seedLanes] using member 4
  have zero : 0 ∈ lanes.toList := by simpa [lanes,Sponge.seedLanes] using member 8
  apply dynamic_inputs (lanes := lanes) ?_ perm 0 zero
  intro all
  exact public_lane_uncached pub constants _ (beq_iff_eq.mp (List.all_eq_true.mp all _ first))

end VerifierCircuit.Proof
