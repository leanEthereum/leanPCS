module

public import VerifierCircuit.Proof.BusRowSizes
public import VerifierCircuit.Proof.BusGeometry
public import VerifierCircuit.Proof.KeccakClaims

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout busLayout)

theorem Replay.sizedMap {α β : Type} {s : Builder} {xs : List α} {f : α → Build β} {P : List β → Builder → Prop}
    (h : Replay s (xs.mapM f) P) : Replay s (xs.mapM f) (fun ys b => P ys b ∧ ys.length=xs.length) := by
  obtain ⟨ys,b,re,hb,e,hy⟩ := h
  exact ⟨ys,b,re,hb,e,hy,buildMapM_length f xs re⟩

theorem fingerprints_replay {s : Builder} (hs : Allocated s) (ws mem inputs : List Val)
    (mi bi ii value pc ic mc bc : Val) (hw : ListBound ws s) (hm : ListBound mem s) (hin : ListBound inputs s)
    (hi : ValBound mi s) (hj : ValBound bi s) (hii : ValBound ii s) (hh : ValBound value s) (hc : ValBound pc s)
    (hic : ValBound ic s) (hd : ValBound mc s) (hb : ValBound bc s) (nw : 6≤ws.length) (nm : mem.length=3)
    (ni : inputs.length=2) :
    Replay s (fingerprints ws mem inputs mi bi ii value pc ic mc bc) (fun xs b => ListBound xs b ∧ xs.length=4) := by
  let k := fun n => ListBound (ws.take n) s
  have take (n : Nat) : k n := fun v hv => hw v (List.mem_of_mem_take hv)
  have three (tag : E) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
      ListBound [.constant tag,a,b] s := by
    intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · intro _ e; cases e
    · exact ha
    · exact hb
  apply (dot_replay hs _ _ (take 3) (three _ pc (.constant 1) hc (fun _ e => by cases e)) (by simp; omega)).bind
  intro a d hD sd ha
  apply (dot_replay hD _ _ ((take 5).lift sd) (fun v hv => (List.mem_append.mp hv).elim
    (fun hz => (three _ ii ic hii hic v hz).lift sd) (fun hz => (hin v hz).lift sd)) (by simp [ni]; omega)).bind
  intro i r hr dr hi'
  let sr := sd.trans dr
  apply (dot_replay hr _ _ ((take 6).lift sr) (fun v hv => (List.mem_append.mp hv).elim
    (fun hz => (three _ mi mc hi hd v hz).lift sr) (fun hz => (hm v hz).lift sr)) (by simp [nm]; omega)).bind
  intro m q hq dq hm'
  apply (dot_replay hq _ _ ((take 3).lift (sr.trans dq))
    ((three _ bi bc hj hb).lift (sr.trans dq)) (by simp; omega)).bind
  intro b e he qe hb'
  apply (add_replay he b value hb' (hh.lift ((sr.trans dq).trans qe))).bind
  intro z j hJ ej hz
  apply Replay.pure hJ
  refine ⟨?_,rfl⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ha.lift ((dr.trans dq).trans (qe.trans ej))
  · exact hi'.lift (dq.trans (qe.trans ej))
  · exact (hm'.lift qe).lift ej
  · exact hz

end VerifierCircuit.Proof
