module

public import VerifierCircuit.Proof.BusFormAllocation
public import VerifierCircuit.Proof.BusFramework

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem eqEval_replay {s : Builder} (hs : Allocated s) (xs ys : List Val) (hx : ListBound xs s) (hy : ListBound ys s)
    (len : xs.length = ys.length) : Replay s (eqEval xs ys) ValBound := by
  simp only [eqEval,len,guard_true,pure_bind]
  apply Replay.listFold _ (.constant 1) (P := ValBound) hs (fun _ h => by cases h)
  rintro ⟨a,b⟩ hm d hd sd v hv
  have ha := valBound_grow (hx _ (List.of_mem_zip hm).1) sd
  have hb := valBound_grow (hy _ (List.of_mem_zip hm).2) sd
  apply (add_replay hd (.constant 1) a (fun _ h => by cases h) ha).bind
  intro x q hq dq h₁
  apply (add_replay hq x b h₁ (hb.lift dq)).bind
  intro y k hk qk h₂
  exact mul_replay hk v y ((hv.lift dq).lift qk) h₂

theorem indexMle_replay {s : Builder} (hs : Allocated s) (pt : List Val) (hp : ListBound pt s) :
    Replay s (indexMle pt) ValBound := by
  let step := fun (p : Val × E) (r : Val) => do
    pure (← p.1.mul (← (Val.constant 1).add (← r.mul (.constant (1+p.2)))),p.2*p.2)
  have loop := forIn_fold (m := Build) step pt (.constant 1,gen)
  simp only [step,bind_assoc,pure_bind] at loop
  simp only [indexMle,loop]
  apply (Replay.listFold pt (Val.constant 1,gen) (P := fun p b => ValBound p.1 b) hs (fun _ e => by cases e) ?_).bind
  · intro p b hb _ hv; exact Replay.pure hb hv
  · intro r hr b hb sb p hv
    apply (mul_replay hb r (.constant (1+p.2)) (valBound_grow (hp r hr) sb) (fun _ e => by cases e)).bind
    intro x d hd bd hx
    apply (add_replay hd (.constant 1) x (fun _ e => by cases e) hx).bind
    intro y j hj dj hy
    apply (mul_replay hj p.1 y ((hv.lift bd).lift dj) hy).bind
    intro z k hk _ hz
    exact Replay.pure (P := fun (p : Val × E) b => ValBound p.1 b) (x := (z,p.2*p.2)) hk hz

theorem paddingWeight_replay {s : Builder} (hs : Allocated s) (pt bs : List Val) (hp : ListBound pt s)
    (hb : ListBound bs s) (len : bs.length = pt.length+1) : Replay s (paddingWeight pt bs) ValBound := by
  let step := fun (p : Val) (v : Val × Val) => do
    let z ← (Val.constant 1).add v.2
    (← z.mul v.1).add (← (← z.add v.1).mul p)
  have loop := forIn_fold (m := Build) step (pt.zip bs) (.constant 1)
  simp only [step,bind_assoc] at loop
  simp only [paddingWeight,len,guard_true,pure_bind,loop]
  apply (Replay.listFold _ (Val.constant 1) (P := ValBound) hs (fun _ e => by cases e) ?_).bind
  · intro p b hB sb hv
    have top := listBound_index hb (bs.length-1)
    rw [List.getLast!_eq_getElem!]
    apply (add_replay hB (.constant 1) _ (fun _ e => by cases e) (top.lift sb)).bind
    intro z d hd bd hz
    exact mul_replay hd z p hz (hv.lift bd)
  · rintro ⟨r,bit⟩ hm b hB sb p hv
    have hr := valBound_grow (hp r (List.of_mem_zip hm).1) sb
    have hc := valBound_grow (hb bit (List.of_mem_zip hm).2) sb
    apply (add_replay hB (.constant 1) bit (fun _ e => by cases e) hc).bind
    intro z d hd bd hz
    apply (mul_replay hd z r hz (hr.lift bd)).bind
    intro x e he de hx
    apply (add_replay he z r (hz.lift de) ((hr.lift bd).lift de)).bind
    intro y q hq eq hy
    apply (mul_replay hq y p hy (((hv.lift bd).lift de).lift eq)).bind
    intro b j hj qj hb
    exact add_replay hj x b ((hx.lift eq).lift qj) hb

theorem fingerprints_partial {s : Builder} (hs : Allocated s) (ws mem inputs : List Val)
    (mi bi ii value pc ic mc bc : Val) (hw : ListBound ws s) (hm : ListBound mem s) (hin : ListBound inputs s)
    (hi : ValBound mi s) (hj : ValBound bi s) (hii : ValBound ii s) (hh : ValBound value s) (hc : ValBound pc s)
    (hic : ValBound ic s) (hd : ValBound mc s) (hb : ValBound bc s) :
    PartialReplay s (fingerprints ws mem inputs mi bi ii value pc ic mc bc) ListBound := by
  let k := fun n => ListBound (ws.take n) s
  have take (n : Nat) : k n := fun v hv => hw v (List.mem_of_mem_take hv)
  have three (tag : E) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
      ListBound [.constant tag,a,b] s := by
    intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · intro _ e; cases e
    · exact ha
    · exact hb
  apply (dot_partial hs _ _ (take 3) (three _ pc (.constant 1) hc (fun _ e => by cases e))).bind
  intro a d hD sd ha
  apply (dot_partial hD _ _ ((take 5).lift sd) (fun v hv => (List.mem_append.mp hv).elim
    (fun hz => (three _ ii ic hii hic v hz).lift sd) (fun hz => (hin v hz).lift sd))).bind
  intro i f hF df hi'
  apply (dot_partial hF _ _ (((take 6).lift sd).lift df) (fun v hv => (List.mem_append.mp hv).elim
    (fun hz => ((three _ mi mc hi hd v hz).lift sd).lift df) (fun hz => ((hm v hz).lift sd).lift df))).bind
  intro m q hq dq hm'
  apply (dot_partial hq _ _ ((((take 3).lift sd).lift df).lift dq)
    ((((three _ bi bc hj hb).lift sd).lift df).lift dq)).bind
  intro b e he qe hb'
  apply (add_replay he b value hb' ((((hh.lift sd).lift df).lift dq).lift qe)).partial.bind
  intro z j hJ ej hz
  apply (Replay.pure hJ ?_).partial
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact (((ha.lift df).lift dq).lift qe).lift ej
  · exact ((hi'.lift dq).lift qe).lift ej
  · exact (hm'.lift qe).lift ej
  · exact hz

end VerifierCircuit.Proof
