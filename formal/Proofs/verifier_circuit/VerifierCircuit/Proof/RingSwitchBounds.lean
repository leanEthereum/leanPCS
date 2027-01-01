module

public import VerifierCircuit.Proof.RingSwitchWalk
public import VerifierCircuit.Proof.WalkFoldAllocation
public import VerifierCircuit.Proof.WalkRoundAllocation

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

theorem frobenius8_replay {s : Builder} (hs : Allocated s) (v : Val) (n : Nat) (hv : ValBound v s) :
    Replay s (frobenius8 v n) ValBound :=
  Replay.listFold _ _ hs hv (fun _ _ _ hb _ x hx => mul_replay hb x x hx hx)

theorem ringPsi_replay {s : Builder} (hs : Allocated s) (v : Val) (g : List Val) (hv : ValBound v s)
    (hg : ListBound g s) : Replay s (ringPsi v g) ValBound := by
  let step := fun (p : Val × Val) (b : Val) => do
    let x ← p.1.add (← b.mul p.2)
    let y ← p.2.mul p.2
    return (x,y)
  have loop := forIn_fold (m := Build) step g (.constant 0,v)
  simp only [step,bind_assoc,pure_bind] at loop
  simp only [ringPsi,loop]
  let bound := fun (p : Val × Val) b => ValBound p.1 b ∧ ValBound p.2 b
  apply (Replay.listFold (f := step) g _ (P := bound) hs ⟨(fun _ e => by cases e),hv⟩ ?_).bind
  · exact fun _ _ hb _ h => Replay.pure hb h.1
  intro a hit b hb sb p hp
  apply (mul_replay hb a p.2 (valBound_grow (hg a hit) sb) hp.2).bind
  intro z d hd bd hz
  apply (add_replay hd p.1 z (hp.1.lift bd) hz).bind
  intro x e he de hx
  have hy := hp.2.lift (bd.trans de)
  apply (mul_replay he p.2 p.2 hy hy).bind
  exact fun y f hf ef h => Replay.pure hf ⟨hx.lift ef,h⟩

theorem ringCoefficients_replay {s : Builder} (hs : Allocated s) (f g : List Val) (hf : ListBound f s)
    (hg : ListBound g s) :
    Replay s (ringCoefficients f g) ListBound := by
  let step := fun (p : List Val × List Val) (fp : Val) => do
    let cs := p.1 ++ (← p.2.mapM fp.mul)
    return (cs,← p.2.mapM (frobenius8 · 1))
  have loop := forIn_fold (m := Build) step f ([],g)
  simp only [step,bind_assoc,pure_bind] at loop
  simp only [ringCoefficients,loop]
  let bound := fun (p : List Val × List Val) b => ListBound p.1 b ∧ ListBound p.2 b
  apply (Replay.listFold (f := step) f _ (P := bound) hs ⟨by intro _ h; contradiction,hg⟩ ?_).bind
  · exact fun _ _ hb _ h => Replay.pure hb h.1
  intro fp hit b hb sb pair hp
  apply (Replay.listMap pair.2 hb (fun h e => h.lift e) (fun x hx d hd bd =>
    mul_replay hd fp x (valBound_grow (hf fp hit) (sb.trans bd)) (valBound_grow (hp.2 x hx) bd))).bind
  intro xs d hd bd hx
  apply (Replay.listMap pair.2 hd (fun h e => h.lift e) (fun x h e he de =>
    frobenius8_replay he x 1 (valBound_grow (hp.2 x h) (bd.size.trans de)))).bind
  intro ys e he de hy
  exact Replay.pure he ⟨fun x h => (List.mem_append.mp h).elim (fun z => (hp.1 x z).lift (bd.trans de))
      (fun z => (hx x z).lift de),hy⟩

theorem ringTarget_replay {s : Builder} (hs : Allocated s) (slices f g : List Val)
    (hz : ListBound slices s) (hf : ListBound f s) (hg : ListBound g s) : Replay s
    (ringTarget slices f g) ValBound := by
  apply (Replay.listMap slices hs (fun h e => h.lift e) (fun z h b hb sb =>
      ringPsi_replay hb z g (valBound_grow (hz z h) sb) (listBound_grow hg sb))).bind
  intro images b hb sb hi
  let step := fun (p : Val × E) (q : Val × Nat) => do
    let z := (List.range 8).foldl (fun x _ => x*x) p.2
    let y ← polyEval images (.constant z)
    return (← p.1.add (← q.1.mul (← frobenius8 y q.2)),z)
  have loop := forIn_fold (m := Build) step f.zipIdx.reverse (.constant 0,gen)
  simp only [step,bind_assoc,pure_bind] at loop
  simp only [loop]
  apply (Replay.listFold (f := step) _ _ (P := fun p d => ValBound p.1 d) hb (fun _ e => by cases e) ?_).bind
  · exact fun _ _ hd _ h => Replay.pure hd h
  intro q hit d hd bd p hp
  have fp := hf q.1 (List.fst_mem_of_mem_zipIdx (List.mem_reverse.mp hit))
  apply (polyEval_replay hd images (listBound_grow hi bd) _ (fun _ e => by cases e)).bind
  intro y e he de hy
  apply (frobenius8_replay he y q.2 hy).bind
  intro z j hj ej hz'
  apply (mul_replay hj q.1 z (valBound_grow fp (((sb.size.trans bd).trans de.size).trans ej.size)) hz').bind
  intro x k hk jk hx
  apply (add_replay hk p.1 x (hp.lift ((de.trans ej).trans jk)) hx).bind
  exact fun _ _ h _ ht => Replay.pure h ht

end VerifierCircuit.Proof
