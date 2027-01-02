module

public import VerifierCircuit.Proof.RingSwitchWalk
public import VerifierCircuit.Proof.WalkFoldAllocation
public import VerifierCircuit.Proof.WalkRoundAllocation

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Iterated squaring preserves the value bound. -/
theorem ReplayRules.frobenius8Bound {I : Builder → Prop} (r : ReplayRules I)
    {s : Builder} (hs : I s) (v : Val) (n : Nat) (hv : ValBound v s) :
    r.run s (frobenius8 v n) ValBound :=
  r.listFold _ _ hs hv (fun _ _ _ hb _ x hx => r.mul hb x x hx hx)

theorem frobenius8_replay {s : Builder} (hs : Allocated s) (v : Val) (n : Nat) (hv : ValBound v s) :
    Replay s (frobenius8 v n) ValBound :=
  allocationRules.frobenius8Bound hs v n hv

/-- The ring image of a bounded value is bounded. -/
theorem ReplayRules.ringPsi {I : Builder → Prop} (r : ReplayRules I)
    {s : Builder} (hs : I s) (v : Val) (g : List Val) (hv : ValBound v s)
    (hg : ListBound g s) : r.run s (ringPsi v g) ValBound := by
  let step := fun (p : Val × Val) (b : Val) => do
    let x ← p.1.add (← b.mul p.2)
    let y ← p.2.mul p.2
    return (x,y)
  have loop := forIn_fold (m := Build) step g (.constant 0,v)
  simp only [step,bind_assoc,pure_bind] at loop
  simp only [Spec.VerifierCircuit.ringPsi,loop]
  let bound := fun (p : Val × Val) b => ValBound p.1 b ∧ ValBound p.2 b
  apply r.bind (r.listFold (f := step) g _ (P := bound) hs ⟨(fun _ e => by cases e),hv⟩ ?_)
  · exact fun _ _ hb _ h => r.pure hb h.1
  intro a hit b hb sb p hp
  apply r.bind (r.mul hb a p.2 (valBound_grow (hg a hit) sb) hp.2)
  intro z d hd bd hz
  apply r.bind (r.add hd p.1 z (hp.1.lift bd) hz)
  intro x e he de hx
  have hy := hp.2.lift (bd.trans de)
  apply r.bind (r.mul he p.2 p.2 hy hy)
  exact fun y f hf ef h => r.pure hf ⟨hx.lift ef,h⟩

theorem ringPsi_replay {s : Builder} (hs : Allocated s) (v : Val) (g : List Val) (hv : ValBound v s)
    (hg : ListBound g s) : Replay s (ringPsi v g) ValBound :=
  allocationRules.ringPsi hs v g hv hg

/-- Ring coefficients of bounded challenges are bounded. -/
theorem ReplayRules.ringCoefficients {I : Builder → Prop} (r : ReplayRules I)
    {s : Builder} (hs : I s) (f g : List Val) (hf : ListBound f s)
    (hg : ListBound g s) :
    r.run s (ringCoefficients f g) ListBound := by
  let step := fun (p : List Val × List Val) (fp : Val) => do
    let cs := p.1 ++ (← p.2.mapM fp.mul)
    return (cs,← p.2.mapM (frobenius8 · 1))
  have loop := forIn_fold (m := Build) step f ([],g)
  simp only [step,bind_assoc,pure_bind] at loop
  simp only [Spec.VerifierCircuit.ringCoefficients,loop]
  let bound := fun (p : List Val × List Val) b => ListBound p.1 b ∧ ListBound p.2 b
  apply r.bind (r.listFold (f := step) f _ (P := bound) hs ⟨by intro _ h; contradiction,hg⟩ ?_)
  · exact fun _ _ hb _ h => r.pure hb h.1
  intro fp hit b hb sb pair hp
  apply r.bind (r.listMap pair.2 hb (fun h e => h.lift e) (fun x hx d hd bd =>
    r.mul hd fp x (valBound_grow (hf fp hit) (sb.trans bd)) (valBound_grow (hp.2 x hx) bd)))
  intro xs d hd bd hx
  apply r.bind (r.listMap pair.2 hd (fun h e => h.lift e) (fun x h e he de =>
    r.frobenius8Bound he x 1 (valBound_grow (hp.2 x h) (bd.size.trans de))))
  intro ys e he de hy
  exact r.pure he ⟨fun x h => (List.mem_append.mp h).elim (fun z => (hp.1 x z).lift (bd.trans de))
      (fun z => (hx x z).lift de),hy⟩

theorem ringCoefficients_replay {s : Builder} (hs : Allocated s) (f g : List Val) (hf : ListBound f s)
    (hg : ListBound g s) :
    Replay s (ringCoefficients f g) ListBound :=
  allocationRules.ringCoefficients hs f g hf hg

/-- The ring target is bounded whenever polynomial evaluation preserves the value bound. -/
theorem ReplayRules.ringTarget {I : Builder → Prop} (r : ReplayRules I)
    (poly : ∀ {s : Builder}, I s → ∀ xs, ListBound xs s → ∀ z, ValBound z s → r.run s (polyEval xs z) ValBound)
    {s : Builder} (hs : I s) (slices f g : List Val)
    (hz : ListBound slices s) (hf : ListBound f s) (hg : ListBound g s) : r.run s
    (ringTarget slices f g) ValBound := by
  apply r.bind (r.listMap slices hs (fun h e => h.lift e) (fun z h b hb sb =>
      r.ringPsi hb z g (valBound_grow (hz z h) sb) (listBound_grow hg sb)))
  intro images b hb sb hi
  let step := fun (p : Val × E) (q : Val × Nat) => do
    let z := (List.range 8).foldl (fun x _ => x*x) p.2
    let y ← polyEval images (.constant z)
    return (← p.1.add (← q.1.mul (← frobenius8 y q.2)),z)
  have loop := forIn_fold (m := Build) step f.zipIdx.reverse (.constant 0,gen)
  simp only [step,bind_assoc,pure_bind] at loop
  simp only [loop]
  apply r.bind (r.listFold (f := step) _ _ (P := fun p d => ValBound p.1 d) hb (fun _ e => by cases e) ?_)
  · exact fun _ _ hd _ h => r.pure hd h
  intro q hit d hd bd p hp
  have fp := hf q.1 (List.fst_mem_of_mem_zipIdx (List.mem_reverse.mp hit))
  apply r.bind (poly hd images (listBound_grow hi bd) _ (fun _ e => by cases e))
  intro y e he de hy
  apply r.bind (r.frobenius8Bound he y q.2 hy)
  intro z j hj ej hz'
  apply r.bind (r.mul hj q.1 z (valBound_grow fp (((sb.size.trans bd).trans de.size).trans ej.size)) hz')
  intro x k hk jk hx
  apply r.bind (r.add hk p.1 x (hp.lift ((de.trans ej).trans jk)) hx)
  exact fun _ _ h _ ht => r.pure h ht

theorem ringTarget_replay {s : Builder} (hs : Allocated s) (slices f g : List Val)
    (hz : ListBound slices s) (hf : ListBound f s) (hg : ListBound g s) : Replay s
    (ringTarget slices f g) ValBound :=
  allocationRules.ringTarget @polyEval_replay hs slices f g hz hf hg

end VerifierCircuit.Proof
