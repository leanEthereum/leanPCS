module

public import VerifierCircuit.Proof.ComposeCorrect
public import VerifierCircuit.Proof.WhirLast
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WhirFrontBasis

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A weight captured by the recorder may be checked in a later builder. -/
def BasisChecked (f : Weight) (b : Builder) : Prop :=
  ∀ q pt, Allocated q → b.values.size ≤ q.values.size → ListBound pt q →
    Checked q (f pt) ValBound (fun _ _ => True)

/-- A basis has returned at one point of this dimension. -/
def BasisRun (f : Weight) (n : Nat) : Prop :=
  ∃ (pt : List Val) (s : Builder) (v : Val) (t : Builder), pt.length = n ∧ (f pt).run s = some (v,t)

def BasisLaw (f : Weight) (b : Builder) : Prop :=
  BasisChecked f b ∧ ∀ q pt, Allocated q → b.values.size ≤ q.values.size → ListBound pt q →
    BasisRun f pt.length → Replay q (f pt) ValBound

private theorem ring_weight_bound {s : Builder} (r cs : List Val) (hr : ListBound r s) (hc : ListBound cs s) :
    BasisLaw (fun pt => ringWeight r pt cs) s := by
  constructor
  · intro q pt hq sq hp
    by_cases dim : r.length = pt.length
    · exact Checked.ofReplay (ringWeight_replay hq r pt cs (listBound_grow hr sq) hp (listBound_grow hc sq) dim)
        fun w base => (ringWeight_reads w base r pt cs).raw
    · constructor; intro x t run; simp [ringWeight,dim,Option.failure_eq_none] at run
  · rintro q pt hq le hp ⟨probe,b,v,t,dim,run⟩
    have aligned : r.length = probe.length := by
      by_contra bad
      simp [ringWeight,bad,Option.failure_eq_none] at run
    exact ringWeight_replay hq r pt cs (listBound_grow hr le) hp (listBound_grow hc le) (aligned.trans dim)

theorem ring_basis_stage {s t} (hs : Allocated s) (ht : Ready t s) (pt xs : List Val)
    (hp : ListBound pt s) (hx : ListBound xs s) :
    Stage s t (ringSwitch pt xs) (fun q b => ValBound q.1 b ∧ BasisLaw q.2 b) := by
  apply (samples_stage hs ht 16).bind
  intro cs u b hb sb hu hc
  simp only [List.splitAt_eq]
  have hf : ListBound (cs.take 8) b := fun x hx => hc x (List.mem_of_mem_take hx)
  have hg : ListBound (cs.drop 8) b := fun x hx => hc x (List.mem_of_mem_drop hx)
  apply (Stage.liftBuild hu (ringCoefficients_replay hb _ _ hf hg)).bind
  intro co v d hd bd hv hco
  apply (Stage.liftBuild hv (ringTarget_replay hd xs _ _ (hx.lift (sb.trans bd)) (hf.lift bd) (hg.lift bd))).bind
  intro y _ e he de h hy
  exact Stage.pure he h ⟨hy,ring_weight_bound pt co (hp.lift ((sb.trans bd).trans de)) (hco.lift de)⟩

end VerifierCircuit.Proof
