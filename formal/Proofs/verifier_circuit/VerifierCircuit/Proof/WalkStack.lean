module

public import VerifierCircuit.Proof.RingSwitchWalk
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

def stockBatch (bs : List Spec.Verifier.StackClaim) : VerifierProgram (E × (List E → E)) := do
  VerifierProgram.require (bs.length ≤ Spec.Verifier.maxStackedClaims)
  let scales := Spec.Verifier.powers (← VerifierProgram.sampleChallenge) bs.length
  return (Spec.Verifier.dot scales (bs.map Prod.snd), fun x => Spec.Verifier.dot scales (bs.map (fun b => b.1 x)))

def bytecodeExpose (v : Val) : Build Ext := do
  let limbs ← v.limbs
  for i in limbs do Word.expose i
  return limbs

theorem bytecodeExpose_reads (w : Word → UInt64) (h : BaseWords w) (v : Val) :
    Reads w (bytecodeExpose v) (fun e => readExt w e = eval w v) := by
  apply (limbs_reads w h.oneExt v).bind (Q := fun e out => out = e)
  · intro e
    let step := fun (i : Word) (_ : PUnit) => do Word.expose i; pure (.yield PUnit.unit : ForInStep PUnit)
    change Reads w (do let _ ← forIn e.toArray PUnit.unit step; pure e) _
    rw [← Array.forIn_toList]
    have go (xs : List Word) : Reads w (do let _ ← forIn xs PUnit.unit step; pure e) (· = e) := by
      induction xs with
      | nil => exact Reads.pure w _ rfl
      | cons i xs ih =>
        simp only [List.forIn_cons,step,bind_assoc,pure_bind]
        have ex : Reads w (Word.expose i) (fun _ => True) := by
          constructor
          rintro s _ _ ⟨⟩ raw
          exact ⟨raw,trivial⟩
        exact ex.bind (fun _ => ih) (fun _ _ _ hy => hy)
    exact go _
  · rintro e _ he rfl; exact he

theorem stockBatch_whir (n rate : Nat) (cs : List Spec.Verifier.StackClaim) :
    (do let (target,basis) ← stockBatch cs; Spec.Verifier.verifyWhir n rate target basis) =
      Spec.Verifier.verifyStackedOpening n rate cs := by
  unfold stockBatch Spec.Verifier.verifyStackedOpening VerifierProgram.require
  split <;> rfl

end VerifierCircuit.Proof
