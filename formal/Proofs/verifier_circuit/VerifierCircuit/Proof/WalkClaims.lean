module

public import VerifierCircuit.Proof.WalkFolds
public import VerifierCircuit.Proof.WalkSumcheck
public import LeanPCS.Spec.VerifierCircuit.Walk

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile

def WeightReads (w : Word → UInt64) (f : Weight) (g : List E → E) :=
  ∀ xs, Reads w (f xs) (fun v => eval w v = g (xs.map (eval w)))

def WalkRel {α β : Type} (w : Word → UInt64) (f : Walk α) (p : VerifierProgram β) (R : α → β → Prop) :=
  ∀ t, Reads w (f.run t) (fun (a,u) => ∃ b, FrontRun w t u p b ∧ R a b)

theorem WalkReads.bindRel {α β γ δ : Type} {w : Word → UInt64} {f : Walk α} {g : α → Walk β}
    {p : VerifierProgram γ} {k : γ → VerifierProgram δ} {v : α → γ} {R : β → δ → Prop}
    (hf : WalkReads w f p v) (hg : ∀ a, WalkRel w (g a) (k (v a)) R) :
    WalkRel w (f >>= g) (p >>= k) R := by
  intro t
  rw [StateT.run_bind]
  apply (hf t).bind (Q := fun au bv => ∃ y, FrontRun w au.2 bv.2 (k (v au.1)) y ∧ R bv.1 y)
  · rintro ⟨a,u⟩; exact hg a u
  · rintro ⟨a,u⟩ ⟨b,v⟩ h₁ ⟨y,h₂,hy⟩
    exact ⟨y,h₁.bind h₂,hy⟩

theorem WalkRel.ret {α β : Type} {w : Word → UInt64} {a : α} {b : β} {R : α → β → Prop} (h : R a b) :
    WalkRel w (pure a) (pure b) R := fun t => Reads.pure w (a,t) ⟨b,FrontRun.pure w t b,h⟩

def columnValue (w : Word → UInt64) (c : ColumnClaim) : Spec.Verifier.ColumnClaim :=
  ⟨c.column,c.point.map (eval w),eval w c.value⟩

def publicColumns (l : Spec.Verifier.Layout) (input : Digest) (before : List ColumnClaim) :
    Walk (List ColumnClaim) := do
  let r ← Transcript.sample
  let pt := r :: List.replicate ((l.placement Spec.Verifier.memory0).variableCount-1) (.constant 0)
  let ws := input.map Val.ofWord
  let z := Val.constant 0
  let mut claims := before
  for ((a,b),col) in [(ws[0],ws[2]),(ws[1],ws[3]),(z,z)].zipIdx do
    claims := claims ++ [⟨col,pt,← multilinearEval [a,b] [r]⟩]
  return claims

theorem publicColumns_stock (w : Word → UInt64) (base : BaseWords w) (l : Spec.Verifier.Layout)
    (input : Digest) (before : List ColumnClaim) : WalkReads w (publicColumns l input before)
    (do let cs ← Spec.Verifier.publicInputPhase l (input.map w); pure (before.map (columnValue w) ++ cs))
    (List.map (columnValue w)) := by
  have one (i : Word) : eval w (.ofWord i) = ofK (K.ofLane (w i)) := by
    simp [eval,Val.ofWord,Val.fromLimbs,readExt,base.zero]; rfl
  change WalkReads w (publicColumns l input before) (VerifierProgram.sampleChallenge >>= _) _
  apply (sample_stock w base.zero base.one).bind
  intro r
  let ws := input.map Val.ofWord
  let z := Val.constant 0
  let mle := fun (a b : Val) => Spec.Verifier.multilinearEval [eval w a,eval w b] [eval w r]
  let pt := r :: List.replicate ((l.placement Spec.Verifier.memory0).variableCount-1) z
  let col := fun k v => (⟨k,pt.map (eval w),v⟩ : Spec.Verifier.ColumnClaim)
  have vals (a b : Val) : Reads w (multilinearEval [a,b] [r]) (fun v => eval w v = mle a b) :=
    multilinearEval_reads w base.oneExt base.zeroExt _ _
  simp only [List.zipIdx_cons,List.zipIdx_nil,List.forIn_cons,List.forIn_nil,bind_assoc,pure_bind]
  let out (a b c : E) := before.map (columnValue w) ++ [col 0 a,col 1 b,col 2 c]
  suffices step : WalkReads w _ (pure (out (mle ws[0] ws[2]) (mle ws[1] ws[3]) (mle z z))) (List.map (columnValue w)) by
    convert step using 2
    simp [out,col,pt,z,mle,ws,one,digestHalves,E.limb,Spec.Verifier.memory0,Spec.Verifier.memory1,Spec.Verifier.memory2]
    rfl
  apply WalkReads.letValue (fun a => pure (out a (mle ws[1] ws[3]) (mle z z))) (vals ws[0] ws[2])
  intro a
  apply WalkReads.letValue (fun b => pure (out (eval w a) b (mle z z))) (vals ws[1] ws[3])
  intro b
  apply WalkReads.letValue (fun c => pure (out (eval w a) (eval w b) c)) (vals z z)
  intro c
  apply WalkReads.ret
  simp [out,col,columnValue,pt,z]

end VerifierCircuit.Proof
