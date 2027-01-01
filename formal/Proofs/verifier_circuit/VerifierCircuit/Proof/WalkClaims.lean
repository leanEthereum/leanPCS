module

public import VerifierCircuit.Proof.WalkFolds
public import VerifierCircuit.Proof.WalkSumcheck
public import Spec.VerifierCircuit.Walk
public import VerifierCircuit.Proof.BusTableWalk

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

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

def columnValue (w : Word → UInt64) (c : ColumnClaim) : LeanVM.Protocol.Verifier.ColumnClaim :=
  ⟨c.column,c.point.map (eval w),eval w c.value⟩

def ColumnsBound (claims : List ColumnClaim) (s : Builder) :=
  ∀ c ∈ claims, ListBound c.point s ∧ ValBound c.value s

theorem ColumnsBound.grow {cs : List ColumnClaim} {s b : Builder} (h : ColumnsBound cs s)
    (sb : s.values.size≤b.values.size) :
    ColumnsBound cs b := fun x hx => ⟨listBound_grow (h x hx).1 sb,valBound_grow (h x hx).2 sb⟩

def tableColumns (rs : List TableEvaluations) : List ColumnClaim :=
  (LeanVM.Protocol.Verifier.globalColumnBases.zip rs).flatMap fun (base,pt,vs) => vs.zipIdx.map fun (v,k) =>
                                                                                                     ⟨base+k,pt,v⟩

theorem tableColumns_bound {s : Builder} (rs : List TableEvaluations) (h : RowsBound rs s) : ColumnsBound
    (tableColumns rs) s := by
  intro c hc
  obtain ⟨⟨base,pt,vs⟩,hit,inner⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨v,k⟩,hv,rfl⟩ := List.mem_map.mp inner
  have row := h (pt,vs) (List.of_mem_zip hit).2
  exact ⟨row.1,row.2 v (List.fst_mem_of_mem_zipIdx hv)⟩

end VerifierCircuit.Proof
