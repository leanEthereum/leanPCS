module

public import VerifierCircuit.Proof.Sponge
public import Spec.Verifier.Lib

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile

abbrev stockRun {α : Type} := @run Id _ keccakF1600 α

theorem stockRun_bind {α β : Type} (p : VerifierProgram α) (k : α → VerifierProgram β)
    (s : VerifierProgramState) : stockRun (p >>= k) s =
      (stockRun p s).bind (fun (a,u) => stockRun (k a) u) := by
  change stockRun (p.bind k) s = _
  induction p generalizing s with
  | ret => rfl
  | fail => rfl
  | read f ih =>
    simp only [stockRun, VerifierProgram.bind, run]
    split <;> first | exact ih _ _ | rfl
  | sample f ih => exact ih _ _
  | grind n p ih =>
    simp only [stockRun, VerifierProgram.bind, run]
    split
    · simp only [bind]
      split <;> first | exact ih _ | rfl
    · rfl
  | commit h w p ih =>
    simp only [stockRun, VerifierProgram.bind, run]
    split <;> first | exact ih _ | rfl
  | query i ps f ih =>
    simp only [stockRun, VerifierProgram.bind, run]
    split
    · simp only [bind]
      split <;> first | exact ih _ _ | rfl
    · rfl

abbrev Roots := List (Digest256 × Nat × Nat)

def stockState (w : Word → UInt64) (t : Transcript) (proof : Bytes) (roots : Roots) (log : Read) :
    VerifierProgramState := ⟨readSponge w t.sponge, proof, roots, log⟩

def frontBytes (w : Word → UInt64) (cells : List Word) : Bytes := cells.flatMap (wordBytes ∘ w)

/-- The same front prefix works for every unopened suffix and earlier history. -/
def FrontRun {β : Type} (w : Word → UInt64) (t u : Transcript) (p : VerifierProgram β) (b : β) : Prop :=
  ∃ cells scalars, u.front.toList = t.front.toList ++ cells ∧
    ∀ rest roots log, stockRun p (stockState w t (frontBytes w cells ++ rest) roots log) =
      some (b, stockState w u rest roots {log with scalars := log.scalars ++ scalars})

def WalkReads {α β : Type} (w : Word → UInt64) (f : Walk α) (p : VerifierProgram β) (value : α → β) : Prop :=
  ∀ t, Reads w (f.run t) (fun (a,u) => FrontRun w t u p (value a))

theorem FrontRun.pure {α : Type} (w : Word → UInt64) (t : Transcript) (a : α) :
    FrontRun w t t
    (pure a)
    a := ⟨[],[],by simp,
        by intro rest roots log; simp only [frontBytes, List.flatMap_nil, List.nil_append, List.append_nil]; rfl⟩

theorem FrontRun.bind {α β : Type} {w : Word → UInt64} {t u q : Transcript}
    {p : VerifierProgram α} {k : α → VerifierProgram β} {a : α} {b : β}
    (hp : FrontRun w t u p a) (hk : FrontRun w u q (k a) b) : FrontRun w t q (p >>= k) b := by
  obtain ⟨xs,as,hu,hp⟩ := hp
  obtain ⟨ys,bs,hq,hk⟩ := hk
  refine ⟨xs ++ ys, as ++ bs, by simp [hq,hu], ?_⟩
  intro rest roots log
  rw [stockRun_bind]
  simp only [frontBytes, List.flatMap_append, List.append_assoc] at hp hk ⊢
  rw [hp, Option.bind_some]
  simpa only [List.append_assoc] using hk rest roots {log with scalars := log.scalars ++ as}

theorem WalkReads.bind {α β γ δ : Type} {w : Word → UInt64} {f : Walk α} {g : α → Walk β}
    {p : VerifierProgram γ} {k : γ → VerifierProgram δ} {value : α → γ} {out : β → δ}
    (hf : WalkReads w f p value) (hg : ∀ a, WalkReads w (g a) (k (value a)) out) :
    WalkReads w (f >>= g) (p >>= k) out := by
  intro t
  rw [StateT.run_bind]
  apply (hf t).bind (Q := fun au bv => FrontRun w au.2 bv.2 (k (value au.1)) (out bv.1))
  · rintro ⟨a,u⟩; exact hg a u
  · rintro ⟨a,u⟩ ⟨b,v⟩ h₁ h₂; exact h₁.bind h₂

theorem WalkReads.pure {α β : Type} (w : Word → UInt64) (a : α) (value : α → β) :
    WalkReads w (pure a) (pure (value a)) value :=
  fun t => Reads.pure w (a,t) (FrontRun.pure w t (value a))

theorem WalkReads.lift {α β : Type} {w : Word → UInt64} {f : Build α} {value : α → β} {b : β}
    (hf : Reads w f (fun a => value a = b)) : WalkReads w (liftM f) (Pure.pure b) value := by
  intro t
  change Reads w (f >>= fun a => Pure.pure (a,t)) _
  apply hf.bind (fun a => Reads.pure w _ (P := (· = (a,t))) rfl)
  rintro a _ ha rfl
  rw [← ha]
  exact FrontRun.pure w t _

end VerifierCircuit.Proof
