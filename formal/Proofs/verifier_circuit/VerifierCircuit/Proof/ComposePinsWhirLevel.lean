module

public import VerifierCircuit.Proof.ComposePinsWhirRead

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Whir

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

section
variable {s t : Builder} {tr u : Transcript}

theorem Ends.option {α : Type} (o : Option α) : Ends s (liftM o : Build α) (fun x t => o = some x ∧ t = s) :=
  ⟨fun {x t} h => by cases o <;> cases h; exact ⟨rfl,rfl⟩⟩

theorem WEnds.foldl {α β : Type} (xs : List α) (init : β) (f : β → α → Walk β)
    (I : List α → β → Transcript → Builder → Prop) (h0 : I [] init tr s)
    (step : ∀ pre x rest b u q, xs = pre ++ x :: rest → I pre b u q → WEnds q u (f b x) (I (pre ++ [x]))) :
    WEnds s tr (xs.foldlM f init) (I xs) := by
  suffices h : ∀ ys pre b u q, xs = pre ++ ys → I pre b u q → WEnds q u (ys.foldlM f b) (I (pre ++ ys)) by
    simpa using h xs [] init tr s rfl h0
  intro ys
  induction ys with
  | nil => intro pre b u q _ hb; rw [List.append_nil]; exact WEnds.pure hb
  | cons x ys ih =>
    intro pre b u q hxs hb
    rw [List.foldlM_cons]
    refine (step pre x ys b u q hxs hb).bind fun c v r hc => ?_
    simpa using ih (pre ++ [x]) c v r (by simp [hxs]) hc

end

end VerifierCircuit.Proof.Pins.Whir
