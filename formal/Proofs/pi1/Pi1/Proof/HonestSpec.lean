module

public import Pi1.Proof.HonestSpecStream
public import Pi1.Proof.Parts.Deployment

/-!
# π1's prover is the model prover

The Spec prover with the generator's witness (`Pi1.Statement.IsHonest`) is the model prover (`proveWith`) at the
generator's witness function (`generated`). Its stream is the model's (`streamWith_eq`), and `F`'s commitment, the
claims and the openings are the model's by their definitions (**`honestProve_eq`**, **`provesWith_of`**). The
generator's replays are the witness function's (**`witnessReplays_of`**).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open Spec Spec.Pi1 Pi1.Statement Security Security.Pi1
open Spec.VerifierCircuit (Circuit)

/-- The generator's witness at the capacity `cap`. -/
def generated (p : LeanVM.Semantics.LeanIsaProgram) (cap : Capacity) (i : Input) (u : Bytes) :
    Option (Array UInt64) :=
  (buildAt (LeanVM.bytecodeWords p) cap i u).map Prod.snd

/-- **The generator's replays** are those of its witness function. -/
theorem witnessReplays_of {m : Protocol} {cap : Capacity} {c : Circuit} (h : Replays m cap c) :
    WitnessReplays m c (generated m.program cap) := fun i u hs ↦ by
  obtain ⟨c', w, hb, hw⟩ := h i u hs
  exact ⟨w, by simp [generated, hb], hw⟩

/-- **The Spec prover is the model prover** at the generator's witness, at each setup of `Setup.new`. -/
theorem honestProve_eq {M : Type → Type} [Monad M] [LawfulMonad M] {p : LeanVM.Semantics.LeanIsaProgram}
    {cap : Capacity} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    (hfits : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → SetupFits s)
    (fs π : LeanVM.Semantics.KeccakState → M LeanVM.Semantics.KeccakState) (iv : Bytes) (root : Root) (i : Input) (u :
                                                                                                                    Bytes) :
    honestProve p cap c bytecode shape fs π iv root i u =
      proveWith c bytecode shape (generated p cap) fs π iv root i u := by
  rw [honestProve, proveWith]
  rcases hs : Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) with _ | s
  · rfl
  rcases hb : buildAt (LeanVM.bytecodeWords p) cap i u with _ | ⟨c', w⟩
  · simp [generated, hb]
  simp only [generated, hb, Option.map_some, Prover.prove, bind_assoc]
  rw [streamWith_eq fs π hs (hfits root s hs)]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨stream, first, second⟩
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | fixed
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨_ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, l⟩⟩⟩⟩⟩ <;> simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | o1
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | o2
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | o3 <;> simp only [pure_bind]

/-- **π1's prover is the model prover** at the generator's witness, on a deployment of π1. -/
theorem provesWith_of {m : Protocol} {cap : Capacity} {c : Circuit} {bytecode : List UInt64}
    {shape : Bytes} (hm : IsPi1 m c bytecode shape) (hh : IsHonest m cap c bytecode shape) :
    ProvesWith m c bytecode shape (generated m.program cap) := fun fs π iv root i u ↦ by
  rw [hh]
  exact honestProve_eq (fun root s hs ↦ (hm.setup root).elim fun s' h ↦ by
    obtain rfl := Option.some.inj (hs.symm.trans h.1)
    exact h.2.1) fs π iv root i u

end Pi1.Proof.Honest

end
