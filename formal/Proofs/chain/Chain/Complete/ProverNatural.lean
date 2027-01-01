module

public import Chain.Complete.Defs
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Honest
public import Chain.Natural

/-!
# π2's honest prover through a monad morphism

`Spec.Pi2.proveWith` is written over a permutation `π` in any monad, through the channel's monad (`send`, the
commitments lifted into it, `sampleWith`). A monad morphism `φ` commutes with it (`proveWith_natural`): with
`Chain.Natural`'s channel morphism (`chanMap`), and leanPCS's prover's own (`LeanPcs.Natural`).
-/

@[expose] public section

namespace Chain.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Chain.Natural
open LeanPcs.Field
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization
  Recursion.Natural LeanPcs.Field

section Morphism

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

omit [LawfulMonad m] [LawfulMonad n] in
include hpure in
theorem chanMap_send (bytes : Bytes) : chanMap φ (send (m := m) bytes) = send bytes :=
  chan_ext fun _ ↦ hpure (some (PUnit.unit, _))

include hpure hbind in
theorem chanMap_liftChan {α : Type} (x : m α) : chanMap φ (liftChan (m := m) x) = liftChan (φ x) :=
  chanMap_lift φ hpure hbind x

include hpure hbind in
omit [LawfulMonad m] [LawfulMonad n] in
theorem chanMap_forIn {α β : Type} (f : α → β → ChanM m (ForInStep β)) (l : List α) (b : β) :
    chanMap φ (forIn l b f) = forIn l b fun a b ↦ chanMap φ (f a b) :=
  PcsUse.Honest.forIn_natural (chanMap φ) (chanMap_pure φ hpure) (chanMap_bind φ hpure hbind) f l b

include hpure hbind in
theorem chanMap_foldStage (y : BlockInputs) (fold : Fold) (x : FoldInputs) :
    chanMap φ (foldStage (m := m) π y fold x) = foldStage (fun y ↦ φ (π y)) y fold x := by
  cases fold
  · simp only [foldStage, valuesStage, chanMap_bind φ hpure hbind, chanMap_forIn φ hpure hbind,
      chanMap_send φ hpure, chanMap_sampleWith φ hpure hbind, chanMap_pure φ hpure]
  · simp only [foldStage, blockStage, chanMap_bind φ hpure hbind, chanMap_forIn φ hpure hbind,
      chanMap_send φ hpure, chanMap_sampleWith φ hpure hbind, chanMap_pure φ hpure]

omit [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] in
/-- The channel's run read through `φ`. -/
theorem run_chanMap {α : Type} (x : ChanM m α) (s : Chan) : φ (x.run s).run = ((chanMap φ x).run s).run := rfl

include hpure hbind in
/-- **The honest stream through a monad morphism.** -/
theorem streamWith_natural (inst : Instance) (claim reads : Bytes) (w : Array K) :
    φ (streamWith π inst claim reads w) = streamWith (fun y ↦ φ (π y)) inst claim reads w := by
  unfold streamWith
  simp only [hbind, hpure, Spec.Transcript.seedWith, PcsUse.chainStateWith_natural φ hpure hbind]
  refine bind_congr fun seed ↦ ?_
  rw [run_chanMap φ]
  refine congrArg (fun (x : ChanM n (Spec.LeanPcs.Prover.Committed inst.circuit.witnessShape ×
      Spec.LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1⟩)) ↦
    OptionT.run (StateT.run x (Chan.init seed [])) >>= fun a ↦
      pure (Option.map (fun y ↦ (y.2.data, y.1.1, y.1.2)) a)) ?_
  simp only [chanMap_bind φ hpure hbind, chanMap_send φ hpure, chanMap_liftChan φ hpure hbind,
    LeanPcs.Natural.commit_natural φ hpure hbind]
  refine bind_congr fun _ ↦ bind_congr fun o ↦ ?_
  rcases o with _ | wCom
  · exact chanMap_failure φ hpure
  · simp only [chanMap_bind φ hpure hbind, chanMap_send φ hpure, chanMap_liftChan φ hpure hbind,
      LeanPcs.Natural.commit_natural φ hpure hbind, chanMap_samplePairWith φ hpure hbind]
    refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun o ↦ ?_
    rcases o with _ | qCom
    · exact chanMap_failure φ hpure
    · simp only [chanMap_bind φ hpure hbind, chanMap_send φ hpure, chanMap_sampleWith φ hpure hbind,
        chanMap_foldStage φ hpure hbind, chanMap_pure φ hpure]

include hpure hbind in
/-- **The honest prover on a witness through a monad morphism.** -/
theorem proveWitnessWith_natural (inst : Instance) (claim reads : Bytes) (w : Array K) :
    φ (proveWitnessWith π inst claim reads w) = proveWitnessWith (fun y ↦ φ (π y)) inst claim reads w := by
  unfold proveWitnessWith
  rw [hbind, streamWith_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨stream, wCom, qCom⟩
  · exact hpure _
  · simp only
    rw [hbind, verifyWith_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | reduced
    · exact hpure _
    · simp only
      rw [hbind, LeanPcs.Natural.commit_natural φ hpure hbind]
      refine bind_congr fun s ↦ ?_
      rcases s with _ | sCom
      · exact hpure _
      · simp only
        rw [hbind, LeanPcs.Natural.prove_natural φ hpure hbind]
        refine bind_congr fun a ↦ ?_
        rcases a with _ | pw
        · exact hpure _
        · simp only
          rw [hbind, LeanPcs.Natural.prove_natural φ hpure hbind]
          refine bind_congr fun b ↦ ?_
          rcases b with _ | ps
          · exact hpure _
          · simp only
            rw [hbind, LeanPcs.Natural.prove_natural φ hpure hbind]
            refine bind_congr fun c ↦ ?_
            rcases c with _ | pq
            · exact hpure _
            · exact hpure _

include hpure hbind in
/-- **The honest prover through a monad morphism.** -/
theorem proveWith_natural (inst : Instance) (plan : Plan) (claim innerStream : Bytes) :
    φ (proveWith π inst plan claim innerStream) = proveWith (fun y ↦ φ (π y)) inst plan claim innerStream := by
  unfold proveWith
  split
  · exact hpure _
  · exact proveWitnessWith_natural φ hpure hbind π _ _ _ _

end Morphism

end Chain.Complete

end
