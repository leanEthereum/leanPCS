module

public import Recursion.Complete.Trace
import Recursion.Natural
public import Pi2.Complete.Algebra.Stream

/-!
# π2's honest stream, staged at its commitments

`Spec.Pi2.streamWith` hashes its label, commits to `W`, sends `W`'s root and answer and draws `α, γ` (`midWQ`),
commits to `Q`'s words (`qWordsOf`, of `α, γ`), then sends `Q`'s root and answer, draws `t` and runs the fold
(`tailQ`): **`streamWith_eq`**, so that each commitment of the honest run stands apart (the games of its openings).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open Pi2.Complete.Alg (comBytes)

/-- `W`'s words of a witness (`streamWith`'s `wWords`). -/
abbrev wWordsOf (c : Circuit) (w : Array K) : Array K :=
  subsetSums c.logN (Membership.coefficients c.logN 0 (Membership.padTo w (2 ^ c.logN)))

/-- `Q`'s shape. -/
abbrev qShapeOf (c : Circuit) : LeanPcs.Shape := ⟨(stackVars c.logN).2.1, Frame.logInvRate⟩

/-- **`Q`'s words** at `α, γ` (`streamWith`'s `h`, `q` and slots). -/
def qWordsOf (inst : Instance) (w : Array K) (alpha gamma : E) : Vector K (2 ^ (qShapeOf inst.circuit).n) :=
  let c := inst.circuit
  let spec := inst.spec
  let mm := c.logN
  let n := 2 ^ mm
  let offset := extensionOffset mm
  let wNovel := Membership.coefficients mm 0 (Membership.padTo w n)
  let sigmaNovel := Membership.coefficients mm 0 (Array.ofFn (n := n) fun i ↦ point (c.sigma.getD i.val 0))
  let kappaNovel := Membership.coefficients mm 0 (kappaValues c)
  let onD := fun (novel : Array K) ↦ Membership.values (mm + 1) offset (Membership.padTo novel (2 * n))
  let gammas := at! (powers gamma (spec.maxGamma + 1))
  let hC := limbwise (Membership.coefficients mm 0) (hValues c w alpha gammas)
  let qD := qValues spec (onD wNovel) (onD sigmaNovel) (onD kappaNovel) (limbwise onD hC) alpha gammas
  let qC := limbwise (Membership.coefficients (mm + 1) offset) qD
  stackOf (stackVars mm).2.1 (quotientWords mm hC qC)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The channel after the reads. -/
def chan0 (seed reads : Bytes) : Chan := { Chan.init seed [] with data := [] ++ reads, cursor := 0 + reads.length }

/-- **Between `W`'s and `Q`'s commitments**: `W`'s root and answer sent, `α, γ` drawn. -/
def midWQ (wc : LeanPcs.Commitment) : ChanM m (E × E) := do
  send (comBytes wc)
  let alpha ← sampleWith π
  let gamma ← sampleWith π
  return (alpha, gamma)

/-- **After `Q`'s commitment**: its root and answer sent, `t` drawn, the fold. -/
def tailQ (inst : Instance) (w : Array K) (claim reads : Bytes) (alpha gamma : E) (qc : LeanPcs.Commitment) :
    ChanM m Unit := do
  send (comBytes qc)
  let t ← sampleWith π
  foldStage π ⟨inst.spec, publicScalars inst.spec claim reads, alpha, gamma, t⟩ inst.spec.fold
    ⟨inst.circuit.logN, inst.circuit.logRow, wWordsOf inst.circuit w, (setupWords inst.circuit).toArray,
      digits t inst.circuit.logN⟩

variable [LawfulMonad m]

/-! ## A channel's runs -/

omit [LawfulMonad m] in
/-- Running a bind in `ChanM` runs `x`, then `f` unless `x` failed. -/
theorem run_bind' {α β : Type} (x : ChanM m α) (f : α → ChanM m β) (s : Chan) :
    ((x >>= f).run s).run = (x.run s).run >>= fun o ↦ match o with
      | none => pure none
      | some p => ((f p.1).run p.2).run := by
  simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨a, s'⟩ <;> rfl

theorem run_send_bind {α : Type} (b : Bytes) (f : Unit → ChanM m α) (s : Chan) :
    ((send b >>= f).run s).run = ((f ()).run { s with data := s.data ++ b, cursor := s.cursor + b.length }).run := by
  rw [run_bind']
  simp only [send, StateT.run_modify, OptionT.run_pure, pure_bind]

/-- A lifted computation bound to `f` runs it, then `f` on the same channel. -/
theorem run_liftChan_bind {α β : Type} (x : m α) (f : α → ChanM m β) (s : Chan) :
    ((liftChan x >>= f).run s).run = x >>= fun a ↦ ((f a).run s).run := by
  rw [run_bind']
  change (((monadLift x : ChanM m α)) s).run >>= _ = _
  rw [Recursion.Natural.lift_run, bind_assoc]
  simp only [pure_bind]

omit [LawfulMonad m] in
theorem run_failure {α : Type} (s : Chan) : ((failure : ChanM m α).run s).run = pure none := by
  simp only [StateT.run_failure, OptionT.run_failure]

theorem midWQ_bind {β : Type} (c : LeanPcs.Commitment) (k : E → E → ChanM m β) :
    (send (LeanPcs.digestBytes c.root ++ Pi1.scalarBytes c.oodValue) >>= fun _ ↦ sampleWith π >>= fun alpha ↦
        sampleWith π >>= fun gamma ↦ k alpha gamma) = midWQ π c >>= fun ag ↦ k ag.1 ag.2 := by
  simp only [midWQ, comBytes, bind_assoc, pure_bind]

theorem tailQ_bind {β : Type} (inst : Instance) (w : Array K) (claim reads : Bytes) (alpha gamma : E)
    (c : LeanPcs.Commitment) (b : β) :
    (send (LeanPcs.digestBytes c.root ++ Pi1.scalarBytes c.oodValue) >>= fun _ ↦ sampleWith π >>= fun t ↦
        foldStage π ⟨inst.spec, publicScalars inst.spec claim reads, alpha, gamma, t⟩ inst.spec.fold
          ⟨inst.circuit.logN, inst.circuit.logRow, wWordsOf inst.circuit w,
          (setupWords inst.circuit).toArray, digits t inst.circuit.logN⟩ >>= fun _ ↦ pure b) =
      tailQ π inst w claim reads alpha gamma c >>= fun _ ↦ pure b := by
  simp only [tailQ, comBytes, bind_assoc]

/-- **The honest stream, staged.** -/
theorem streamWith_eq (inst : Instance) (claim reads : Bytes) (w : Array K) :
    streamWith π inst claim reads w = (do
      let seed ← keccak256With π (inst.spec.fold.name ++ inst.iv ++ claim)
      match ← LeanPcs.Prover.commit π inst.circuit.witnessShape
          (stackOf inst.circuit.witnessShape.n (wWordsOf inst.circuit w)) with
      | none => pure none
      | some wCom =>
        match ← ((midWQ π wCom.commitment).run (chan0 seed reads)).run with
        | none => pure none
        | some ((alpha, gamma), c1) =>
          match ← LeanPcs.Prover.commit π (qShapeOf inst.circuit) (qWordsOf inst w alpha gamma) with
          | none => pure none
          | some qCom =>
            return ((← ((tailQ π inst w claim reads alpha gamma qCom.commitment).run c1).run).map
              fun p ↦ (p.2.data, wCom, qCom))) := by
  unfold streamWith
  refine bind_congr fun seed ↦ ?_
  simp only [run_send_bind, run_liftChan_bind, bind_assoc]
  refine bind_congr fun ow ↦ ?_
  rcases ow with _ | wCom
  · simp only [run_failure, pure_bind, Option.map_none]
  · simp only [midWQ_bind]
    rw [run_bind']
    simp only [bind_assoc]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | ⟨⟨alpha, gamma⟩, c1⟩
    · simp only [pure_bind, Option.map_none]
    · simp only [run_liftChan_bind, bind_assoc]
      refine bind_congr fun oq ↦ ?_
      rcases oq with _ | qCom
      · simp only [run_failure, pure_bind, Option.map_none]
      · dsimp only
        simp only [tailQ_bind]
        rw [run_bind']
        simp only [bind_assoc]
        refine bind_congr fun r ↦ ?_
        rcases r with _ | ⟨_, c2⟩
        · simp only [pure_bind, Option.map_none]
        · simp only [StateT.run_pure, OptionT.run_pure, pure_bind, Option.map_some]

/-- **The honest stream, staged, then a continuation.** -/
theorem streamWith_bind {β : Type} (inst : Instance) (claim reads : Bytes) (w : Array K)
    (k : Option (Bytes × LeanPcs.Prover.Committed inst.circuit.witnessShape ×
      LeanPcs.Prover.Committed (qShapeOf inst.circuit)) → m β) :
    streamWith π inst claim reads w >>= k = (do
      let seed ← keccak256With π (inst.spec.fold.name ++ inst.iv ++ claim)
      match ← LeanPcs.Prover.commit π inst.circuit.witnessShape
          (stackOf inst.circuit.witnessShape.n (wWordsOf inst.circuit w)) with
      | none => k none
      | some wCom =>
        match ← ((midWQ π wCom.commitment).run (chan0 seed reads)).run with
        | none => k none
        | some ((alpha, gamma), c1) =>
          match ← LeanPcs.Prover.commit π (qShapeOf inst.circuit) (qWordsOf inst w alpha gamma) with
          | none => k none
          | some qCom =>
            ((tailQ π inst w claim reads alpha gamma qCom.commitment).run c1).run >>= fun r ↦
              k (r.map fun p ↦ (p.2.data, wCom, qCom))) := by
  rw [streamWith_eq]
  simp only [bind_assoc]
  refine bind_congr fun seed ↦ bind_congr fun ow ↦ ?_
  rcases ow with _ | wCom
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨⟨alpha, gamma⟩, c1⟩
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun oq ↦ ?_
  rcases oq with _ | qCom
  · simp only [pure_bind]
  simp only [bind_assoc, pure_bind]

end With

end Recursion.Complete

/-- info: 'Recursion.Complete.streamWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.streamWith_eq

/-- info: 'Recursion.Complete.streamWith_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.streamWith_bind

end
