module

public import Recursion.Complete.ProverNatural
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Honest

/-!
# The recursion's completeness experiment, traced

`Security.Recursion.completenessExperiment` returns the choice, the verdict and whether π1's honest run failed on its
own. The traced experiment (`expT`) is the same computation, the frame checked by `checkTWith` (π2's verifier with
the head it draws, `verifyTWith`: `α, γ, t`), returning besides whether π2's proof was made, the head the check drew
and π2's circuit (`expT_eq`). After the setup and the adversary, its honest part is a computation of forward calls
(`honestF`): π1's prover (its Fiat–Shamir Keccak-f[1600] itself), π2's prover, the frame check.
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics Recursion.Natural
open Security.Recursion
open PcsUse.Honest (FComp fwdF embed evalAt embed_pure embed_bind embed_fwdF)

/-! ## π2's verifier, its head returned -/

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The reduction's head** (`reduceAnyWith`'s reads and draws up to `t`). -/
def headWith (spec : VerifierSpec) (statement : List E) : ChanM m Head := do
  let p ← readPublic spec.reads statement
  let wr ← nextRoot
  let witnessOod ← nextScalar
  let alpha ← sampleWith π
  let gamma ← sampleWith π
  let qr ← nextRoot
  let quotientOod ← nextScalar
  let t ← sampleWith π
  return ⟨p.1, p.2.1, p.2.2, wr.2, qr.2, witnessOod, quotientOod, alpha, gamma, t⟩

/-- **The reduction after `t`**, by the fold. -/
def tailWith (spec : VerifierSpec) (head : Head) : ChanM m Reduced :=
  match spec.fold with
  | .values => reduceValuesWith π spec head
  | .block => reduceBlockWith π spec head

/-- **π2's verifier, its head returned** (`Instance.verifyWith`). -/
def verifyTWith (inst : Instance) (claim stream : Bytes) : m (Option (Head × Reduced)) := do
  match Spec.Pi2.publicInputOf claim with
  | none => return none
  | some publicInput =>
    let seed ← keccak256With π (inst.spec.fold.name ++ inst.iv ++ claim)
    let run : ChanM m (Head × Reduced) := do
      let head ← headWith π inst.spec (statementWords publicInput)
      let reduced ← tailWith π inst.spec head
      finish
      return (head, reduced)
    return (← (run.run (Chan.init seed stream)).run).map fun p ↦ p.1

/-- **The frame check, traced** (`Security.Recursion.accepts`): the head π2's verifier drew if it reduced, and the
verdict. -/
def checkTWith (d : Spec.Recursion.Deployment) (st : Setup) (att : Security.Frame.Attempt) : m (Option Head × Bool) :=
  match Frame.piopInput att.data, Frame.statement att.data with
  | some input, some statement => do
    match ← verifyTWith π (instanceAt d st) (input.take claimBytesLen) (input.drop claimBytesLen) with
    | none => pure (none, false)
    | some (head, reduced) =>
      if statementOf (instanceAt d st) reduced = statement then do
        let b ← Frame.blockProvesWith π (fun c ↦ pure (Frame.pcsStatement c)) statement att.openings
        pure (some head, b)
      else pure (some head, false)
  | _, _ => pure (none, false)

variable [LawfulMonad m]

theorem reduceAnyWith_eq (spec : VerifierSpec) (statement : List E) :
    reduceAnyWith π spec statement = headWith π spec statement >>= tailWith π spec := by
  unfold reduceAnyWith headWith tailWith
  simp only [bind_assoc, pure_bind]
  rfl

/-- A channel's run, mapped. -/
theorem run_map_chan {α β : Type} (f : α → β) (x : ChanM m α) (s : Chan) :
    ((f <$> x).run s).run = (·.map fun p ↦ (f p.1, p.2)) <$> (x.run s).run := by
  simp only [StateT.run_map, OptionT.run_map]

/-- π2's verifier is `verifyTWith` with the head dropped. -/
theorem verifyWith_eq (inst : Instance) (claim stream : Bytes) :
    inst.verifyWith π claim stream = (·.map Prod.snd) <$> verifyTWith π inst claim stream := by
  unfold Instance.verifyWith verifyTWith
  cases h : Spec.Pi2.publicInputOf claim with
  | none => simp
  | some publicInput =>
    simp only [map_bind]
    refine bind_congr fun seed ↦ ?_
    have e : (do
        let reduced ← reduceAnyWith π inst.spec (statementWords publicInput)
        finish
        return reduced : ChanM m Reduced) = Prod.snd <$> (do
        let head ← headWith π inst.spec (statementWords publicInput)
        let reduced ← tailWith π inst.spec head
        finish
        return (head, reduced) : ChanM m (Head × Reduced)) := by
      simp only [reduceAnyWith_eq, bind_assoc, map_bind, map_pure]
    rw [e, run_map_chan, bind_map_left]
    simp only [map_pure, Option.map_map]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | ⟨⟨hd, r⟩, c⟩ <;> rfl

end With

/-- **The frame check is the traced check's verdict.** -/
theorem accepts_eq (d : Spec.Recursion.Deployment) (st : Setup) (att : Security.Frame.Attempt) :
    accepts d st att = Prod.snd <$> checkTWith Rpm.queryPermutation d st att := by
  unfold accepts Security.Frame.frameAccepts checkTWith
  cases h1 : Frame.piopInput att.data with
  | none => simp only [map_pure]
  | some input =>
    cases h2 : Frame.statement att.data with
    | none => simp only [map_pure]
    | some statement =>
      simp only [piop, reduceOf, verifyWith_eq, bind_map_left, map_bind, Functor.map_map]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ⟨head, reduced⟩
      · simp only [Option.map_none, map_pure]
      · simp only [Option.map_some]
        by_cases hr : statementOf (instanceAt d st) reduced = statement
        · simp only [hr, ↓reduceIte, map_bind, map_pure, bind_pure]
          rfl
        · simp only [hr, ↓reduceIte, map_pure]

/-! ## Through a monad morphism -/

section Morphism

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind in
theorem chanMap_headWith (spec : VerifierSpec) (statement : List E) :
    chanMap φ (headWith (m := m) π spec statement) = headWith (fun x ↦ φ (π x)) spec statement := by
  unfold headWith
  simp only [chanMap_bind φ hpure hbind, chanMap_readPublic φ hpure hbind, chanMap_nextRoot φ hpure hbind,
    chanMap_nextScalar φ hpure hbind, chanMap_sampleWith φ hpure hbind, chanMap_pure φ hpure]

include hpure hbind in
theorem chanMap_tailWith (spec : VerifierSpec) (head : Head) :
    chanMap φ (tailWith (m := m) π spec head) = tailWith (fun x ↦ φ (π x)) spec head := by
  unfold tailWith
  split
  · exact chanMap_reduceValuesWith φ hpure hbind π spec head
  · exact chanMap_reduceBlockWith φ hpure hbind π spec head

include hpure hbind in
theorem verifyTWith_natural (inst : Instance) (claim stream : Bytes) :
    φ (verifyTWith π inst claim stream) = verifyTWith (fun x ↦ φ (π x)) inst claim stream := by
  unfold verifyTWith
  split
  · exact hpure _
  · rename_i publicInput _
    rw [hbind, PcsUse.keccak256With_natural φ hpure hbind]
    refine bind_congr fun seed ↦ ?_
    rw [hbind, run_chanMap φ]
    have hmap : chanMap φ (do
        let head ← headWith π inst.spec (statementWords publicInput)
        let reduced ← tailWith π inst.spec head
        finish
        return (head, reduced) : ChanM m (Head × Reduced)) = (do
        let head ← headWith (fun x ↦ φ (π x)) inst.spec (statementWords publicInput)
        let reduced ← tailWith (fun x ↦ φ (π x)) inst.spec head
        finish
        return (head, reduced) : ChanM n (Head × Reduced)) := by
      simp only [chanMap_bind φ hpure hbind, chanMap_headWith φ hpure hbind, chanMap_tailWith φ hpure hbind,
        chanMap_finish φ hpure hbind, chanMap_pure φ hpure]
    rw [hmap]
    exact bind_congr fun _ ↦ hpure _

include hpure hbind in
/-- The traced frame check commutes with a monad morphism. -/
theorem checkTWith_natural (d : Spec.Recursion.Deployment) (st : Setup) (att : Security.Frame.Attempt) :
    φ (checkTWith π d st att) = checkTWith (fun x ↦ φ (π x)) d st att := by
  unfold checkTWith
  split
  · rw [hbind, verifyTWith_natural φ hpure hbind]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | ⟨head, reduced⟩
    · exact hpure _
    · simp only
      split
      · rw [hbind, PcsUse.Honest.blockProvesWith_natural φ hpure hbind]
        simp only [hpure]
      · exact hpure _
  · exact hpure _

end Morphism

/-! ## The traced experiment -/

/-- **The traced outcome**: the choice, the verdict, whether π1's honest run failed on its own, whether π2's proof was
made, the head the frame check drew, π2's circuit. -/
structure TOut where
  choice : CompletenessChoice
  accepted : Bool
  pi1Fails : Bool
  made : Bool
  head : Option Head
  circuit : Circuit

/-- π1's honest run fails on its own (`completenessExperiment`'s `pi1Fails`). -/
def pi1FailsOf (d : Spec.Recursion.Deployment) (st : Setup) (choice : CompletenessChoice) (pi1 : Spec.Pi1.Proof) :
    Bool :=
  Id.run (Spec.Pi1.verifyWith Spec.Frame.keccakPermutation d.pi1Shape st.pi1 programIv choice.publicInput
      pi1.stream) != some (pi1.openings.map Prod.fst) ||
    (Spec.Pi1.record d.pi1Shape st.pi1).run (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1) choice.publicInput
        pi1.stream != some (pi1.openings.map Prod.fst)

/-- The frame's resolved claim. -/
def claimOf (choice : CompletenessChoice) : Frame.ResolvedClaim := ⟨Frame.emptyKey choice.address, choice.publicInput⟩

/-- The honest frame of π1's and π2's proofs. -/
def frameOf (choice : CompletenessChoice) (pi1 : Spec.Pi1.Proof) (pi2 : Spec.Pi2.Proof) : Security.Frame.Attempt :=
  ⟨Frame.proofFrame (claimOf choice) (Frame.pcsStatement (pi1.openings.map Prod.fst ++ pi2.openings.map Prod.fst))
    pi2.transcript, pi1.openings ++ pi2.openings⟩

section Honest

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The honest part** over `π`: π1's proof (its Fiat–Shamir Keccak-f[1600]), π2's, the traced frame check. -/
def honestWith (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (st : Setup)
    (choice : CompletenessChoice) : m TOut := do
  let c := (instanceAt d st).circuit
  match ← Spec.Pi1.proveWith Spec.Frame.keccakPermutation π d.pi1Shape programIv program choice.publicInput
      choice.witness with
  | none => pure ⟨choice, false, true, false, none, c⟩
  | some pi1 =>
    match ← Spec.Pi2.proveWith π (instanceAt d st) (planAt d.fold d.pi1Shape programIv st.pi1)
        (claimOf choice).bytes pi1.stream with
    | none => pure ⟨choice, false, pi1FailsOf d st choice pi1, false, none, c⟩
    | some pi2 => do
      let r ← checkTWith π d st (frameOf choice pi1 pi2)
      pure ⟨choice, r.2, pi1FailsOf d st choice pi1, true, r.1, c⟩

end Honest

/-- **The traced completeness experiment.** -/
def expT (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : Rpm.Comp TOut := do
  match ← setup d program with
  | none => do
    let choice ← adversary default
    pure ⟨choice, false, false, false, none, default⟩
  | some st => do
    let choice ← adversary st
    embed (honestWith fwdF d program st choice)

/-- **The honest part embedded** is its run over the random permutation. -/
theorem embed_honestWith (hp : Pi1Honest) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (st : Setup) (choice : CompletenessChoice) :
    embed (honestWith fwdF d program st choice) = honestWith Rpm.queryPermutation d program st choice := by
  have h1 : (fun y ↦ embed (fwdF y)) = Rpm.queryPermutation := funext embed_fwdF
  have hk : (fun y ↦ embed (Spec.Frame.keccakPermutation (m := FComp) y)) = Spec.Frame.keccakPermutation := rfl
  unfold honestWith
  rw [embed_bind, hp.natural embed embed_pure embed_bind, hk, h1]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | pi1
  · rfl
  · simp only
    rw [embed_bind, proveWith_natural embed embed_pure embed_bind, h1]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | pi2
    · rfl
    · simp only
      rw [embed_bind, checkTWith_natural embed embed_pure embed_bind, h1]
      rfl

/-- **The experiment is the traced experiment, read.** -/
theorem expT_eq (hp : Pi1Honest) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    completenessExperiment d program adversary =
      (fun o ↦ (⟨o.choice, o.accepted, o.pi1Fails⟩ : CompletenessOutcome)) <$> expT d program adversary := by
  unfold completenessExperiment expT
  simp only [map_bind]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | st
  · simp only [map_bind, map_pure]
  · simp only [map_bind]
    refine bind_congr fun choice ↦ ?_
    rw [embed_honestWith hp, honestWith, map_bind]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | pi1
    · simp only [map_pure]
    · simp only [map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | pi2
      · simp only [map_pure, pi1FailsOf]
      · simp only [map_bind, map_pure, accepts_eq, bind_map_left, frameOf, claimOf, pi1FailsOf]

end Recursion.Complete

/-- info: 'Recursion.Complete.expT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.expT_eq

end
