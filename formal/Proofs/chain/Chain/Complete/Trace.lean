module

public import Chain.Complete.Defs
public import Chain.Complete.ProverNatural
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Honest
public import Chain.Natural

/-!
# The chain's honest run, traced

π2's verifier with the head it draws (`verifyTWith`) is π2's verifier (`verifyWith_eq`) and commutes with monad
morphisms (`verifyTWith_natural`). The traced experiment (`expT`) is the honest chain after the setups, generic in the
monad after π1's proof (`restWith`).
-/

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Chain.Natural
open LeanPcs.Field
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open Security.Recursion
open PcsUse.Honest (FComp fwdF embed evalAt embed_pure embed_bind embed_fwdF)

/-! ## π2's verifier, its head returned -/

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The reduction's head** (`reduceAnyWith`'s reads and draws up to `t`). -/
def headWith (spec : VerifierSpec) (statement : List E) : ChanM m Head := do
  let p ← readPublic spec.reads statement
  let wr ← nextRoot
  let (alpha, gamma) ← samplePairWith π
  let qr ← nextRoot
  let t ← sampleWith π
  return ⟨p.1, p.2.1, p.2.2, wr.2, qr.2, alpha, gamma, t⟩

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
    let seed ← Spec.Chain.chainStateWith π (inst.spec.fold.name ++ inst.iv ++ claim)
    let run : ChanM m (Head × Reduced) := do
      let head ← headWith π inst.spec (statementWords publicInput)
      let reduced ← tailWith π inst.spec head
      finish
      return (head, reduced)
    return (← (run.run (Chan.init seed stream)).run).map fun p ↦ p.1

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
    chanMap_sampleWith φ hpure hbind, chanMap_samplePairWith φ hpure hbind, chanMap_pure φ hpure]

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
  next publicInput _ =>
    rw [hbind, PcsUse.chainStateWith_natural φ hpure hbind]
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

end Morphism

end

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash Chain.Natural
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security.Pi1
open Security.Recursion (Setup statementOf)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The frame check at a target, traced. It returns the head π2's verifier drew if
it reduced, and the verdict. -/
def checkTWith (T : Target) (st : Setup) (att : Security.Frame.Attempt) : m (Option Head × Bool) :=
  match Frame.piopInput att.data, Frame.statement att.data with
  | some input, some statement => do
    match ← verifyTWith π (T.instanceAt st) (input.take claimBytesLen) (input.drop claimBytesLen) with
    | none => pure (none, false)
    | some (head, reduced) =>
      if statementOf (T.instanceAt st) reduced = statement then do
        let b ← Frame.blockProvesWith π (fun c ↦ pure (Frame.pcsStatement c)) statement att.openings
        pure (some head, b)
      else pure (some head, false)
  | _, _ => pure (none, false)

/-- π1's check over `π`, its reading at Keccak-f[1600] a value (`Security.Pi1.checked`). -/
def checkedWith (d : Deployment) (r : Reading) (root : Root) (a : Attempt) : m Bool :=
  match Id.run (d.claimsWith r keccakPerm root a.input a.stream) with
  | none => pure false
  | some claims =>
    if a.openings.toList.map Prod.fst != claims.toList || !claims.toList.all Frame.wellFormed then pure false
    else do
      let verdicts ← a.openings.toList.mapM fun (c, o) ↦ Spec.LeanPcs.verifyBytesWith π c o
      return verdicts.all id

end With

/-- The frame's resolved claim, π1's key and the input. -/
def claimOf (d : Deployment) (i : Input) : Frame.ResolvedClaim := ⟨d.key, i.toList⟩

/-- The honest frame of π1's and π2's proofs (`Security.Pi1.wrap`'s). -/
def frameOf (claim : Frame.ResolvedClaim) (proof : Pi1.Proof) (pi2 : Spec.Pi2.Proof) : Security.Frame.Attempt :=
  ⟨Frame.proofFrame claim (Frame.pcsStatement ((proof.openings.toList ++ pi2.openings).map Prod.fst)) pi2.transcript,
    proof.openings.toList ++ pi2.openings⟩

/-- The traced outcome. It holds the chain's result, whether π2's proof was made, the
head the frame check drew and π2's circuit. -/
structure TOut where
  result : Result
  made : Bool
  head : Option Head
  circuit : Circuit

section Honest

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The honest run after π1's proof over `π`. It runs π1's two checks, π2's proof and the traced frame check. -/
def restWith (d : Deployment) (T : Target) (st : Setup) (i : Input) (proof : Pi1.Proof) : m TOut := do
  let c := (T.instanceAt st).circuit
  let att : Attempt := ⟨proof, i⟩
  let verified ← checkedWith π d .verifier st.fixed att
  let recorded ← checkedWith π d .recorded st.fixed att
  if !verified || !recorded then pure ⟨.pi1Failure, false, none, c⟩
  else
    match ← Spec.Pi2.proveWith π (T.instanceAt st) (T.planAt st.fixed) (claimOf d i).bytes proof.stream with
    | none => pure ⟨.frameFailure, false, none, c⟩
    | some pi2 =>
      if pi2.openings.length != 3 then pure ⟨.frameFailure, false, none, c⟩
      else do
        let r ← checkTWith π T st (frameOf (claimOf d i) proof pi2)
        pure ⟨if r.2 then .accepted else .frameFailure, true, r.1, c⟩

/-- The honest run after the adversary's choice over `π`, π1's honest prover `prove`. It runs the stock prover at
Keccak-f[1600], then `prove` and `restWith`. -/
def honestWith (d : Deployment) (T : Target) (base : StockProver) (st : Setup) (c : Input × Execution)
    (prove : Bytes → m (Option Pi1.Proof)) : m TOut :=
  match Id.run (base keccakPerm d.program c.1 c.2 d.rate) with
  | none => pure ⟨.stockFailure, false, none, (T.instanceAt st).circuit⟩
  | some u =>
    if !acceptsU d.program c.1 u then pure ⟨.stockFailure, false, none, (T.instanceAt st).circuit⟩
    else do
      match ← prove u with
      | none => pure ⟨.pi1Failure, false, none, (T.instanceAt st).circuit⟩
      | some proof => restWith π d T st c.1 proof

end Honest

/-- The traced honest chain at a target. -/
def expT (d : Deployment) (T : Target) (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) :
    Rpm.Comp TOut := do
  match ← T.setup with
  | none => do
    let _ ← a default
    pure ⟨.frameFailure, false, none, default⟩
  | some st => do
    let c ← a st
    honestWith Rpm.queryPermutation d T base st c (d.honest Frame.keccakPermutation st.fixed c.1)

/-! ## Through a monad morphism -/

section Morphism

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind in
/-- The traced frame check commutes with a monad morphism. -/
theorem checkTWith_natural (T : Target) (st : Setup) (att : Security.Frame.Attempt) :
    φ (checkTWith π T st att) = checkTWith (fun x ↦ φ (π x)) T st att := by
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

include hpure hbind in
theorem checkedWith_natural (d : Deployment) (r : Reading) (root : Root) (a : Attempt) :
    φ (checkedWith π d r root a) = checkedWith (fun x ↦ φ (π x)) d r root a := by
  unfold checkedWith
  split
  · exact hpure _
  · split
    · exact hpure _
    · simp only [hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
        PcsUse.Honest.verifyBytesWith_natural φ hpure hbind]

include hpure hbind in
theorem restWith_natural (d : Deployment) (T : Target) (st : Setup) (i : Input) (proof : Pi1.Proof) :
    φ (restWith π d T st i proof) = restWith (fun x ↦ φ (π x)) d T st i proof := by
  unfold restWith
  simp only [hbind, checkedWith_natural φ hpure hbind]
  refine bind_congr fun v ↦ bind_congr fun r ↦ ?_
  split
  · exact hpure _
  · rw [hbind, Chain.Complete.proveWith_natural φ hpure hbind]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | pi2
    · exact hpure _
    · simp only
      split
      · exact hpure _
      · rw [hbind, checkTWith_natural φ hpure hbind]
        exact bind_congr fun _ ↦ hpure _

include hpure hbind in
theorem honestWith_natural (d : Deployment) (T : Target) (base : StockProver) (st : Setup) (c : Input × Execution)
    (prove : Bytes → m (Option Pi1.Proof)) :
    φ (honestWith π d T base st c prove) = honestWith (fun x ↦ φ (π x)) d T base st c fun u ↦ φ (prove u) := by
  unfold honestWith
  split
  · exact hpure _
  · split
    · exact hpure _
    · rw [hbind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | proof
      · exact hpure _
      · exact restWith_natural φ hpure hbind π d T st c.1 proof

end Morphism

/-! ## The honest chain traced -/

/-- The frame check of a frame naming π1's input is the traced check's verdict. -/
theorem frameAccepts_eq (d : Deployment) (T : Target) (st : Setup) (att : Security.Frame.Attempt)
    (h : (inputOf d att.data).isSome = true) :
    frameAccepts d (T.instanceAt st) att = Prod.snd <$> checkTWith Rpm.queryPermutation T st att := by
  unfold frameAccepts Security.Frame.frameAccepts checkTWith
  simp only [Option.isNone_iff_eq_none, Option.ne_none_iff_isSome.mpr h, ite_false]
  cases h1 : Frame.piopInput att.data with
  | none => simp only [map_pure]
  | some input =>
    cases h2 : Frame.statement att.data with
    | none => simp only [map_pure]
    | some statement =>
      simp only [reduceFrame, verifyWith_eq, bind_map_left, map_bind, Functor.map_map]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ⟨head, reduced⟩
      · simp only [Option.map_none, map_pure]
      · simp only [Option.map_some]
        by_cases hr : statementOf (T.instanceAt st) reduced = statement
        · simp only [hr, ↓reduceIte, map_bind, map_pure, bind_pure]
          rfl
        · simp only [hr, ↓reduceIte, map_pure]

/-- π1's check at Keccak-f[1600] is `checkedWith` over the random permutation. -/
theorem checked_eq {d : Deployment} (hm : Pi1Honest d) (r : Reading) (root : Root) (a : Attempt) :
    checked d.toProtocol r Frame.keccakPermutation root a = checkedWith Rpm.queryPermutation d r root a := by
  unfold checked checkedWith
  rw [hm.readings, pure_bind]
  rcases Id.run (d.claimsWith r keccakPerm root a.input a.stream) with _ | claims
  · rfl
  · simp only

end Chain.Complete

end
