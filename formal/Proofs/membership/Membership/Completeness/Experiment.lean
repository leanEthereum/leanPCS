-- New here: membership's completeness experiment, traced, and its honest part as a computation of coins and forward
-- calls.
module

public import Membership.Completeness.Bridge

/-!
# The completeness experiment, traced

`Security.Membership.completenessExperiment` returns the choice and the verdict. The traced experiment (`expT`) is the
same computation, the frame checked by `checkTWith` (the PIOP contract's challenges `chalsWith`, then the rest of the
check), returning besides whether a proof was made and the challenges the check drew (`expT_eq`). Its parts are
computations of coins and forward calls (`setupF`, `honestF`, embedded by `embed`): the setup's commitment, the
adversary, then the honest prover and the frame check.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Membership.Completeness

open LeanVM LeanVM.Parameters LeanVM.Semantics Spec Spec.Membership

/-! ## The frame check, traced -/

section Check

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The frame check, traced**: the challenges the PIOP contract draws (if it gets that far), and the verdict. -/
def checkTWith (index : LeanPcs.Commitment) (att : Security.Frame.Attempt) :
    m (Option Membership.Soundness.Chals × Bool) :=
  match Frame.piopInput att.data, Frame.statement att.data with
  | some input, some statement => do
    match ← Membership.Soundness.chalsWith π index input with
    | none => pure (none, false)
    | some chals =>
      match Membership.Soundness.claimBytesOf index input chals with
      | none => pure (some chals, false)
      | some claims => do
        let returned ← Frame.pcsStatementWith π claims
        if returned = statement then do
          let b ← Frame.blockProvesWith π (Frame.pcsStatementWith π) statement att.openings
          pure (some chals, b)
        else pure (some chals, false)
  | _, _ => pure (none, false)

end Check

/-- **The frame check is the traced check's verdict.** -/
theorem accepts_eq_check (index : LeanPcs.Commitment) (att : Security.Frame.Attempt) :
    Security.Membership.accepts index att = Prod.snd <$> checkTWith Rpm.queryPermutation index att := by
  unfold Security.Membership.accepts Security.Frame.frameAccepts checkTWith
  cases h1 : Frame.piopInput att.data with
  | none => simp only [map_pure]
  | some input =>
    cases h2 : Frame.statement att.data with
    | none => simp only [map_pure]
    | some statement =>
      simp only
      unfold Security.Membership.piop Spec.Membership.verifyFrameWith
      rw [Membership.Soundness.verifyFrameAt_eq]
      simp only [bind_map_left, bind_assoc, map_bind]
      apply bind_congr
      intro o
      rcases o with _ | chals
      · simp only [Option.bind_none, pure_bind, map_pure]
      · simp only [Option.bind_some]
        cases hc : Membership.Soundness.claimBytesOf index input chals with
        | none => simp only [pure_bind, map_pure]
        | some claims =>
          simp only [map_bind, bind_map_left, Security.Frame.idealPcsStatement]
          apply bind_congr
          intro returned
          by_cases hr : returned = statement
          · simp only [hr, ↓reduceIte, map_bind, map_pure, bind_pure, Security.Frame.idealPcsStatement]
            rfl
          · simp only [hr, ↓reduceIte, map_pure]

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind

theorem chalsWith_natural (index : LeanPcs.Commitment) (input : Bytes) :
    φ (Membership.Soundness.chalsWith π index input) =
      Membership.Soundness.chalsWith (fun x ↦ φ (π x)) index input := by
  unfold Membership.Soundness.chalsWith
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | split
    | (simp only [hbind, hpure, initWith_natural φ hpure hbind, sampleWith_natural φ hpure hbind]))

theorem checkTWith_natural (index : LeanPcs.Commitment) (att : Security.Frame.Attempt) :
    φ (checkTWith π index att) = checkTWith (fun x ↦ φ (π x)) index att := by
  unfold checkTWith
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | split
    | (simp only [hbind, hpure, chalsWith_natural φ hpure hbind, pcsStatementWith_natural φ hpure hbind,
        blockProvesWith_natural φ hpure hbind]))

end Natural

/-- **The traced check at a function is the frame check `accId`.** -/
theorem check_snd (g : KeccakState → KeccakState) (index : LeanPcs.Commitment) (att : Security.Frame.Attempt) :
    (Id.run (checkTWith (m := Id) g index att)).2 = accId g index att := by
  unfold checkTWith accId
  cases h1 : Frame.piopInput att.data with
  | none => rfl
  | some input =>
    cases h2 : Frame.statement att.data with
    | none => rfl
    | some statement =>
      simp only
      unfold Spec.Membership.verifyFrameWith
      rw [Membership.Soundness.verifyFrameAt_eq]
      simp only [Id.run_map, Id.run_bind]
      cases hc : Id.run (Membership.Soundness.chalsWith (m := Id) g index input) with
      | none => rfl
      | some chals =>
        simp only [Option.bind_some]
        cases hb : Membership.Soundness.claimBytesOf index input chals with
        | none => rfl
        | some claims =>
          simp only
          by_cases hr : Id.run (Frame.pcsStatementWith (m := Id) g claims) = statement
          · simp [hr]
          · simp [hr]

/-- A frame with an input has a statement. -/
theorem statement_of_piopInput {data input : Bytes} (h : Frame.piopInput data = some input) :
    ∃ statement, Frame.statement data = some statement := by
  unfold Frame.piopInput at h
  unfold Frame.statement
  cases hs : Frame.proofStart data with
  | none => rw [hs] at h; cases h
  | some e => exact ⟨_, rfl⟩

/-- **The challenges the traced check drew** are the PIOP contract's. -/
theorem check_fst (g : KeccakState → KeccakState) (index : LeanPcs.Commitment) (att : Security.Frame.Attempt)
    {input : Bytes} (h : Frame.piopInput att.data = some input) :
    (Id.run (checkTWith (m := Id) g index att)).1 = Id.run (Membership.Soundness.chalsWith (m := Id) g index input) := by
  obtain ⟨statement, hs⟩ := statement_of_piopInput h
  unfold checkTWith
  rw [h, hs]
  simp only [Id.run_bind]
  cases hc : Id.run (Membership.Soundness.chalsWith (m := Id) g index input) with
  | none => rfl
  | some chals =>
    simp only
    cases hb : Membership.Soundness.claimBytesOf index input chals with
    | none => rfl
    | some claims =>
      simp only [Id.run_bind]
      split <;> rfl

/-! ## The parts as computations of coins and forward calls -/

/-- `π x`. -/
def fwdF (x : KeccakState) : FComp KeccakState := Rpm.Free.ask (FQuery.fwd x)

/-- Coins. -/
def liftF {α : Type} (c : Rpm.Coins α) : FComp α := c.interp fun n ↦ Rpm.Free.ask (FQuery.coin n)

/-- The honest prover's coins. -/
def drawF (_stream : UInt64) (count : ℕ) : FComp (List K) := liftF (LeanPcs.draws count LeanPcs.uniformWord)

theorem embed_pure {α : Type} (a : α) : embed (pure a : FComp α) = pure a := rfl

theorem embed_bind {α β : Type} (c : FComp α) (f : α → FComp β) : embed (c >>= f) = embed c >>= fun a ↦ embed (f a) :=
  Rpm.Free.interp_bind _ c f

theorem embed_fwdF (x : KeccakState) : embed (fwdF x) = Rpm.queryPermutation x := by
  simp only [embed, fwdF, Rpm.Free.interp_ask, FQuery.toRpm]

theorem embed_liftF {α : Type} : ∀ c : Rpm.Coins α, embed (liftF c) = Rpm.liftCoins c
  | .pure _ => rfl
  | .query n k => by
    have e1 : liftF (Rpm.Free.query n k) = Rpm.Free.ask (FQuery.coin n) >>= fun r ↦ liftF (k r) := by
      simp only [liftF, Rpm.Free.interp_query]
    have e2 : Rpm.liftCoins (Rpm.Free.query n k) = Rpm.Free.ask (Rpm.Query.coin n) >>= fun r ↦ Rpm.liftCoins (k r) := by
      simp only [Rpm.liftCoins, Rpm.Free.interp_query]
    rw [e1, e2, embed_bind]
    have e3 : embed (Rpm.Free.ask (FQuery.coin n)) = Rpm.Free.ask (Rpm.Query.coin n) := by
      simp only [embed, Rpm.Free.interp_ask, FQuery.toRpm]
    rw [e3]
    exact bind_congr fun r ↦ embed_liftF (k r)

theorem embed_drawF (s : UInt64) (count : ℕ) : embed (drawF s count) = Security.Membership.uniformDraw s count := by
  rw [drawF, embed_liftF]
  rfl

theorem evalAt_pure {α : Type} (g : KeccakState → KeccakState) (a : α) : evalAt g (pure a : FComp α) = pure a := rfl

theorem evalAt_bind {α β : Type} (g : KeccakState → KeccakState) (c : FComp α) (f : α → FComp β) :
    evalAt g (c >>= f) = evalAt g c >>= fun a ↦ evalAt g (f a) :=
  Rpm.Free.interp_bind _ c f

theorem evalAt_fwdF (g : KeccakState → KeccakState) (x : KeccakState) : evalAt g (fwdF x) = pure (g x) := by
  simp only [evalAt, fwdF, Rpm.Free.interp_ask, fixedH]

/-- The setup's commitment. -/
def setupF : FComp (Option LeanPcs.Commitment) :=
  (·.map (·.commitment)) <$> LeanPcs.Prover.commit fwdF indexShape indexWords

/-- **The traced outcome**: the choice, whether a proof was made, the challenges the check drew, the verdict. -/
structure TOut where
  choice : Security.Membership.CompletenessChoice
  made : Bool
  chals : Option Membership.Soundness.Chals
  verdict : Bool

/-- **The honest part**: the honest proof, its frame, the traced check. -/
def honestF (index : LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) : FComp TOut := do
  match ← proveWith fwdF drawF choice.statement choice.witness with
  | none => pure ⟨choice, false, none, false⟩
  | some proof => do
    let S ← Frame.pcsStatementWith fwdF (proof.openings.map Prod.fst)
    let r ← checkTWith fwdF index
      ⟨Frame.proofFrame choice.statement.resolvedClaim S proof.transcript, proof.openings⟩
    pure ⟨choice, true, r.1, r.2⟩

/-- **The traced completeness experiment.** -/
def expT (adversary : Security.Membership.CompletenessAdversary) : Rpm.Comp TOut := do
  match ← embed setupF with
  | none => do
    let choice ← adversary default
    pure ⟨choice, false, none, false⟩
  | some index => do
    let choice ← adversary index
    embed (honestF index choice)

/-! ## The traced experiment is the experiment -/

theorem embed_setupF : embed setupF = Prod.fst <$> Security.Membership.setup := by
  unfold setupF Security.Membership.setup Security.Frame.honestCommitment
  rw [PcsUse.fst_recorded, embed, Rpm.Free.interp_map, ← embed,
    LeanPcs.Natural.commit_natural embed embed_pure embed_bind]
  have h1 : (fun y ↦ embed (fwdF y)) = Rpm.queryPermutation := funext embed_fwdF
  rw [h1]

theorem embed_proveWith (st : Statement) (w : Witness) :
    embed (proveWith fwdF drawF st w) = Security.Membership.honestProof st w := by
  unfold proveWith proveIndexWith Security.Membership.honestProof proveWith proveIndexWith
  rw [proveCellsWith_natural embed embed_pure embed_bind]
  have h1 : (fun y ↦ embed (fwdF y)) = Rpm.queryPermutation := funext embed_fwdF
  have h2 : (fun s c ↦ embed (drawF s c)) = Security.Membership.uniformDraw := funext fun s ↦ funext (embed_drawF s)
  rw [h1, h2]

theorem embed_honestF (index : LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) :
    embed (honestF index choice) = (do
      match ← Security.Membership.honestProof choice.statement choice.witness with
      | none => pure ⟨choice, false, none, false⟩
      | some proof => do
        let att ← Security.Membership.honestFrame choice.statement proof
        let r ← checkTWith Rpm.queryPermutation index att
        pure ⟨choice, true, r.1, r.2⟩) := by
  have h1 : (fun y ↦ embed (fwdF y)) = Rpm.queryPermutation := funext embed_fwdF
  unfold honestF
  rw [embed_bind, embed_proveWith]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | proof
  · rfl
  · simp only [embed_bind, Security.Membership.honestFrame, Security.Frame.idealPcsStatement,
      pcsStatementWith_natural embed embed_pure embed_bind, checkTWith_natural embed embed_pure embed_bind, h1,
      bind_assoc, pure_bind]
    rfl

/-- **The experiment is the traced experiment, read.** -/
theorem expT_eq (adversary : Security.Membership.CompletenessAdversary) :
    Security.Membership.completenessExperiment adversary = (fun o ↦ (o.choice, o.verdict)) <$> expT adversary := by
  unfold Security.Membership.completenessExperiment expT
  rw [embed_setupF, bind_map_left, map_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨index, log⟩ := p
  rcases index with _ | index
  · simp only [map_bind, map_pure]
  · simp only [map_bind]
    refine bind_congr fun choice ↦ ?_
    rw [embed_honestF, map_bind]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | proof
    · simp only [map_pure]
    · simp only [map_bind, map_pure, accepts_eq_check, bind_map_left]

end Membership.Completeness

/-- info: 'Membership.Completeness.expT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.expT_eq

end
