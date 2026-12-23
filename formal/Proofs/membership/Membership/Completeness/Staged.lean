-- New here: membership's completeness experiment with each stop of the honest run named.
module

public import Membership.Completeness.Experiment
public import Membership.Soundness.Games

/-!
# The completeness experiment, staged

The honest prover (`proveCellsWith`) stops (`none`) at a missing commitment, a degenerate `α` (`T`'s data), the
verifier's refusal of its own stream, or an opening refused. **`proveAll`** is the same run in `ExceptT`, each stop
thrown with its name (`Fail`), cut in stages (`commitS`, `drawsW`, `stageA`, `stageS`, `proveS`) so that every
commitment and its opening stand apart: `proveCellsWith = Except.toOption <$> (proveAll …).run`
(**`proveCellsWith_eq`**). **`expI`**: the traced experiment (`expT`) with the stop named (`IOut.fail`),
`expT = IOut.forget <$> expI` (**`expT_eq_expI`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Membership.Completeness

open LeanVM LeanVM.Parameters LeanVM.Semantics Spec Spec.Membership

/-- **Where the honest run stops.** -/
inductive Fail where
  | setup | scope | commit | tData | verify | wProve | iProve | tProve
  deriving DecidableEq

/-! ## The stages -/

section Stages

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (draw : UInt64 → ℕ → m (List K))
  {ε : Type} (err : Fail → ε)

/-- **The coins before `W`**: the padding rows' words, `W`'s low and high masks. -/
def drawsW (index : Index) : m (List K × Array (Array K) × Array (Array K)) := do
  let padding ← draw Chacha.streamPadding (3 * (2 ^ index.circuit.logRows - index.circuit.usedRows))
  let lowDraws := (wDraws (index.vars + 2)).1
  let highDraws := (wDraws (index.vars + 2)).2
  let mut maskLow : Array (Array K) := Array.replicate 64 #[]
  for (lane, stream, count) in lowDraws do
    maskLow := maskLow.set! lane (← draw stream count).toArray
  let mut maskHigh : Array (Array K) := Array.replicate 64 #[]
  for (lane, stream, count) in highDraws do
    maskHigh := maskHigh.set! lane (← draw stream count).toArray
  return (padding, maskLow, maskHigh)

/-- **`T`'s masks.** -/
def drawsT (index : Index) : m (Array (Array K)) := do
  let chunks := 2 ^ kernelBits index.vars / maskChunk index.vars
  let mut tMasks : Array (Array K) := Array.replicate (64 * chunks) #[]
  for (lane, c, stream, count) in tDraws index.vars do
    tMasks := tMasks.set! (lane * chunks + c) (← draw stream count).toArray
  return tMasks

/-- **A value, or the stop `e`.** -/
def someOr {α ε' : Type} (x : m (Option α)) (e : ε') : ExceptT ε' m α := do
  let some a ← (x : m _) | throw e
  pure a

/-- **A commitment, or a stop.** -/
def commitS (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) (f : Fail) :
    ExceptT ε m (LeanPcs.Prover.Committed shape) :=
  someOr (LeanPcs.Prover.commit π shape words) (err f)

/-- **An opening, or a stop.** -/
def proveS {shape : LeanPcs.Shape} (c : LeanPcs.Prover.Committed shape) (point : Vector E shape.n) (f : Fail) :
    ExceptT ε m Bytes :=
  someOr (LeanPcs.Prover.prove π c point) (err f)

/-- The columns of the padded cells' coefficients. -/
abbrev coeffsOf (index : Index) (cells : Array K) (padding : List K) : Array K × Array K :=
  (coefficients (index.vars - 1) 0 (colsOf index cells padding).1,
    coefficients (index.vars - 1) 0 (colsOf index cells padding).2)

/-- `T`'s data at `α` (`tdOf` at a value of `α`). -/
abbrev tdAt (index : Index) (statement : Statement) (cells : Array K) (padding : List K) (alpha : E) : Option TData :=
  tableData (2 ^ (index.vars - 1))
    (quotientCoefficients index statement.words (coeffsOf index cells padding).1 (coeffsOf index cells padding).2
      (hCoefficients index (colsOf index cells padding).1 (colsOf index cells padding).2 alpha) alpha).1
    (quotientCoefficients index statement.words (coeffsOf index cells padding).1 (coeffsOf index cells padding).2
      (hCoefficients index (colsOf index cells padding).1 (colsOf index cells padding).2 alpha) alpha).2
    (hCoefficients index (colsOf index cells padding).1 (colsOf index cells padding).2 alpha)
    (index.sigmaU.getD (2 ^ (index.vars - 1) - 1) 0 * index.sigmaV.getD (2 ^ (index.vars - 1) - 1) 0)

/-- The scalars a root and its answer send. -/
abbrev sentOf (c : LeanPcs.Commitment) : List E :=
  [(rootHalves (LeanPcs.digestBytes c.root)).1, (rootHalves (LeanPcs.digestBytes c.root)).2, c.oodValue]

/-- **After `W`**: the chain, `α`, `T`'s data (a stop at none) and `T`'s masks. -/
def stageA (index : Index) (statement : Statement) (cells : Array K) (icom : LeanPcs.Commitment) (padding : List K)
    (wcom : LeanPcs.Commitment) : ExceptT ε m (Chain × TData × Array (Array K)) := do
  let chain ← (Chain.initWith π (label icom statement) : m _)
  let p ← ((chain.absorbAll (sentOf wcom)).sampleWith π : m _)
  let some data := tdAt index statement cells padding p.1 | throw (err .tData)
  let tm ← (drawsT draw index : m _)
  pure (p.2, data, tm)

/-- The revealed values at `s`. -/
abbrev revAt (index : Index) (cells : Array K) (padding : List K) (s : E) : List E :=
  revealedAt index (coeffsOf index cells padding).1 (coeffsOf index cells padding).2 s

/-- **After `T`**: `s`, the revealed values and the verifier's claims (a stop at none). -/
def stageS (index : Index) (statement : Statement) (cells : Array K) (padding : List K) (icom wcom : LeanPcs.Commitment)
    (chain : Chain) (tcom : LeanPcs.Commitment) : ExceptT ε m (List E × Commitments × Claims) := do
  let q ← ((chain.absorbAll (sentOf tcom)).sampleWith π : m _)
  let some r ← (verifyWith π icom statement (sentOf wcom ++ sentOf tcom ++ revAt index cells padding q.1)
      index.circuit.logRows : m _) | throw (err .verify)
  pure (revAt index cells padding q.1, r)

/-- The proof of the honest run's values. -/
abbrev proofAt (icom wcom tcom : LeanPcs.Commitment) (rev : List E) (commitments : Commitments) (claims : Claims)
    (ow oi ot : Bytes) : Proof :=
  ⟨LeanPcs.digestBytes wcom.root ++ LeanPcs.digestBytes tcom.root ++
      ([wcom.oodValue, tcom.oodValue] ++ rev).flatMap elementBytes,
    (claims.pcsClaims icom commitments).zip [ow, oi, ot]⟩

/-- **The honest prover, staged**: `proveCellsWith`, each stop thrown with its name. -/
def proveAll (index : Index) (statement : Statement) (cells : Array K) : ExceptT ε m Proof := do
  let ic ← commitS π err ⟨index.vars, Frame.logInvRate⟩ (toWords index.vars index.table) .commit
  let d ← (drawsW draw index : m _)
  let wc ← commitS π err ⟨index.vars + 2, Frame.logInvRate⟩
    (toWords (index.vars + 2) (wTableOf index cells d.1 d.2.1 d.2.2)) .commit
  let a ← stageA π draw err index statement cells ic.commitment d.1 wc.commitment
  let tc ← commitS π err ⟨index.vars + 4, Frame.logInvRate⟩
    (toWords (index.vars + 4) (tTable index.vars a.2.1 (tMaskOf index a.2.2))) .commit
  let v ← stageS π err index statement cells d.1 ic.commitment wc.commitment a.1 tc.commitment
  let ow ← proveS π err wc (toPoint (index.vars + 2) v.2.2.witness.point) .wProve
  let oi ← proveS π err ic (toPoint index.vars v.2.2.wiring.point) .iProve
  let ot ← proveS π err tc (toPoint (index.vars + 4) v.2.2.copy.point) .tProve
  pure (proofAt ic.commitment wc.commitment tc.commitment v.1 v.2.1 v.2.2 ow oi ot)

end Stages

/-! ## `ExceptT` runs -/

section Runs

variable {m : Type → Type} [Monad m] [LawfulMonad m] {ε α β : Type}

theorem run_lift_bind (x : m α) (f : α → ExceptT ε m β) :
    ((monadLift x : ExceptT ε m α) >>= f).run = x >>= fun a ↦ (f a).run := by
  simp only [ExceptT.run_bind, ExceptT.run_monadLift, monadLift_self, bind_map_left]

theorem run_lift (x : m α) : (monadLift x : ExceptT ε m α).run = Except.ok <$> x := by
  simp only [ExceptT.run_monadLift, monadLift_self]

theorem throw_bind' (e : ε) (f : α → ExceptT ε m β) : (throw e >>= f : ExceptT ε m β) = throw e := by
  apply ExceptT.ext
  simp only [ExceptT.run_bind, ExceptT.run_throw, pure_bind]

/-- `commitS` then `k`: the commitment's `let some`. -/
theorem commitS_bind (π : KeccakState → m KeccakState) (err : Fail → ε) (shape : LeanPcs.Shape)
    (w : Vector K (2 ^ shape.n)) (f : Fail) (k : LeanPcs.Prover.Committed shape → ExceptT ε m β) :
    commitS π err shape w f >>= k = (do
      let some c ← (LeanPcs.Prover.commit π shape w : m _) | throw (err f)
      k c) := by
  unfold commitS someOr
  rw [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | c
  · exact throw_bind' _ _
  · exact pure_bind _ _

/-- `proveS` then `k`: the opening's `let some`. -/
theorem proveS_bind (π : KeccakState → m KeccakState) (err : Fail → ε) {shape : LeanPcs.Shape}
    (c : LeanPcs.Prover.Committed shape) (z : Vector E shape.n) (f : Fail) (k : Bytes → ExceptT ε m β) :
    proveS π err c z f >>= k = (do
      let some o ← (LeanPcs.Prover.prove π c z : m _) | throw (err f)
      k o) := by
  unfold proveS someOr
  rw [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | a
  · exact throw_bind' _ _
  · exact pure_bind _ _

variable (π : KeccakState → m KeccakState) (draw : UInt64 → ℕ → m (List K)) (err : Fail → ε)

theorem res_lift (x : m α) (k : α → ExceptT ε m β) :
    Except.toOption <$> ((monadLift x : ExceptT ε m α) >>= k).run = x >>= fun a ↦ Except.toOption <$> (k a).run := by
  rw [run_lift_bind, map_bind]

theorem res_commitS (shape : LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) (f : Fail)
    (k : LeanPcs.Prover.Committed shape → ExceptT ε m β) :
    Except.toOption <$> (commitS π err shape w f >>= k).run =
      LeanPcs.Prover.commit π shape w >>= fun o ↦ match o with
        | some c => Except.toOption <$> (k c).run
        | none => pure none := by
  unfold commitS someOr
  rw [bind_assoc, run_lift_bind, map_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | c
  · simp [ExceptT.run_throw, Except.toOption]
  · simp

theorem res_proveS {shape : LeanPcs.Shape} (c : LeanPcs.Prover.Committed shape) (z : Vector E shape.n) (f : Fail)
    (k : Bytes → ExceptT ε m β) :
    Except.toOption <$> (proveS π err c z f >>= k).run =
      LeanPcs.Prover.prove π c z >>= fun o ↦ match o with
        | some a => Except.toOption <$> (k a).run
        | none => pure none := by
  unfold proveS someOr
  rw [bind_assoc, run_lift_bind, map_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | a
  · simp [ExceptT.run_throw, Except.toOption]
  · simp

theorem res_stageA (index : Index) (statement : Statement) (cells : Array K) (icom : LeanPcs.Commitment)
    (padding : List K) (wcom : LeanPcs.Commitment) (k : Chain × TData × Array (Array K) → ExceptT ε m β) :
    Except.toOption <$> (stageA π draw err index statement cells icom padding wcom >>= k).run =
      Chain.initWith π (label icom statement) >>= fun chain ↦
        (chain.absorbAll (sentOf wcom)).sampleWith π >>= fun p ↦
          match tdAt index statement cells padding p.1 with
          | some data => drawsT draw index >>= fun tm ↦ Except.toOption <$> (k (p.2, data, tm)).run
          | none => pure none := by
  unfold stageA
  simp only [bind_assoc, res_lift]
  refine bind_congr fun chain ↦ bind_congr fun p ↦ ?_
  rcases h : tdAt index statement cells padding p.1 with _ | data
  · simp [ExceptT.run_throw, Except.toOption]
  · simp only [bind_assoc, res_lift, pure_bind]

theorem res_stageS (index : Index) (statement : Statement) (cells : Array K) (padding : List K)
    (icom wcom : LeanPcs.Commitment) (chain : Chain) (tcom : LeanPcs.Commitment)
    (k : List E × Commitments × Claims → ExceptT ε m β) :
    Except.toOption <$> (stageS π err index statement cells padding icom wcom chain tcom >>= k).run =
      (chain.absorbAll (sentOf tcom)).sampleWith π >>= fun q ↦
        verifyWith π icom statement (sentOf wcom ++ sentOf tcom ++ revAt index cells padding q.1)
            index.circuit.logRows >>= fun o ↦
          match o with
          | some r => Except.toOption <$> (k (revAt index cells padding q.1, r)).run
          | none => pure none := by
  unfold stageS
  simp only [bind_assoc, res_lift]
  refine bind_congr fun q ↦ bind_congr fun o ↦ ?_
  rcases o with _ | r
  · simp [ExceptT.run_throw, Except.toOption]
  · simp only [pure_bind]

/-- **The staged prover is the prover**, its stops forgotten. -/
theorem proveCellsWith_eq (index : Index) (statement : Statement) (cells : Array K) :
    proveCellsWith π draw index statement cells = Except.toOption <$> (proveAll π draw err index statement cells).run := by
  unfold proveAll drawsW
  simp only [res_commitS, res_proveS, res_lift, res_stageA, res_stageS, bind_assoc, pure_bind, ExceptT.run_pure,
    map_pure, Except.toOption]
  unfold proveCellsWith Index.commitWith
  simp only []
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ic
  · rfl
  · refine bind_congr fun padding ↦ ?_
    rcases hc : columnsOf index cells padding.toArray with ⟨u, v⟩
    simp only []
    refine bind_congr fun ml ↦ ?_
    simp only [wTableOf, colsOf, tdAt, revAt, sentOf, drawsT, proofAt, hc, bind_assoc, pure_bind]
    refine bind_congr fun mh ↦ bind_congr fun o ↦ ?_
    rcases o with _ | wc
    · rfl
    refine bind_congr fun chain ↦ bind_congr fun p ↦ ?_
    split <;> split
    · rename_i d1 h1 _ d2 h2
      rw [h1] at h2
      cases h2
      refine bind_congr fun tm ↦ bind_congr fun o ↦ ?_
      rcases o with _ | tc
      · rfl
      refine bind_congr fun q ↦ bind_congr fun o ↦ ?_
      rcases o with _ | ⟨commitments, claims⟩
      · rfl
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ow
      · rfl
      refine bind_congr fun o ↦ ?_
      rcases o with _ | oi
      · rfl
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ot
      · rfl
      · rfl
    · rename_i h1 _ h2
      rw [h1] at h2
      cases h2
    · rename_i h1 _ _ h2
      exact (h1 _ h2).elim
    · rfl

end Runs

/-! ## Paths of staged computations -/

section AlwaysE

open PcsUse (Always always_bind always_pure always_map)

variable {ε α β : Type}

/-- **Every stop of a staged computation has `P`.** -/
def AlwaysE (x : ExceptT ε Rpm.Comp α) (P : ε → Prop) : Prop :=
  Always x.run fun r ↦ ∀ e, r = .error e → P e

theorem AlwaysE.mono {x : ExceptT ε Rpm.Comp α} {P Q : ε → Prop} (h : AlwaysE x P) (hPQ : ∀ e, P e → Q e) :
    AlwaysE x Q :=
  Always.mono (fun _ hr e he ↦ hPQ e (hr e he)) h

theorem alwaysE_bind {x : ExceptT ε Rpm.Comp α} {f : α → ExceptT ε Rpm.Comp β} {P : ε → Prop}
    (hx : AlwaysE x P) (hf : ∀ a, AlwaysE (f a) P) : AlwaysE (x >>= f) P := by
  unfold AlwaysE at *
  rw [ExceptT.run_bind]
  refine always_bind hx fun r hr ↦ ?_
  rcases r with e | a
  · exact fun e' he ↦ by cases he; exact hr e rfl
  · exact hf a

theorem alwaysE_lift (c : Rpm.Comp α) (P : ε → Prop) : AlwaysE (monadLift c : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysE
  rw [run_lift]
  exact always_map ((Membership.Soundness.always_true c).mono fun _ _ e he ↦ by cases he)

theorem alwaysE_pure (a : α) (P : ε → Prop) : AlwaysE (pure a : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysE
  rw [ExceptT.run_pure]
  exact fun e he ↦ by cases he

theorem alwaysE_throw {e : ε} {P : ε → Prop} (h : P e) : AlwaysE (throw e : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysE
  rw [ExceptT.run_throw]
  exact fun e' he ↦ by cases he; exact h

variable (err : Fail → ε)

theorem alwaysE_commitS (shape : LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) (f : Fail) :
    AlwaysE (commitS Rpm.queryPermutation err shape w f) fun e ↦ e = err f := by
  unfold commitS someOr
  refine alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_
  rcases o with _ | c
  · exact alwaysE_throw rfl
  · exact alwaysE_pure _ _

theorem alwaysE_proveS {shape : LeanPcs.Shape} (c : LeanPcs.Prover.Committed shape) (z : Vector E shape.n)
    (f : Fail) : AlwaysE (proveS Rpm.queryPermutation err c z f) fun e ↦ e = err f := by
  unfold proveS someOr
  refine alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_
  rcases o with _ | a
  · exact alwaysE_throw rfl
  · exact alwaysE_pure _ _

variable (draw : UInt64 → ℕ → Rpm.Comp (List K))

theorem alwaysE_stageA (index : Index) (statement : Statement) (cells : Array K) (icom : LeanPcs.Commitment)
    (padding : List K) (wcom : LeanPcs.Commitment) :
    AlwaysE (stageA Rpm.queryPermutation draw err index statement cells icom padding wcom) fun e ↦ e = err .tData := by
  unfold stageA
  refine alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun p ↦ ?_
  rcases tdAt index statement cells padding p.1 with _ | data
  · exact alwaysE_throw rfl
  · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _

theorem alwaysE_stageS (index : Index) (statement : Statement) (cells : Array K) (padding : List K)
    (icom wcom : LeanPcs.Commitment) (chain : Chain) (tcom : LeanPcs.Commitment) :
    AlwaysE (stageS Rpm.queryPermutation err index statement cells padding icom wcom chain tcom)
      fun e ↦ e = err .verify := by
  unfold stageS
  refine alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_
  rcases o with _ | r
  · exact alwaysE_throw rfl
  · exact alwaysE_pure _ _

/-- **The staged prover stops only at a named stage.** -/
theorem alwaysE_proveAll (index : Index) (statement : Statement) (cells : Array K) :
    AlwaysE (proveAll Rpm.queryPermutation draw err index statement cells) fun e ↦ ∃ f, e = err f := by
  unfold proveAll
  refine alwaysE_bind ((alwaysE_commitS err _ _ _).mono fun e h ↦ ⟨_, h⟩) fun ic ↦ ?_
  refine alwaysE_bind (alwaysE_lift _ _) fun d ↦ ?_
  refine alwaysE_bind ((alwaysE_commitS err _ _ _).mono fun e h ↦ ⟨_, h⟩) fun wc ↦ ?_
  refine alwaysE_bind ((alwaysE_stageA err draw _ _ _ _ _ _).mono fun e h ↦ ⟨_, h⟩) fun a ↦ ?_
  refine alwaysE_bind ((alwaysE_commitS err _ _ _).mono fun e h ↦ ⟨_, h⟩) fun tc ↦ ?_
  refine alwaysE_bind ((alwaysE_stageS err _ _ _ _ _ _ _ _).mono fun e h ↦ ⟨_, h⟩) fun v ↦ ?_
  refine alwaysE_bind ((alwaysE_proveS err _ _ _).mono fun e h ↦ ⟨_, h⟩) fun _ ↦ ?_
  refine alwaysE_bind ((alwaysE_proveS err _ _ _).mono fun e h ↦ ⟨_, h⟩) fun _ ↦ ?_
  refine alwaysE_bind ((alwaysE_proveS err _ _ _).mono fun e h ↦ ⟨_, h⟩) fun _ ↦ ?_
  exact alwaysE_pure _ _

end AlwaysE

/-- **Equal continuations on every path's values give equal games.** -/
theorem bind_congr_always {α β : Type} {P : α → Prop} {f g : α → Rpm.Comp β} :
    ∀ {c : Rpm.Comp α}, PcsUse.Always c P → (∀ a, P a → f a = g a) → c >>= f = c >>= g
  | .pure a, h, hfg => hfg a h
  | .query q k, h, hfg => by
    show Rpm.Free.query q (fun r ↦ (k r) >>= f) = Rpm.Free.query q (fun r ↦ (k r) >>= g)
    congr 1
    funext r
    exact bind_congr_always (c := k r) (h r) hfg

/-! ## The experiment with its stop named -/

/-- **The traced outcome with the stop named** (`none`: the proof was made). -/
structure IOut where
  choice : Security.Membership.CompletenessChoice
  fail : Option Fail
  chals : Option Membership.Soundness.Chals
  verdict : Bool

/-- A stop at `f`. -/
def failOut (choice : Security.Membership.CompletenessChoice) (f : Fail) : IOut := ⟨choice, some f, none, false⟩

/-- The traced outcome. -/
def IOut.forget (o : IOut) : TOut := ⟨o.choice, o.fail.isNone, o.chals, o.verdict⟩

/-- A stop's outcome or the run's. -/
def mergeE {α : Type} : Except α α → α
  | .ok a => a
  | .error a => a

/-- **The setup and the adversary's choice**; a stop if the index has no commitment. -/
def stage0 (adversary : Security.Membership.CompletenessAdversary) :
    ExceptT IOut Rpm.Comp (LeanPcs.Commitment × Security.Membership.CompletenessChoice) := do
  match ← (embed setupF : Rpm.Comp _) with
  | none =>
    let choice ← (adversary default : Rpm.Comp _)
    throw (failOut choice .setup)
  | some index =>
    let choice ← (adversary index : Rpm.Comp _)
    pure (index, choice)

/-- **The honest frame checked.** -/
def frameS (index : LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) (proof : Proof) :
    ExceptT IOut Rpm.Comp IOut := do
  let att ← (Security.Membership.honestFrame choice.statement proof : Rpm.Comp _)
  let r ← (checkTWith Rpm.queryPermutation index att : Rpm.Comp _)
  pure ⟨choice, none, r.1, r.2⟩

/-- The honest prover of a choice, staged, its stops the choice's. -/
abbrev proveOf (choice : Security.Membership.CompletenessChoice) : ExceptT IOut Rpm.Comp Proof :=
  proveAll Rpm.queryPermutation Security.Membership.uniformDraw (failOut choice) deployedIndex choice.statement
    (cells deployedIndex.circuit choice.witness)

/-- **The staged experiment.** -/
def expS (adversary : Security.Membership.CompletenessAdversary) : ExceptT IOut Rpm.Comp IOut := do
  let b ← stage0 adversary
  let proof ← proveOf b.2
  frameS b.1 b.2 proof

/-- **The experiment with its stop named.** -/
def expI (adversary : Security.Membership.CompletenessAdversary) : Rpm.Comp IOut := mergeE <$> (expS adversary).run

/-- **The traced experiment is the experiment with its stop named, the stop forgotten.** -/
theorem expT_eq_expI (adversary : Security.Membership.CompletenessAdversary) :
    expT adversary = IOut.forget <$> expI adversary := by
  unfold expT expI expS stage0
  simp only [bind_assoc, run_lift_bind, map_bind, Functor.map_map]
  refine bind_congr fun i ↦ ?_
  rcases i with _ | index
  · simp only [bind_assoc, run_lift_bind, map_bind, throw_bind', ExceptT.run_throw, map_pure]
    rfl
  · simp only [bind_assoc, run_lift_bind, map_bind, pure_bind]
    refine bind_congr fun choice ↦ ?_
    rw [embed_honestF, Security.Membership.honestProof, Spec.Membership.proveWith, proveIndexWith,
      proveCellsWith_eq Rpm.queryPermutation Security.Membership.uniformDraw (failOut choice), bind_map_left,
      ExceptT.run_bind, map_bind]
    refine bind_congr_always (alwaysE_proveAll (failOut choice) Security.Membership.uniformDraw _ _ _)
      fun r hr ↦ ?_
    rcases r with e | proof
    · obtain ⟨f, rfl⟩ := hr _ rfl
      rfl
    · simp only [Except.toOption, frameS, bind_assoc, run_lift_bind, map_bind, ExceptT.run_pure, map_pure]
      rfl

end Membership.Completeness

/-- info: 'Membership.Completeness.proveCellsWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.proveCellsWith_eq

/-- info: 'Membership.Completeness.expT_eq_expI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.expT_eq_expI

end
