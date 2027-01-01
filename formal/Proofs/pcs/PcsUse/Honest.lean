module

public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import PcsUse.Chain
public import PcsUse.Games
public import PcsUse.Complete
public import Spec.Membership.Half
public import LeanPcs.Field
public import Base.Field.F64
public import Spec.Membership.Circuit
public import Fast.Keccak
public import Spec.Bytes
public import Base.Chi.Protocol
public import Common.FieldLaws
public import Base.Chi.Cantor
public import Spec.Membership.Prover
public import LeanPcs.Zk.Alg.Layout
public import Spec.Membership.Verifier
public import Base.QuotientSecurity.Concrete
public import Base.QuotientSecurity.Tables
public import Security.Frame
public import PcsUse.Basic
public import PcsUse.Run
public import PcsUse.Multi
public import PcsUse.Frame
public import PcsUse.Fs
public import PcsUse.Stable
public import PcsUse.Sponge
public import PcsUse.Prefix
public import PcsUse.Repeat
public import PcsUse.Couple
public import PcsUse.FrameRpm
public import PcsUse.Claim
public import PcsUse.Zk.Layouts
public import LeanPcs.Zk.Masked.Instance
public import PcsUse.Cost
public import PcsUse.RawFresh
public import PcsUse.Agree
public import PcsUse.FoldChal
public import Security.Membership
public import Common.Probability
public import LeanPcs.Complete.ExpTools
public import Base.Evm.Words
public import LeanPcs.Complete.Deterministic
public import Base.Keccak.Bytes
public import LeanPcs.OpenPruned
public import LeanPcs.Natural
public import Common.MonadMorphism
import Base.Facts

/-!
# Honest runs and staged games

What the completeness proofs share: the honest provers and verifiers through a monad morphism (`forIn_natural`,
`verifyBytesWith_natural`, `blockProvesWith_natural`); a computation of coins and forward calls (`FComp`, embedded in
the model by `embed`) run against the lazily sampled permutation is its run at any function agreeing with the final
edges (`evalAt`, **`bridge`**); staged games in `ExceptT`, each stop named: `someOr`, `AlwaysE` (every stop satisfies a
predicate), `AlwaysR` (with the transcript), `AlwaysOk`, the costs `CostE`, the merge `mergeE`; a game's probability
compared step by step on the lazy permutation (`Pr_runFrom_bind_mono_always`); the honest frame's facts
(`wellFormed_claimBytes`, `pcsStatement_length`, `toPoint_eq`).
-/

@[expose] public section

open Security

namespace PcsUse.Honest

/-! ## Through a monad morphism -/

section
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec Spec.Membership
  LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)
include hpure hbind
omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a loop over a list. -/
theorem forIn_natural {α β : Type} (f : α → β → m (ForInStep β)) :
    ∀ (l : List α) (b : β), φ (forIn l b f) = forIn l b fun a b ↦ φ (f a b)
  | [], b => by simp only [List.forIn_nil, hpure]
  | a :: l, b => by
    simp only [List.forIn_cons, hbind]
    refine bind_congr fun r ↦ ?_
    cases r with
    | done b' => exact hpure _
    | yield b' => exact forIn_natural f l b'

/-- **leanPCS's verifier on bytes.** -/
theorem verifyBytesWith_natural (logInvRate : ℕ) (bytes proof : Bytes) :
    φ (Spec.LeanPcs.verifyBytesWith π logInvRate bytes proof) =
      Spec.LeanPcs.verifyBytesWith (fun y ↦ φ (π y)) logInvRate bytes proof := by
  unfold Spec.LeanPcs.verifyBytesWith
  split
  · exact hpure _
  · exact LeanPcs.Natural.verifyWith_natural φ hpure hbind π _ _ _ _

/-- **What the block proves.** -/
theorem blockProvesWith_natural (pcsStatementOf : List Bytes → m Bytes) (statement : Bytes)
    (openings : List (Bytes × Bytes)) :
    φ (Frame.blockProvesWith π pcsStatementOf statement openings) =
      Frame.blockProvesWith (fun y ↦ φ (π y)) (fun c ↦ φ (pcsStatementOf c)) statement openings := by
  simp only [Frame.blockProvesWith, hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
    verifyBytesWith_natural φ hpure hbind]

end

/-! ## The honest frame -/

section
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec Spec.Membership
  LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
/-- `pcs_statement` is `40` bytes. -/
theorem pcsStatement_length (g : KeccakState → KeccakState) (claims : List Bytes) :
    (Id.run (Frame.pcsStatementWith (m := Id) g claims)).length = 40 := by
  simp [Frame.pcsStatementWith, Frame.statementOfHashesWith, Frame.h40With, LeanPcs.digestBytes_length]

/-- An honest commitment holds the words it was given. -/
theorem commit_words_id (g : KeccakState → KeccakState) {shape : Spec.LeanPcs.Shape} {w : Vector K (2 ^ shape.n)}
    {c : Spec.LeanPcs.Prover.Committed shape} (h : Spec.LeanPcs.Prover.commit (M := Id) g shape w = some c) : c.words =
      w := by
  unfold Spec.LeanPcs.Prover.commit at h
  split at h
  · have := Option.some.inj h
    rw [← this]
  · cases h

/-- A list of `n` elements as a point. -/
theorem toPoint_eq (point : List E) : toPoint point.length point = ⟨point.toArray, by simp⟩ := by
  apply Vector.ext
  intro i hi
  simp [toPoint]

/-- **A claim's bytes at a valid shape are well-formed.** -/
theorem wellFormed_claimBytes {shape : Spec.LeanPcs.Shape} (hv : shape.Valid) (c : Spec.LeanPcs.Commitment)
    (cl : Spec.LeanPcs.PcsClaim shape.n) : Frame.wellFormed (Spec.LeanPcs.claimBytes shape c cl) = true := by
  obtain ⟨n, r⟩ := shape
  have hn : n.toUInt8.toNat = n := by
    have : n ≤ 32 := hv.2.1
    interval_cases n <;> rfl
  have h16 : 16 ≤ n := hv.1
  have h32 : n ≤ 32 := hv.2.1
  simp only [Spec.LeanPcs.claimBytes, Spec.LeanPcs.Commitment.bytes, List.cons_append, List.nil_append,
    Frame.wellFormed,
    hn, LeanPcs.digestBytes_length, Frame.claimLen, Frame.rootLen, Frame.elementLen,
    List.length_cons, List.length_append, List.length_flatMap, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨rfl, by omega⟩, by unfold Frame.maxPcsVariables; omega⟩, ?_⟩
  simp [LeanPcs.length_elementBytes]
  ring

end

/-! ## Runs at a function -/

section
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
section Pure
variable {m : Type → Type} [Monad m] [LawfulMonad m] (g : KeccakState → KeccakState)
/-- `Id` into `m`. -/
def liftId {α : Type} (x : Id α) : m α := pure x.run

omit [LawfulMonad m] in
/-- `liftId` of `pure` is `pure`. -/
theorem liftId_pure {α : Type} (a : α) : liftId (m := m) (pure a : Id α) = pure a := rfl

/-- `liftId` commutes with `bind`. -/
theorem liftId_bind {α β : Type} (x : Id α) (f : α → Id β) :
    liftId (m := m) (x >>= f) = liftId x >>= fun a ↦ liftId (f a) := by
  simp [liftId]

/-- With a pure permutation `g`, `commit` in any lawful monad is `pure` of its run in `Id`. -/
theorem commit_pure (shape : Spec.LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) :
    Spec.LeanPcs.Prover.commit (M := m) (fun x ↦ pure (g x)) shape w =
      pure (Id.run (Spec.LeanPcs.Prover.commit (M := Id) g shape w)) :=
  (LeanPcs.Natural.commit_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g shape w).symm

end Pure
section Walk
end Walk
end

/-! ## The lazy permutation at a function -/

section
open OracleComp OracleSpec
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
/-- A query of a computation with no inverse call: a coin of `n`, or `π x`. -/
inductive FQuery where
  | coin (n : ℕ)
  | fwd (x : KeccakState)

/-- Its answers. -/
@[reducible] def FQuery.Answer : FQuery → Type
  | .coin n => Fin (n + 1)
  | .fwd _ => KeccakState

/-- **Computations of coins and forward calls.** -/
abbrev FComp := Rpm.Free FQuery PcsUse.Honest.FQuery.Answer

/-- The queries as the model's. -/
def FQuery.toRpm : (q : FQuery) → Rpm.Comp q.Answer
  | .coin n => Rpm.Free.ask (Rpm.Query.coin n)
  | .fwd x => Rpm.queryPermutation x

/-- **The embedding into the model.** -/
def embed {α : Type} (c : FComp α) : Rpm.Comp α := c.interp PcsUse.Honest.FQuery.toRpm

/-- The answers at a function `g`, the coins read off a tape (`0` past its end). -/
def fixedH (g : KeccakState → KeccakState) : (q : FQuery) → StateT (List ℕ) Id q.Answer
  | .coin n => fun t ↦ (⟨t.headD 0 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, t.tail)
  | .fwd x => pure (g x)

/-- **A computation at a function `g`**, its coins off a tape. -/
def evalAt {α : Type} (g : KeccakState → KeccakState) (c : FComp α) : StateT (List ℕ) Id α := c.interp (fixedH g)

/-- An embedded query reads in VCVio as the model's query, then the embedded continuation. -/
theorem toOracleComp_embed_query {α : Type} (q : FQuery) (k : q.Answer → FComp α) :
    Rpm.toOracleComp (embed (Rpm.Free.query q k)) =
      Rpm.toOracleComp (PcsUse.Honest.FQuery.toRpm q) >>= fun r ↦ Rpm.toOracleComp (embed (k r)) := by
  simp only [embed, Rpm.Free.interp_query, Rpm.toOracleComp_bind]

/-- **A coin's run**: a run of a coin step draws a coin `u` and runs the continuation at `u` from the same edges. -/
theorem exists_coin_of_mem_support {α : Type} {n : ℕ} {k : (FQuery.coin n).Answer → FComp α} {E : PcsUse.Edges}
    {r : α × PcsUse.Edges}
    (hr : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
      (Rpm.toOracleComp (embed (Rpm.Free.query (FQuery.coin n) k)))).run E)) :
    ∃ u : Fin (n + 1),
      r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (embed (k u)))).run E) := by
  have e : Rpm.toOracleComp (embed (Rpm.Free.query (PcsUse.Honest.FQuery.coin n) k)) =
      liftM (Common.RandomPermutationOracles.query (.inl n)) >>= fun u ↦ Rpm.toOracleComp (embed (k u)) := by
    rw [toOracleComp_embed_query]; rfl
  rw [e] at hr
  simp only [simulateQ_bind, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, support_bind,
    Set.mem_iUnion] at hr
  obtain ⟨s, hs, hr⟩ := hr
  have hs2 : s.2 = E := by
    simp only [Common.lazyRandomPermutationOracles] at hs
    simp only [add_apply_inl, StateT.run_monadLift, monadLift_self, bind_pure_comp, MonadAttach.support_map,
        support_liftM, OracleQuery.input_query, OracleQuery.cont_query, Set.range_id, Set.image_univ,
        Set.mem_range] at hs
    obtain ⟨u, rfl⟩ := hs
    rfl
  exact ⟨s.1, hs2 ▸ hr⟩

/-- **A forward call's run**: a run of a forward step answers `x` by some `y`, the edges grown to `E'` holding
`x ↦ y`, and runs the continuation at `y` from `E'`. -/
theorem exists_fwd_of_mem_support {α : Type} {x : KeccakState} {k : (FQuery.fwd x).Answer → FComp α}
    {E : PcsUse.Edges} {r : α × PcsUse.Edges}
    (hr : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
      (Rpm.toOracleComp (embed (Rpm.Free.query (FQuery.fwd x) k)))).run E)) :
    ∃ y E', LeanPcs.Complete.Ext E E' ∧ Common.forwardLookup E' x = some y ∧
      r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (embed (k y)))).run E') := by
  have e : Rpm.toOracleComp (embed (Rpm.Free.query (PcsUse.Honest.FQuery.fwd x) k)) =
      liftM (Common.RandomPermutationOracles.query (.inr (.forward x))) >>= fun u ↦
        Rpm.toOracleComp (embed (k u)) := by
    rw [toOracleComp_embed_query]; rfl
  rw [e] at hr
  simp only [simulateQ_bind, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, support_bind,
    Set.mem_iUnion] at hr
  obtain ⟨s, hs, hr⟩ := hr
  obtain ⟨hext, hlook⟩ := LeanPcs.Complete.forward_step x E s hs
  exact ⟨s.1, s.2, hext, hlook, hr⟩

/-- At a tape starting with the coin `u`, a coin step runs its continuation at `u` on the rest. -/
theorem evalAt_coin_run {α : Type} (g : KeccakState → KeccakState) {n : ℕ} (k : (FQuery.coin n).Answer → FComp α)
    (u : Fin (n + 1)) (t : List ℕ) :
    (evalAt g (Rpm.Free.query (FQuery.coin n) k)).run (u.val :: t) = (evalAt g (k u)).run t := by
  have hv : (⟨u.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = u :=
    Fin.ext (Nat.mod_eq_of_lt u.isLt)
  show (fixedH g (.coin n) >>= fun r ↦ evalAt g (k r)).run (u.val :: t) = _
  simp only [fixedH, StateT.run_bind]
  show (evalAt g (k ⟨u.val % (n + 1), _⟩)).run t = _
  rw [hv]

/-- A forward step runs its continuation at `g x`. -/
theorem evalAt_fwd_run {α : Type} (g : KeccakState → KeccakState) {x : KeccakState}
    (k : (FQuery.fwd x).Answer → FComp α) (t : List ℕ) :
    (evalAt g (Rpm.Free.query (FQuery.fwd x) k)).run t = (evalAt g (k (g x))).run t := rfl

/-- **A run of a computation of coins and forward calls is its value at a function agreeing with the final edges.** -/
theorem bridge {α : Type} (g : KeccakState → KeccakState) :
    ∀ (c : FComp α) (E : PcsUse.Edges) (r : α × PcsUse.Edges),
      r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (embed c))).run E) →
      LeanPcs.Complete.Ext E r.2 ∧
        ((∀ x y, Common.forwardLookup r.2 x = some y → g x = y) → ∃ t : List ℕ, ((evalAt g c).run t).1 = r.1)
  | .pure a, E, r, hr => by
    have h0 : Rpm.toOracleComp (embed (Rpm.Free.pure a : FComp α)) = pure a := rfl
    rw [h0] at hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨LeanPcs.Complete.Ext.refl _, fun _ ↦ ⟨[], rfl⟩⟩
  | .query (.coin n) k, E, r, hr => by
    obtain ⟨u, hr⟩ := exists_coin_of_mem_support hr
    obtain ⟨hext, heval⟩ := bridge g (k u) E r hr
    refine ⟨hext, fun hg ↦ ?_⟩
    obtain ⟨t, ht⟩ := heval hg
    exact ⟨u.val :: t, by rw [evalAt_coin_run]; exact ht⟩
  | .query (.fwd x) k, E, r, hr => by
    obtain ⟨y, E', hext1, hlook, hr⟩ := exists_fwd_of_mem_support hr
    obtain ⟨hext2, heval⟩ := bridge g (k y) E' r hr
    refine ⟨hext1.trans hext2, fun hg ↦ ?_⟩
    have hgx : g x = y := hg x y (hext2 x y hlook)
    obtain ⟨t, ht⟩ := heval hg
    exact ⟨t, by rw [evalAt_fwd_run, hgx]; exact ht⟩

end

/-! ## Embedded computations -/

section
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
section Natural
variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)
include hpure hbind
end Natural
/-- `π x`. -/
def fwdF (x : KeccakState) : FComp KeccakState := Rpm.Free.ask (PcsUse.Honest.FQuery.fwd x)

/-- `embed` of `pure` is `pure`. -/
theorem embed_pure {α : Type} (a : α) : embed (pure a : FComp α) = pure a := rfl

/-- `embed` commutes with `bind`. -/
theorem embed_bind {α β : Type} (c : FComp α) (f : α → FComp β) : embed (c >>= f) = embed c >>= fun a ↦ embed (f a) :=
  Rpm.Free.interp_bind _ c f

/-- `embed (fwdF x)` is the model's `π x`. -/
theorem embed_fwdF (x : KeccakState) : embed (fwdF x) = Rpm.queryPermutation x := by
  simp only [embed, fwdF, Rpm.Free.interp_ask, PcsUse.Honest.FQuery.toRpm]

/-- `evalAt g` commutes with `bind`. -/
theorem evalAt_bind {α β : Type} (g : KeccakState → KeccakState) (c : FComp α) (f : α → FComp β) :
    evalAt g (c >>= f) = evalAt g c >>= fun a ↦ evalAt g (f a) :=
  Rpm.Free.interp_bind _ c f

/-- At `g`, `fwdF x` is `g x`. -/
theorem evalAt_fwdF (g : KeccakState → KeccakState) (x : KeccakState) : evalAt g (fwdF x) = pure (g x) := by
  simp only [evalAt, fwdF, Rpm.Free.interp_ask, fixedH]

end

/-! ## Staged runs -/

section
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
section Stages
variable {m : Type → Type} [Monad m]

/-- **A value, or the stop `e`.** -/
def someOr {α ε' : Type} (x : m (Option α)) (e : ε') : ExceptT ε' m α := do
  let some a ← (x : m _) | throw e
  pure a

end Stages
section Runs
variable {m : Type → Type} [Monad m] [LawfulMonad m] {ε α β : Type}

omit [LawfulMonad m] in
theorem run_lift (x : m α) : (monadLift x : ExceptT ε m α).run = Except.ok <$> x := by
  simp only [ExceptT.run_monadLift, monadLift_self]

end Runs
section AlwaysE
open PcsUse (Always always_bind always_pure always_map)
variable {ε α β : Type}
/-- **Every stop of a staged computation has `P`.** -/
def AlwaysE (x : ExceptT ε Rpm.Comp α) (P : ε → Prop) : Prop :=
  Always x.run fun r ↦ ∀ e, r = .error e → P e

theorem AlwaysE.mono {x : ExceptT ε Rpm.Comp α} {P Q : ε → Prop} (h : AlwaysE x P) (hPQ : ∀ e, P e → Q e) :
    AlwaysE x Q :=
  Always.mono (fun _ hr e he ↦ hPQ e (hr e he)) h

/-- A bind's stops satisfy `P` if both parts' stops do. -/
theorem alwaysE_bind {x : ExceptT ε Rpm.Comp α} {f : α → ExceptT ε Rpm.Comp β} {P : ε → Prop}
    (hx : AlwaysE x P) (hf : ∀ a, AlwaysE (f a) P) : AlwaysE (x >>= f) P := by
  unfold AlwaysE at *
  rw [ExceptT.run_bind]
  refine always_bind hx fun r hr ↦ ?_
  rcases r with e | a
  · exact fun e' he ↦ by cases he; exact hr e rfl
  · exact hf a

/-- A lifted computation never stops. -/
theorem alwaysE_lift (c : Rpm.Comp α) (P : ε → Prop) : AlwaysE (monadLift c : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysE
  rw [run_lift]
  exact always_map ((PcsUse.Chain.always_true c).mono fun _ _ e he ↦ by cases he)

/-- `pure` never stops. -/
theorem alwaysE_pure (a : α) (P : ε → Prop) : AlwaysE (pure a : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysE
  rw [ExceptT.run_pure]
  exact fun e he ↦ by cases he

/-- `throw e` satisfies `AlwaysE` when `P e`. -/
theorem alwaysE_throw {e : ε} {P : ε → Prop} (h : P e) : AlwaysE (throw e : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysE
  rw [ExceptT.run_throw]
  exact fun e' he ↦ by cases he; exact h

variable (draw : UInt64 → ℕ → Rpm.Comp (List K))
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

/-- A stop's outcome or the run's. -/
def mergeE {α : Type} : Except α α → α
  | .ok a => a
  | .error a => a

end

/-! ## Comparing staged games -/

section
open OracleComp OracleSpec
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
open PcsUse (Always)
/-- **A computation whose every path ends in `P`** is a computation of `{a // P a}`. -/
theorem exists_subtype_of_always {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Comp α}, Always c P → ∃ c' : Rpm.Comp {a // P a}, Subtype.val <$> c' = c
  | .pure a, h => ⟨pure ⟨a, h⟩, rfl⟩
  | .query q k, h => by
    choose k' hk' using fun r ↦ exists_subtype_of_always (c := k r) (h r)
    refine ⟨.query q k', ?_⟩
    show Rpm.Free.query q (fun r ↦ Subtype.val <$> k' r) = _
    congr 1
    funext r
    exact hk' r

/-- **Games that start alike compare by their continuations at the values the start can return.** -/
theorem Pr_runFrom_bind_mono_always {α β γ : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) (g : α → Rpm.Comp γ)
    {P : α → Prop} (hc : Always c P) (p : β → Prop) (q : γ → Prop)
    (h : ∀ a, P a → ∀ E, Pr{let y ← PcsUse.runFrom (f a) E}[p y] ≤ Pr{let y ← PcsUse.runFrom (g a) E}[q y])
    (E : PcsUse.Edges) :
    Pr{let y ← PcsUse.runFrom (c >>= f) E}[p y] ≤ Pr{let y ← PcsUse.runFrom (c >>= g) E}[q y] := by
  obtain ⟨c', rfl⟩ := exists_subtype_of_always hc
  rw [bind_map_left, bind_map_left]
  exact PcsUse.Pr_runFrom_bind_mono c' _ _ p q (fun a E' ↦ h a.1 a.2 E') E

/-- Two properties of every value of a computation hold together. -/
theorem always_and {α : Type} {P Q : α → Prop} :
    ∀ {c : Rpm.Comp α}, Always c P → Always c Q → Always c fun a ↦ P a ∧ Q a
  | .pure _, h1, h2 => ⟨h1, h2⟩
  | .query _ k, h1, h2 => fun r ↦ always_and (c := k r) (h1 r) (h2 r)

/-- **An event no path ends in** has probability zero, from any edges. -/
theorem Pr_runFrom_eq_zero_of_always {α : Type} {c : Rpm.Comp α} {P : α → Prop} (hc : Always c P)
    (p : α → Prop) (h : ∀ a, P a → ¬ p a) (E : PcsUse.Edges) : Pr{let y ← PcsUse.runFrom c E}[p y] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hp ↦
    h y (PcsUse.mem_support_of_always hc y (support_simulateQ_run'_subset _ _ _ hy)) hp

section SomeOr
variable {m : Type → Type} [Monad m] [LawfulMonad m] {ε α β : Type}
/-- `someOr x e` then `k` runs `k` on `some a` and stops with `e` on `none`. -/
theorem run_someOr_bind (x : m (Option α)) (e : ε) (k : α → ExceptT ε m β) :
    (someOr x e >>= k).run = x >>= fun o ↦ match o with
      | some a => (k a).run
      | none => pure (.error e) := by
  unfold someOr
  rw [bind_assoc, Base.run_lift_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | a
  · simp only [Base.throw_bind', ExceptT.run_throw]
  · simp only [pure_bind]

/-- Every stop of `someOr x e` satisfies `P` when `P e`. -/
theorem alwaysE_someOr (x : Rpm.Comp (Option α)) {e : ε} {P : ε → Prop} (h : P e) : AlwaysE (someOr x e) P := by
  unfold someOr
  refine alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_
  rcases o with _ | a
  · exact alwaysE_throw h
  · exact alwaysE_pure _ _

end SomeOr
end

/-! ## Costs and refusals -/

section
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol Spec
  LeanVM.Protocol
  LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
open PcsUse (Always)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono)
open LeanPcs.Zk.Masked.Calls (commitCost openCost)
section CostE
variable {ε α β : Type}
/-- **A staged computation's calls.** -/
abbrev CostE (x : ExceptT ε Rpm.Comp α) (a : ℕ) : Prop := x.run.QueryCostAtMost Rpm.permutationCallCost a

/-- A staged bind's calls are at most the sum of its two parts'. -/
theorem costE_bind {x : ExceptT ε Rpm.Comp α} {f : α → ExceptT ε Rpm.Comp β} {a b : ℕ} (hx : CostE x a)
    (hf : ∀ v, CostE (f v) b) : CostE (x >>= f) (a + b) := by
  unfold CostE
  rw [ExceptT.run_bind]
  refine cost_bind hx fun r ↦ ?_
  rcases r with e | v
  · exact trivial
  · exact hf v

/-- Lifting a computation keeps its bound on calls. -/
theorem costE_lift {c : Rpm.Comp α} {a : ℕ} (h : c.QueryCostAtMost Rpm.permutationCallCost a) :
    CostE (monadLift c : ExceptT ε Rpm.Comp α) a := by
  unfold CostE
  rw [run_lift]
  exact cost_map _ h

/-- `pure` makes no call. -/
theorem costE_pure (v : α) (a : ℕ) : CostE (pure v : ExceptT ε Rpm.Comp α) a := by
  unfold CostE
  rw [ExceptT.run_pure]
  exact trivial

/-- `throw` makes no call. -/
theorem costE_throw (e : ε) (a : ℕ) : CostE (throw e : ExceptT ε Rpm.Comp α) a := by
  unfold CostE
  rw [ExceptT.run_throw]
  exact trivial

/-- A staged computation's bound on calls can be raised. -/
theorem costE_mono {x : ExceptT ε Rpm.Comp α} {a b : ℕ} (h : CostE x a) (hab : a ≤ b) : CostE x b :=
  cost_mono h hab

/-- `someOr x e` keeps `x`'s bound on calls. -/
theorem costE_someOr {x : Rpm.Comp (Option α)} {a : ℕ} (h : x.QueryCostAtMost Rpm.permutationCallCost a) (e : ε) :
    CostE (someOr x e) a := by
  unfold someOr
  rw [← Nat.add_zero a]
  refine costE_bind (costE_lift h) fun o ↦ ?_
  rcases o with _ | v
  · exact costE_throw _ _
  · exact costE_pure _ _

/-- **Every value of a staged computation has `P`.** -/
def AlwaysOk (x : ExceptT ε Rpm.Comp α) (P : α → Prop) : Prop :=
  Always x.run fun r ↦ ∀ v, r = .ok v → P v

/-- `AlwaysOk` composes through `bind`. -/
theorem alwaysOk_bind {x : ExceptT ε Rpm.Comp α} {f : α → ExceptT ε Rpm.Comp β} {P : α → Prop} {Q : β → Prop}
    (hx : AlwaysOk x P) (hf : ∀ a, P a → AlwaysOk (f a) Q) : AlwaysOk (x >>= f) Q := by
  unfold AlwaysOk at *
  rw [ExceptT.run_bind]
  refine PcsUse.always_bind hx fun r hr ↦ ?_
  rcases r with e | a
  · exact fun v hv ↦ by cases hv
  · exact hf a (hr a rfl)

/-- A lifted computation's values have `P` if the computation's always do. -/
theorem alwaysOk_lift (c : Rpm.Comp α) {P : α → Prop} (h : Always c P) :
    AlwaysOk (monadLift c : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysOk
  rw [run_lift]
  exact PcsUse.always_map (h.mono fun a ha v hv ↦ by cases hv; exact ha)

/-- Every staged computation is `AlwaysOk` for `True`. -/
theorem alwaysOk_true (x : ExceptT ε Rpm.Comp α) : AlwaysOk x fun _ ↦ True :=
  (PcsUse.Chain.always_true _).mono fun _ _ _ _ ↦ trivial

/-- `pure v` is `AlwaysOk` when `P v`. -/
theorem alwaysOk_pure {v : α} {P : α → Prop} (h : P v) : AlwaysOk (pure v : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysOk
  rw [ExceptT.run_pure]
  exact fun v' hv ↦ by cases hv; exact h

/-- `throw` is `AlwaysOk` for any predicate. -/
theorem alwaysOk_throw (e : ε) (P : α → Prop) : AlwaysOk (throw e : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysOk
  rw [ExceptT.run_throw]
  exact fun v hv ↦ by cases hv

/-- **A sequence's calls**, the second part's counted on the values the first can return. -/
theorem costE_bind_always {x : ExceptT ε Rpm.Comp α} {f : α → ExceptT ε Rpm.Comp β} {P : α → Prop} {a b : ℕ}
    (hx : CostE x a) (hP : AlwaysOk x P) (hf : ∀ v, P v → CostE (f v) b) : CostE (x >>= f) (a + b) := by
  unfold CostE
  rw [ExceptT.run_bind]
  refine PcsUse.Chain.cost_bind_always hx hP fun r hr ↦ ?_
  rcases r with e | v
  · exact trivial
  · exact hf v (hr v rfl)

end CostE
end

/-! ## Stops with the transcript -/

section
attribute [local irreducible] Spec.Membership.deployedIndex Spec.Membership.membership
  Spec.Membership.membershipBuilder
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol Spec
  LeanVM.Protocol
  LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
open PcsUse (Always)
open Security.Frame (recorded)
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)
section AlwaysR
variable {ε α β : Type}
/-- **Every recorded path of a staged computation ends in `P`** of its result and its log's transcript. -/
def AlwaysR (x : ExceptT ε Rpm.Comp α) (P : Except ε α → LeanVM.PermutationTranscript → Prop) : Prop :=
  Always (recorded x.run) fun p ↦ P p.1 (LeanPcs.commitQueries p.2)

theorem AlwaysR.mono {x : ExceptT ε Rpm.Comp α} {P Q : Except ε α → LeanVM.PermutationTranscript → Prop}
    (h : AlwaysR x P) (hPQ : ∀ r T, P r T → Q r T) : AlwaysR x Q :=
  Always.mono (fun _ hp ↦ hPQ _ _ hp) h

/-- `AlwaysR` composes through `bind`, the transcripts appended. -/
theorem alwaysR_bind {x : ExceptT ε Rpm.Comp α} {f : α → ExceptT ε Rpm.Comp β}
    {P : Except ε α → LeanVM.PermutationTranscript → Prop} {Q : Except ε β → LeanVM.PermutationTranscript → Prop}
    (hx : AlwaysR x P) (herr : ∀ e T, P (.error e) T → Q (.error e) T)
    (hf : ∀ a T, P (.ok a) T → AlwaysR (f a) fun r T' ↦ Q r (T ++ T')) : AlwaysR (x >>= f) Q := by
  unfold AlwaysR
  rw [ExceptT.run_bind]
  refine PcsUse.always_recorded_bind hx fun p hp ↦ ?_
  obtain ⟨r, L⟩ := p
  rcases r with e | a
  · show Q (.error e) (LeanPcs.commitQueries (L ++ []))
    rw [List.append_nil]
    exact herr e _ hp
  · show Always (recorded (f a).run) fun p' ↦ Q p'.1 (LeanPcs.commitQueries (L ++ p'.2))
    refine Always.mono (fun p' hp' ↦ ?_) (hf a _ hp)
    rw [PcsUse.commitQueries_append]
    exact hp'

theorem alwaysR_lift (c : Rpm.Comp α) {P : Except ε α → LeanVM.PermutationTranscript → Prop}
    (h : Always (recorded c) fun p ↦ P (.ok p.1) (LeanPcs.commitQueries p.2)) :
    AlwaysR (monadLift c : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysR
  rw [run_lift, PcsUse.recorded_map]
  exact PcsUse.always_map h

/-- A lifted computation, then a staged one. -/
theorem alwaysR_lift_bind (c : Rpm.Comp α) {f : α → ExceptT ε Rpm.Comp β} {R : α → LeanVM.PermutationTranscript → Prop}
    {Q : Except ε β → LeanVM.PermutationTranscript → Prop}
    (h : Always (recorded c) fun p ↦ R p.1 (LeanPcs.commitQueries p.2))
    (hf : ∀ a T, R a T → AlwaysR (f a) fun r T' ↦ Q r (T ++ T')) :
    AlwaysR ((monadLift c : ExceptT ε Rpm.Comp α) >>= f) Q :=
  alwaysR_bind (P := fun r T ↦ ∃ a, r = .ok a ∧ R a T)
    (alwaysR_lift c (h.mono fun p hp ↦ ⟨p.1, rfl, hp⟩)) (fun _ _ ⟨_, h, _⟩ ↦ by cases h)
    fun a T ⟨a', ha, hR⟩ ↦ (by cases ha; exact hf a T hR)

/-- `pure a` is `AlwaysR` when `P` holds of `a` with the empty transcript. -/
theorem alwaysR_pure (a : α) {P : Except ε α → LeanVM.PermutationTranscript → Prop} (h : P (.ok a) []) :
    AlwaysR (pure a : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysR
  rw [ExceptT.run_pure]
  exact h

/-- `throw e` is `AlwaysR` when `P` holds of `e` with the empty transcript. -/
theorem alwaysR_throw (e : ε) {P : Except ε α → LeanVM.PermutationTranscript → Prop} (h : P (.error e) []) :
    AlwaysR (throw e : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysR
  rw [ExceptT.run_throw]
  exact h

end AlwaysR
open Classical in
end

/-! ## Stops that never happen -/

section
attribute [local irreducible] Spec.Membership.deployedIndex Spec.Membership.membership
  Spec.Membership.membershipBuilder
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
/-- A commitment at a valid shape is always `some`. -/
theorem always_commit_some {shape : Spec.LeanPcs.Shape} (hv : shape.Valid) (w : Vector K (2 ^ shape.n)) :
    PcsUse.Always (Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape w) fun o ↦ o.isSome := by
  obtain ⟨first, rest, hl, -⟩ := LeanPcs.Complete.exists_ladder hv
  unfold Spec.LeanPcs.Prover.commit
  rw [hl]
  exact PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ rfl

/-- A lifted `c` with values in `R`, then `f` with stops in `P` on `R`, stops only in `P`. -/
theorem alwaysE_lift_bind {ε α β : Type} (c : Rpm.Comp α) {f : α → ExceptT ε Rpm.Comp β} {R : α → Prop}
    {P : ε → Prop} (hc : PcsUse.Always c R) (hf : ∀ a, R a → AlwaysE (f a) P) :
    AlwaysE ((monadLift c : ExceptT ε Rpm.Comp α) >>= f) P := by
  unfold AlwaysE
  rw [Base.run_lift_bind]
  exact PcsUse.always_bind hc hf

end

/-! ## Probabilities -/

section
open OracleComp OracleSpec
open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
/-- `evalAt g` of `pure` is `pure`. -/
theorem evalAt_morphism_pure (g : KeccakState → KeccakState) {α : Type} (a : α) :
    evalAt g (pure a : FComp α) = pure a := rfl

/-- An outcome of a bind run from `E` comes from an outcome of `c` and its edges. -/
theorem mem_support_runFrom_bind {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {E : PcsUse.Edges} {y : β}
    (h : y ∈ support (PcsUse.runFrom (c >>= f) E)) :
    ∃ p ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run E),
      y ∈ support (PcsUse.runFrom (f p.1) p.2) := by
  rw [PcsUse.runFrom_bind, mem_support_bind_iff] at h
  exact h

/-- An outcome of `runFrom` is the result of an outcome with its final edges. -/
theorem mem_support_runFrom {α : Type} {c : Rpm.Comp α} {E : PcsUse.Edges} {y : α}
    (h : y ∈ support (PcsUse.runFrom c E)) :
    ∃ r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run E), r.1 = y := by
  unfold PcsUse.runFrom at h
  rw [StateT.run'_eq, support_map] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, hr, rfl⟩

/-- A coin computation's probabilities are at most `1`. -/
theorem Pr_le_one {α : Type} : ∀ (c : Rpm.Coins α) (p : α → Prop), Rpm.Pr c p ≤ 1
  | .pure a, p => by
    rw [Rpm.Pr_pure]
    split_ifs <;> norm_num
  | .query n k, p => by
    rw [Rpm.Pr_query, div_le_one (by positivity)]
    have h := List.sum_le_length_nsmul (List.ofFn fun i ↦ Rpm.Pr (k i) p) 1 fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact Pr_le_one (k i) p
    simp only [List.length_ofFn, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h

/-- A game's probabilities are at most `1`. -/
theorem Pr_run_le_one {α : Type} (c : Rpm.Comp α) (p : α → Prop) : Rpm.Pr (Rpm.run c) p ≤ 1 :=
  Pr_le_one _ p

end

end PcsUse.Honest

end
