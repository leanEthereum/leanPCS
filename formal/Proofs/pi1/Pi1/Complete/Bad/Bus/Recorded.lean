-- New here: the honest run's calls of `C1`'s commitment and of the bus draw are recorded.
module

public import Pi1.Complete.Bad.Bus.Main
public import Pi1.Complete.Bad.Chain.Point
public import Pi1.Complete.Core.Batch.Reads

/-!
# The honest calls of `C1`'s commitment and of the bus draw are recorded

**The logging run** (`logAt g`): a computation of coins and forward calls at `g`, its coins off a tape, each forward
input logged; its log is the forward inputs (`fwdLog`) reversed (`logAt_run`). leanPCS's tree commutes with it, so
**the calls of a commitment's tree** (`treeCalls`, its run logging `logPerm g`) are forward inputs of the commitment as
forward calls (`buildTreeM_log`, `treeCalls_mem`).

**The honest tail's calls** (`PC`'s `tail_recorded`: every forward input of the honest tail at the final edges'
function is an edge): `C1`'s commitment's (`c1Call_mem_tail`) and the bus draw's single call, on the block of the bus
message (`busCall_mem_tail`). So **`honestRecorded : HonestRecorded`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs.Complete Pi1.Complete.Glue
open Membership.Completeness (FComp FQuery evalAt fixedH fwdF evalAt_bind evalAt_fwdF)

/-! ## The logging run -/

/-- The monad of the logging run: the coins' tape, then the log of forward inputs. -/
abbrev LogM := StateT (List ℕ) (StateM (List KeccakState))

/-- The answers at `g`, the coins off a tape, each forward input logged. -/
def logH (g : KeccakState → KeccakState) : (q : FQuery) → LogM q.Answer
  | .coin n => fun t ↦ pure (⟨t.headD 0 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, t.tail)
  | .fwd x => fun t ↦ do
      modify (x :: ·)
      pure (g x, t)

/-- **A computation at `g`, its forward inputs logged.** -/
def logAt (g : KeccakState → KeccakState) {α : Type} (c : FComp α) : LogM α := c.interp (logH g)

/-- **The logging run**: the value at `g`, and the forward inputs, newest first, before the log. -/
theorem logAt_run (g : KeccakState → KeccakState) {α : Type} :
    ∀ (c : FComp α) (t : List ℕ) (L : List KeccakState),
      ((logAt g c).run t).run L = ((evalAt g c).run t, (fwdLog g c t).reverse ++ L)
  | .pure _, _, _ => rfl
  | .query (.coin n) k, t, L => by
    have ih := logAt_run g (k ⟨t.headD 0 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) t.tail L
    exact ih
  | .query (.fwd x) k, t, L => by
    have ih := logAt_run g (k (g x)) t (x :: L)
    show ((logAt g (k (g x))).run t).run (x :: L) = _
    rw [ih]
    show _ = ((evalAt g (k (g x))).run t, (x :: fwdLog g (k (g x)) t).reverse ++ L)
    rw [List.reverse_cons, List.append_assoc]
    rfl

theorem logAt_pure (g : KeccakState → KeccakState) {α : Type} (a : α) : logAt g (pure a : FComp α) = pure a := rfl

theorem logAt_bind (g : KeccakState → KeccakState) {α β : Type} (c : FComp α) (f : α → FComp β) :
    logAt g (c >>= f) = logAt g c >>= fun a ↦ logAt g (f a) :=
  Rpm.Free.interp_bind _ c f

/-- One forward call, logged: the logging permutation, the tape kept. -/
theorem logAt_fwdF (g : KeccakState → KeccakState) (x : KeccakState) :
    logAt g (fwdF x) = StateT.lift (logPerm g x) := by
  funext t
  show (logH g (.fwd x) >>= fun r ↦ pure r) t = _
  simp only [bind_pure]
  rfl

theorem lift_pure {α : Type} (a : α) :
    (StateT.lift (pure a : StateM (List KeccakState) α) : LogM α) = pure a := rfl

theorem lift_bind {α β : Type} (x : StateM (List KeccakState) α) (f : α → StateM (List KeccakState) β) :
    (StateT.lift (x >>= f) : LogM β) = StateT.lift x >>= fun a ↦ StateT.lift (f a) := by
  funext t
  simp only [StateT.lift, StateT.bind, bind_assoc, pure_bind]
  rfl

/-- **The tree's calls are its forward inputs**, reversed, at any tape. -/
theorem buildTreeM_log (g : KeccakState → KeccakState) (height : ℕ) (word : LeanVM.Protocol.Compile.Word)
    (t : List ℕ) :
    ((LeanPcs.Prover.buildTreeM (M := StateM (List KeccakState)) (logPerm g) height word).run []).2 =
      (fwdLog g (LeanPcs.Prover.buildTreeM fwdF height word) t).reverse := by
  have h1 : logAt g (LeanPcs.Prover.buildTreeM fwdF height word) =
      LeanPcs.Prover.buildTreeM (fun x ↦ logAt g (fwdF x)) height word :=
    LeanPcs.Natural.buildTreeM_natural (fun {_} x ↦ logAt g x) (fun a ↦ logAt_pure g a)
      (fun x f ↦ logAt_bind g x f) fwdF height word
  have h2 : (fun x ↦ logAt g (fwdF x)) = fun x ↦ StateT.lift (logPerm g x) := funext (logAt_fwdF g)
  have h3 : LeanPcs.Prover.buildTreeM (fun x ↦ (StateT.lift (logPerm g x) : LogM KeccakState)) height word =
      StateT.lift (LeanPcs.Prover.buildTreeM (logPerm g) height word) :=
    (LeanPcs.Natural.buildTreeM_natural (fun {_} x ↦ (StateT.lift x : LogM _)) (fun a ↦ lift_pure a)
      (fun x f ↦ lift_bind x f) (logPerm g) height word).symm
  have hrun := logAt_run g (LeanPcs.Prover.buildTreeM fwdF height word) t []
  rw [h1, h2, h3] at hrun
  have h4 := congrArg Prod.snd hrun
  simp only [List.append_nil] at h4
  rw [← h4]
  rfl

/-- **A call of the commitment's tree is a forward input of the commitment**, at any tape. -/
theorem treeCalls_mem {g : KeccakState → KeccakState} {shape : LeanPcs.Shape} {w : Vector K (2 ^ shape.n)}
    {c : KeccakState} (h : c ∈ treeCalls g shape w) (t : List ℕ) :
    c ∈ fwdLog g (LeanPcs.Prover.commit fwdF shape w) t := by
  unfold treeCalls at h
  unfold LeanPcs.Prover.commit
  split at h
  · rename_i first rest hl
    simp only [hl]
    rw [fwdLog_bind]
    refine List.mem_append_left _ ?_
    rw [buildTreeM_log g _ _ t] at h
    exact List.mem_reverse.mp h
  · simp at h

/-! ## The writer to the bus draw -/

section Writer

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- **The writer's loop over the row counts** writes their bytes, in any lawful monad. -/
theorem forIn_sendInteger_run' (vs : List Nat) (c : KeccakChannel) :
    (forIn vs PUnit.unit fun rows (_ : PUnit) ↦ do
        sendInteger rows 4
        pure (ForInStep.yield PUnit.unit) : WriterM m PUnit).run c = pure (⟨⟩, c.write (countsBytes vs)) := by
  induction vs generalizing c with
  | nil => simp [countsBytes, write_nil]
  | cons v vs ih =>
    rw [List.forIn_cons]
    simp only [StateT.run_bind, sendInteger_run, StateT.run_pure, pure_bind]
    rw [ih, write_write]
    rfl

/-- **The writer to the bus draw, run**: the row counts, `C1`'s root and out-of-domain answer written, then the wide
draw of four. -/
theorem frontA_run' (trace : Trace) (c1 : LeanPcs.Commitment) (c : KeccakChannel) :
    (frontA π trace c1).run c =
      (((c.write (countsBytes trace.shape.tableRows)).write (LeanPcs.digestBytes c1.root)).write
        (scalarBytes c1.oodValue)).sampleWideWith π 4 := by
  unfold frontA
  simp only [StateT.run_bind, forIn_sendInteger_run', sendRoot_run, send_run, sampleWideW_run, pure_bind]

end Writer

/-! ## The honest tail's calls -/

variable (g : KeccakState → KeccakState)

/-- A forward input of a commitment is one of its staged commitment followed by anything. -/
theorem mem_commitS_left {ε β : Type} {err : Fail → ε} {shape : LeanPcs.Shape} {w : Vector K (2 ^ shape.n)}
    {f : LeanPcs.Prover.Committed shape → ExceptT ε FComp β} {t : List ℕ} {y : KeccakState}
    (h : y ∈ fwdLog g (LeanPcs.Prover.commit fwdF shape w) t) :
    y ∈ fwdLog g ((commitS fwdF err shape w >>= f).run) t := by
  unfold commitS someOrS
  rw [bind_assoc]
  exact mem_lift_bind_left g h

/-- **The calls of `C1`'s commitment are the honest tail's.** -/
theorem c1Call_mem_tail (deployment : Deployment) (commitment : LeanPcs.Commitment) (choice : Security.Pi1.CompletenessChoice)
    {trace : Trace} (htr : traceOf deployment.shape deployment.program choice.publicInput choice.witness = some trace)
    (t : List ℕ) {y : KeccakState}
    (h : y ∈ fwdLog g (LeanPcs.Prover.commit fwdF (c1Shape trace.shape) (c1Words trace (qflockOf trace))) t) :
    y ∈ fwdLog g (tailG fwdF deployment commitment choice) t := by
  unfold tailG
  rw [fwdLog_map, ExceptT.run_bind]
  refine mem_fwdLog_bind_left g ?_
  unfold proveAll
  simp only [htr]
  exact mem_commitS_left g h

/-- **The bus draw's call is the honest tail's**: the block of the bus message, given the honest run's values at `g`
up to the seed. -/
theorem busCall_mem_tail (deployment : Deployment) (commitment : LeanPcs.Commitment) (choice : Security.Pi1.CompletenessChoice)
    {trace : Trace} (htr : traceOf deployment.shape deployment.program choice.publicInput choice.witness = some trace)
    {c1 : LeanPcs.Prover.Committed (c1Shape trace.shape)}
    (hc1 : Id.run (LeanPcs.Prover.commit (M := Id) g (c1Shape trace.shape) (c1Words trace (qflockOf trace))) = some c1)
    {f : LeanPcs.Prover.Committed (setupShape deployment.shape)}
    (hf : Id.run (LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
      (setupWords deployment.program deployment.shape)) = some f)
    (hlen : (busMsg (Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) deployment.shape deployment.programIv
      choice.publicInput f.commitment)) trace c1.commitment).length < LeanVM.Protocol.KeccakHash.rate)
    (t : List ℕ) :
    blockOf (busMsg (Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) deployment.shape deployment.programIv
      choice.publicInput f.commitment)) trace c1.commitment) ∈ fwdLog g (tailG fwdF deployment commitment choice) t := by
  unfold tailG
  rw [fwdLog_map, ExceptT.run_bind]
  refine mem_fwdLog_bind_left g ?_
  unfold proveAll
  simp only [htr]
  refine mem_commitS_bind g hc1 ?_
  refine mem_commitS_bind g hf ?_
  refine mem_lift_bind g (evalAt_run_of_eq (evalAt_seedOf g _ _ _ _) t) ?_
  refine mem_lift_bind_left g ?_
  rw [Glue.front_eq]
  refine mem_writer_bind_left g ?_
  rw [frontA_run', sampleWideWith_eq, fwdLog_map, keccak256RateWith, fwdLog_map, absorbing_writes]
  have e : ∀ s : Bytes, s ++ (countsBytes trace.shape.tableRows ++ LeanPcs.digestBytes c1.commitment.root ++
      scalarBytes c1.commitment.oodValue) = busMsg s trace c1.commitment := fun s ↦ by
    simp [busMsg, List.append_assoc]
  rw [e, keccakStateWith_single _ _ hlen, fwdLog_fwdF]
  exact List.mem_singleton_self _

/-! ## Recorded -/

/-- An edge's input is answered forward by the edges. -/
theorem forwardLookup_isSome_of_mem : ∀ (E : PermutationEdges KeccakState) (x y : KeccakState),
    (x, y) ∈ E → ∃ y', forwardLookup E x = some y'
  | [], _, _, h => by simp at h
  | (a, b) :: E, x, y, h => by
    simp only [forwardLookup]
    split_ifs with hax
    · exact ⟨b, rfl⟩
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h).symm hax
      · exact forwardLookup_isSome_of_mem E x y h

/-- **The honest calls are recorded**: on every outcome in scope, the calls of `C1`'s commitment at the final edges'
function and the bus draw's call are edges. -/
theorem honestRecorded : HonestRecorded := by
  intro deployment hd adversary Q hQ hQs r hr hv trace c1 f seed ht hs
  obtain ⟨cs, -, -, tape, hrec⟩ := tail_recorded deployment hd adversary Q hQ hQs r hr
  obtain ⟨hc1, f', hf', hseed⟩ := startAt_some hs
  have htr : traceOf deployment.shape deployment.program r.1.choice.publicInput r.1.choice.witness = some trace := ht
  refine ⟨fun c hc ↦ forwardLookup_isSome_of_mem r.2 c _ (hrec c (c1Call_mem_tail _ deployment cs.commitment
    r.1.choice htr tape (treeCalls_mem hc tape))), ?_⟩
  obtain ⟨hkv, hfit, -⟩ := id hv
  obtain ⟨-, hlen6, -⟩ := Core.Trace.traceSizes_of hkv hfit (validate_of hd) htr
  have hml := length_busMsg (seedOf_length_id (LeanPcs.Complete.gOf r.2) deployment.shape deployment.programIv
    r.1.choice.publicInput f'.commitment) hlen6 c1.commitment
  have hlt : (busMsg (Id.run (seedOf (m := Id) (fun x ↦ pure (LeanPcs.Complete.gOf r.2 x)) deployment.shape
      deployment.programIv r.1.choice.publicInput f'.commitment)) trace c1.commitment).length <
      LeanVM.Protocol.KeccakHash.rate := by
    rw [hml]; exact (by decide : (120 : ℕ) < 136)
  rw [hseed]
  exact forwardLookup_isSome_of_mem r.2 _ _
    (hrec _ (busCall_mem_tail _ deployment cs.commitment r.1.choice htr hc1 hf' hlt tape))

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.logAt_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.logAt_run

/-- info: 'Pi1.Complete.Bad.treeCalls_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.treeCalls_mem

/-- info: 'Pi1.Complete.Bad.honestRecorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.honestRecorded
