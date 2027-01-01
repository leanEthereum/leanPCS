-- New here: the setup in the simulator's world, its state rebuilt from its log, run again with the same answers.
module

public import Membership.Se.Extend
public import Membership.Zk.Compose.End.Ideal

/-!
# The setup in the simulator's world

The setup (`Security.Membership.setup`: the index committed by leanPCS over `π`, its calls recorded) makes forward
calls of `π` only. Run in membership's simulator's world from its first state:

* its state is rebuilt from the setup's log (`replayLog`: `stepW` at each call);
* run again from its end state, the setup asks the same calls, every one already answered: the same value and log,
  the state unchanged, no coin flipped (**`allLeaves_setup`**).
-/

@[expose] public section

open Security LeanPcs

namespace Membership.Se

open OracleComp OracleSpec LeanPcs.Zk.Masked Membership.Zk.Compose
open Security.Frame (recorded)

/-- A logged query's step of the simulator's state: a call of `π`, `π⁻¹` stepped by its answer, a coin nothing. -/
def logStep (w : MemWorld) : ((q : Rpm.Query) × q.Answer) → MemWorld
  | ⟨.coin _, _⟩ => w
  | ⟨.permutation q, a⟩ => stepW w (toLanes q) (LeanPcs.state320Equiv a)

/-- **The simulator's state rebuilt from a log**, from `w`. -/
def replayLog (w : MemWorld) (log : Rpm.Log) : MemWorld := log.foldl logStep w

/-! ## The setup asks forward calls only -/

/-- **A forward call of `π`.** -/
def IsFwd : Rpm.Query → Prop
  | .permutation (.forward _) => True
  | _ => False

/-- Computations asking forward calls of `π` only, as a free monad. -/
abbrev FwdComp : Type → Type := Rpm.Free LeanVM.Semantics.KeccakState fun _ ↦ LeanVM.Semantics.KeccakState

/-- The model's forward call for a query of `FwdComp`. -/
def fwdAnswer (x : LeanVM.Semantics.KeccakState) : Rpm.Comp LeanVM.Semantics.KeccakState := Rpm.queryPermutation x

/-- A computation of `FwdComp` read in the model asks forward calls only. -/
theorem allQueries_interp_fwd {α : Type} : ∀ c : FwdComp α, (c.interp fwdAnswer).AllQueries IsFwd
  | .pure _ => trivial
  | .query _ k => ⟨trivial, fun r ↦ allQueries_interp_fwd (k r)⟩

/-- **leanPCS's commitment over the model's `π`** is its commitment in `FwdComp`, read in the model. -/
theorem commit_eq_interp (shape : Spec.LeanPcs.Shape) (words : Vector LeanVM.Parameters.K (2 ^ shape.n)) :
    Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape words =
      (Spec.LeanPcs.Prover.commit (fun x ↦ (Rpm.Free.ask x : FwdComp _)) shape words).interp fwdAnswer := by
  have hpure : ∀ {α : Type} (a : α), (Rpm.Free.interp fwdAnswer (pure a : FwdComp α)) = pure a :=
    fun _ ↦ rfl
  have hbind : ∀ {α β : Type} (x : FwdComp α) (f : α → FwdComp β),
      Rpm.Free.interp fwdAnswer (x >>= f) = Rpm.Free.interp fwdAnswer x >>= fun a ↦ Rpm.Free.interp fwdAnswer (f a) :=
    fun x f ↦ Rpm.Free.interp_bind fwdAnswer x f
  rw [LeanPcs.Prover.commit_eq_commitH, LeanPcs.Prover.commit_eq_commitH,
    LeanPcs.Prover.commitH_natural (fun c ↦ Rpm.Free.interp fwdAnswer c) hpure hbind]
  simp only [LeanPcs.Natural.shake256_320With_natural (fun c ↦ Rpm.Free.interp fwdAnswer c) hpure hbind,
    Rpm.Free.interp_ask]
  rfl

/-- **The setup asks forward calls of `π` only.** -/
theorem setup_eq_recorded :
    Security.Membership.setup = recorded ((fun x ↦ x.map (·.commitment)) <$>
      (Spec.LeanPcs.Prover.commit (fun x ↦ (Rpm.Free.ask x : FwdComp _)) Spec.Membership.indexShape
        (Spec.Membership.indexWords ())).interp fwdAnswer) := by
  show recorded _ = _
  rw [commit_eq_interp]

theorem allQueries_setupComp : ((fun x ↦ x.map (·.commitment)) <$>
    (Spec.LeanPcs.Prover.commit (fun x ↦ (Rpm.Free.ask x : FwdComp _)) Spec.Membership.indexShape
      (Spec.Membership.indexWords ())).interp fwdAnswer).AllQueries IsFwd := by
  rw [← Rpm.Free.interp_map]
  exact allQueries_interp_fwd _

/-! ## A recorded run in the simulator's world -/

/-- **A computation recorded from `L`, run in the simulator's world from `w`.** -/
noncomputable def recRun {α : Type} (c : Rpm.Comp α) (L : Rpm.Log) (w : MemWorld) :
    Rpm.Coins ((α × Rpm.Log) × MemWorld) :=
  ((((c.interp Rpm.recordQuery).run L).interp simulator.handle).run w)

theorem recRun_pure {α : Type} (v : α) (L : Rpm.Log) (w : MemWorld) :
    recRun (Rpm.Free.pure v) L w = pure ((v, L), w) := rfl

/-- **A forward call, recorded and run**: its answer drawn, logged, and the state stepped. -/
theorem recRun_fwd {α : Type} (x : LeanVM.Semantics.KeccakState)
    (k : LeanVM.Semantics.KeccakState → Rpm.Comp α) (L : Rpm.Log) (w : MemWorld) :
    recRun (Rpm.Free.query (.permutation (.forward x)) k) L w =
      Rpm.Coins.ofProbComp (drawW w (.forward (LeanPcs.state320Equiv x))) >>= fun a ↦
        recRun (k (LeanPcs.state320Equiv.symm a))
          (L ++ [⟨.permutation (.forward x), LeanPcs.state320Equiv.symm a⟩])
          (stepW w (.forward (LeanPcs.state320Equiv x)) a) := by
  have e : ((Rpm.Free.query (Rpm.Query.permutation (.forward x)) k).interp Rpm.recordQuery).run L =
      Rpm.Free.query (.permutation (.forward x)) fun r ↦
        ((k r).interp Rpm.recordQuery).run (L ++ [⟨.permutation (.forward x), r⟩]) := rfl
  unfold recRun
  rw [e, Rpm.Free.interp_query, StateT.run_bind]
  show simulator.answer w (.forward x) >>= _ = _
  rw [answer_eq, bind_map_left]
  rfl

/-! ## Lookups of forward calls -/

theorem lookup_stepW_self {w : MemWorld} {x : Common.KState320} (h : Common.forwardLookup w.sim.edges x = none)
    (a : Common.KState320) : Common.forwardLookup (stepW w (.forward x) a).sim.edges x = some a := by
  simp only [stepW, Common.replayStep, h]
  split <;> simp [Common.forwardLookup]

/-- A forward step keeps every forward call answered. -/
theorem lookup_stepW_fwd {w : MemWorld} {x y : Common.KState320} (h : Common.forwardLookup w.sim.edges x = some y)
    (x' a : Common.KState320) : Common.forwardLookup (stepW w (.forward x') a).sim.edges x = some y := by
  rcases h' : Common.forwardLookup w.sim.edges x' with _ | y'
  · have hne : x' ≠ x := by rintro rfl; rw [h] at h'; cases h'
    simp only [stepW, Common.replayStep, h']
    split <;> simp [Common.forwardLookup, hne, h]
  · rw [stepW_of_forwardLookup h' a]
    exact h

/-- A forward-only log keeps every forward call answered. -/
theorem lookup_replayLog {x y : Common.KState320} :
    ∀ (L : Rpm.Log) (w : MemWorld), (∀ e ∈ L, IsFwd e.1) → Common.forwardLookup w.sim.edges x = some y →
      Common.forwardLookup (replayLog w L).sim.edges x = some y
  | [], _, _, h => h
  | ⟨q, a⟩ :: L, w, hL, h => by
    have hq := hL _ List.mem_cons_self
    rcases q with _ | (x' | _)
    · exact hq.elim
    · exact lookup_replayLog L _ (fun e he ↦ hL e (List.mem_cons_of_mem _ he)) (lookup_stepW_fwd h _ _)
    · exact hq.elim

/-- **Every call of a log answered in a state as logged**: forward calls only. -/
def Hits (w : MemWorld) (L : Rpm.Log) : Prop :=
  ∀ e ∈ L, IsFwd e.1 ∧ ∀ x a, e = ⟨.permutation (.forward x), a⟩ →
    Common.forwardLookup w.sim.edges (LeanPcs.state320Equiv x) = some (LeanPcs.state320Equiv a)

/-- **A forward-only computation, recorded and run**: its end state is rebuilt from its log, every call of the log is
answered there as logged, `F` stays queried at inputs with an edge only, and run again from any state answering the
log's calls as logged, it returns the same value and log, the state as it was. -/
theorem allLeaves_recRun {α : Type} (c : Rpm.Comp α) (hc : c.AllQueries IsFwd) :
    ∀ (L : Rpm.Log) (w : MemWorld), FInv w → (recRun c L w).AllLeaves fun z ↦
      ∃ L', z.1.2 = L ++ L' ∧ z.2 = replayLog w L' ∧ FInv z.2 ∧ Hits z.2 L' ∧
        ∀ w'', Hits w'' L' → recRun c L w'' = pure (z.1, w'') := by
  induction c with
  | pure v =>
    intro L w hw
    rw [recRun_pure]
    exact ⟨[], (List.append_nil L).symm, rfl, hw, fun _ h ↦ absurd h List.not_mem_nil,
      fun w'' _ ↦ recRun_pure v L w''⟩
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hc
    rcases q with _ | (x | _)
    · exact hq.elim
    · intro L w hw
      rw [recRun_fwd]
      refine Rpm.Free.allLeaves_bind (P := fun a ↦
          Common.forwardLookup (stepW w (.forward (LeanPcs.state320Equiv x)) a).sim.edges
            (LeanPcs.state320Equiv x) = some a)
        (PcsUse.allLeaves_ofProbComp fun a ha ↦ ?_) fun a ha ↦ ?_
      · rcases h : Common.forwardLookup w.sim.edges (LeanPcs.state320Equiv x) with _ | y
        · exact lookup_stepW_self h a
        · rw [drawW_of_forwardLookup h, support_pure, Set.mem_singleton_iff] at ha
          subst ha
          rw [stepW_of_forwardLookup h]
          exact h
      · refine (ih _ (hk _) _ _ (fInv_stepW hw _ _)).mono fun z ⟨L', hL, hz, hf, hh, hre⟩ ↦ ?_
        have hfwd : ∀ e ∈ L', IsFwd e.1 := fun e he ↦ (hh e he).1
        refine ⟨⟨.permutation (.forward x), LeanPcs.state320Equiv.symm a⟩ :: L', by simp [hL], ?_, hf, ?_, ?_⟩
        · rw [hz]
          show _ = replayLog (stepW w (.forward (LeanPcs.state320Equiv x))
            (LeanPcs.state320Equiv (LeanPcs.state320Equiv.symm a))) L'
          rw [Equiv.apply_symm_apply]
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · refine ⟨trivial, fun x' a' he' ↦ ?_⟩
            obtain ⟨rfl, rfl⟩ : x = x' ∧ LeanPcs.state320Equiv.symm a = a' := by
              have := congrArg Sigma.fst he'
              simp only [Rpm.Query.permutation.injEq, Rpm.PermutationQuery.forward.injEq] at this
              subst this
              exact ⟨rfl, eq_of_heq (Sigma.mk.inj he').2⟩
            rw [Equiv.apply_symm_apply, hz]
            exact lookup_replayLog L' _ hfwd ha
          · exact hh e he
        · intro w'' hw''
          have hx := (hw'' _ List.mem_cons_self).2 x _ rfl
          rw [Equiv.apply_symm_apply] at hx
          rw [recRun_fwd, drawW_of_forwardLookup hx]
          show Rpm.Coins.ofProbComp (pure a) >>= _ = _
          rw [show Rpm.Coins.ofProbComp (pure a : ProbComp Common.KState320) = pure a from rfl, pure_bind,
            stepW_of_forwardLookup hx]
          exact hre w'' fun e he ↦ hw'' e (List.mem_cons_of_mem _ he)
    · exact hq.elim

/-- **The setup in the simulator's world**: its end state is rebuilt from its log; run again from there, it returns
the same value and log and leaves the state as it is; and `F` is queried at inputs with an edge only. -/
theorem allLeaves_setup :
    ((Security.Membership.setup.interp simulator.handle).run MemWorld.start).AllLeaves fun z ↦
      (Security.Membership.setup.interp simulator.handle).run z.2 = pure z ∧
        z.2 = replayLog MemWorld.start z.1.2 ∧ FInv z.2 := by
  rw [setup_eq_recorded]
  refine (allLeaves_recRun _ allQueries_setupComp [] MemWorld.start fInv_start).mono
    fun z ⟨L', hL, hz, hf, hh, hre⟩ ↦ ⟨hre z.2 hh, ?_, hf⟩
  rw [hL, List.nil_append]
  exact hz

end Membership.Se

end
