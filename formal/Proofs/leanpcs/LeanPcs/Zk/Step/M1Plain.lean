module

public import LeanPcs.Zk.Step.M1Defs

/-!
# The bad histories of `M1`, over the random oracles without a log

`leafBadLe_of_plain`: the bound on the bad histories that `M1` takes (`LeafBadLe`, on the run over
`quietBase`) follows from the same bound on the run over `plainBase` (`LeafBadPlainLe`), the form
of the bound of the tables' step (`EverBadLe`).

The log is written and never read: a run over `quietBase`, its log forgotten, is the run over
`plainBase` (`plain_run`), so the two runs of a strategy give its history one law
(`Rpm.Free.map_transcript_runTrace`).
-/

@[expose] public section

namespace Rpm.Free

open OracleComp

variable {Q : Type} {A : Q → Type} {α σ₁ σ₂ : Type}

/-- **The history of a run reads the environment's state through a projection**, if each move
does: two environments, the second the first with its state read through `proj`, give the
transcript and the result of a computation one law. -/
theorem map_transcript_runTrace (env₁ : (q : Q) → StateT σ₁ ProbComp (A q))
    (env₂ : (q : Q) → StateT σ₂ ProbComp (A q)) (proj : σ₁ → σ₂)
    (hstep : ∀ q s, (fun z ↦ (z.1, proj z.2)) <$> (env₁ q).run s = (env₂ q).run (proj s))
    (c : Free Q A α) (s : σ₁) :
    (fun y ↦ (Trace.transcript y.1, y.2)) <$> c.runTrace env₁ s =
      (fun y ↦ (Trace.transcript y.1, y.2)) <$> c.runTrace env₂ (proj s) := by
  induction c generalizing s with
  | pure a =>
    simp only [runTrace_pure, map_pure]
    rfl
  | query q k ih =>
    have hcons : ∀ {σ : Type} (z : A q × σ),
        (fun y : Trace Q A σ × α ↦ (Trace.transcript (⟨q, z⟩ :: y.1), y.2)) =
          (fun y' : Transcript Q A × α ↦ ((⟨q, z.1⟩ :: y'.1, y'.2) : Transcript Q A × α)) ∘
            fun y ↦ (Trace.transcript y.1, y.2) := fun z ↦ rfl
    simp only [runTrace_query, map_bind, Functor.map_map]
    simp only [hcons]
    rw [← hstep q s, bind_map_left]
    refine bind_congr fun z ↦ ?_
    rw [comp_map, comp_map, ih]

end Rpm.Free

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## A run over `quietBase`, its log forgotten -/

/-- A state of the run over `quietBase` without its log. -/
def plainState (s : RomSim × QState) : RomSim × RomCache := (s.1, s.2.1)

/-- A call of the game over `quietBase`, its log forgotten, is the call over `plainBase`. -/
theorem plain_step (t : LSpec.Domain) (σ : RomSim) (s : QState) :
    Prod.map id Prod.fst <$> ((lazyImpl quietBase t).run σ).run s =
      ((lazyImpl plainBase t).run σ).run s.1 := by
  rcases t with t | ⟨data, digest⟩ | leaves
  · refine map_run_simulateQ_eq_of_query_map_eq loggedBase.oracle HFS.romImpl Prod.fst
      (fun t s ↦ ?_) _ s
    have h : (loggedBase.oracle t).run s =
        (fun r ↦ (r.1, (r.2, s.2 ++ hashedEvent t))) <$> (HFS.romImpl t).run s.1 := rfl
    rw [h, Functor.map_map]
    exact id_map _
  · rfl
  · rfl

/-- **A run over `quietBase`, its log forgotten, is the run over `plainBase`.** -/
theorem plain_run {α : Type} (x : OracleComp LSpec α) (s : RomSim × QState) :
    (fun r ↦ (r.1, plainState r.2)) <$> (inRom quietBase x).run s =
      (inRom plainBase x).run (plainState s) := by
  have key : ∀ (σ : RomSim) (s : QState),
      Prod.map id Prod.fst <$> ((simulateQ (lazyImpl quietBase) x).run σ).run s =
        ((simulateQ (lazyImpl plainBase) x).run σ).run s.1 := by
    induction x using OracleComp.inductionOn with
    | pure a => intro σ s; simp [Prod.map]
    | query_bind t k ih =>
      intro σ s
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map, StateT.run_bind, map_bind, ih]
      rw [← plain_step, bind_map_left]
      rfl
  rw [inRom_run, inRom_run]
  show _ = (fun r ↦ (r.1.1, (r.1.2, r.2))) <$>
    ((simulateQ (lazyImpl plainBase) x).run s.1).run s.2.1
  rw [← key s.1 s.2, Functor.map_map, Functor.map_map]
  rfl

/-! ## The bound, over `plainBase` -/

end LeanPcs.Zk

end
