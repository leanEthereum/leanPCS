module

public import LeanPcs.Zk.Step.LeafEnv

/-!
# Two runs that are one until an `announce`

What the comparison of a distinguisher with one whose point hides the data
(`turnsLeafBadPlain_le_hiding`, `LeanPcs.Zk.Masked.Step.LeafHiding`) reads that is not of the layout.

* `Security.Rpm.Free.prEvent_runTrace_query`: an event of the transcript of a run that starts with a move.
* `inRom_bind_run`: the run in the random-oracle model of a computation, then the rest.
* `prEvent_pure_le_of_imp`: a returned proposition is at most as likely as an event that it implies.
* `iopPart_concat_announce`: an `announce` adds no move of the script to a history.
-/

open LeanPCS

@[expose] public section

namespace LeanPCS.Security.Rpm.Free

open OracleComp

variable {Q : Type} {A : Q → Type} {α β σ : Type}

/-- **An event of the transcript of a run that starts with a move**: the move's answer, then the
event of the rest. -/
theorem prEvent_runTrace_query (env : (q : Q) → StateT σ ProbComp (A q)) (q : Q)
    (k : A q → Free Q A α) (s : σ) (ev : Transcript Q A → Prop) :
    Pr{let y ← (Free.query q k).runTrace env s}[ev (Trace.transcript y.1)] =
      prEvent ((env q).run s >>= fun z ↦
        (fun y ↦ ev ((⟨q, z.1⟩ : (q : Q) × A q) :: Trace.transcript y.1)) <$>
          (k z.1).runTrace env z.2) := by
  rw [runTrace_query]
  simp only [map_bind, Functor.map_map, Trace.transcript_cons]

end LeanPCS.Security.Rpm.Free

namespace LeanPcs.Zk

open Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier
open OracleComp OracleSpec
open LeanPCS.Security.Rpm.Free (Trace)
open scoped ENNReal

/-! ## The two environments -/

/-- A sequence of the game run in the random-oracle model, then a continuation. -/
theorem inRom_bind_run {α β γ : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β)
    (s : RomSim × RomCache) (G : β × (RomSim × RomCache) → ProbComp γ) :
    (inRom plainBase (x >>= f)).run s >>= G =
      (inRom plainBase x).run s >>= fun a ↦ (inRom plainBase (f a.1)).run a.2 >>= G := by
  rw [inRom_bind, StateT.run_bind, bind_assoc]

/-! ## The comparison -/

/-- A returned proposition is at most as likely as an event that it implies on every value. -/
theorem prEvent_pure_le_of_imp (P : Prop) (mx : ProbComp Prop) (h : P → ∀ b ∈ support mx, b) :
    Pr{let b ← (pure P : ProbComp Prop)}[b] ≤ Pr{let b ← mx}[b] := by
  classical
  by_cases hP : P
  · have h1 := prEvent_eq_one_of_forall_mem_support mx (fun b ↦ b) (h hP)
    simp only [id_map'] at h1
    rw [h1]
    exact prEvent_le_one _
  · rw [prEvent_pure_prop]
    simp only [hP, ↓reduceIte]
    simp

/-! ## The bad histories -/

/-- The script's moves of a history that an `announce` ends are those of the history before. -/
theorem iopPart_concat_announce {n : Nat} (pre : GHistory n) (r : Option (Vector E n × E)) :
    iopPart (pre ++ [⟨.announce, r⟩]) = iopPart pre := by
  rw [iopPart, List.filterMap_append]
  exact List.append_nil _

end LeanPcs.Zk

end
