module

public import VerifierCircuit.Proof.WalkOodU
public import VerifierCircuit.Proof.WalkForwardQuiet
public import VerifierCircuit.Proof.WalkSwitchForward
import Batteries.Control.Lemmas

/-! # The batch of the stacked claims of a range

At the end of `Universal.walk` the stacked claims are batched by the powers of one challenge (`stackBatchU`). The
weights of the claims at a point are an argument `parts`. Where the values read as the stock values and the weights
at each point of the class read as the stock weights, the batch reads as the stock batch (`stackBatchU_stock`),
records (`stackBatchU_partial`, `stackBatchU_stage`) and replays it (`stackBatchU_forward`). The present
`stockBatch_whir` turns the stock batch into the stacked opening.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The batch at the end of `Universal.walk`. `parts x` gives the stacked weights at the point `x`. -/
def stackBatchU (values : List Val) (parts : List Val → Build (List Val)) : Walk (Val × Weight) := do
  guard (values.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims)
  let scales ← powers (← Transcript.sample) values.length
  let target ← dot scales values
  return (target, fun x => do dot scales (← parts x))

/-- The target reads as the stock target, and the basis as the stock basis at each point of `N` coordinates. -/
def BatchReadsAtU (w : Word → UInt64) (N n : Nat) (q : Val × Weight) (d : E × (List E → E)) : Prop :=
  eval w q.1 = d.1 ∧ WeightReadsAtU w N n q.2 d.2

theorem KeepsUnits.stackBatchU (values : List Val) (parts : List Val → Build (List Val)) :
    KeepsUnits (VerifierCircuit.Proof.stackBatchU values parts) := by
  by_cases ok : values.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims
  · simp only [VerifierCircuit.Proof.stackBatchU, ok, guard_true, pure_bind]
    exact KeepsUnits.sample.bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
      KeepsUnits.pure _
  · constructor
    intro s b t u a run
    simp [VerifierCircuit.Proof.stackBatchU, ok, Option.failure_eq_none] at run

private theorem stackBatchU_relWhen (w : Word → UInt64) (h : BaseWords w) (n : Nat) (C : List Val → Prop)
    (values : List Val) (parts : List Val → Build (List Val)) (ds : List LeanVM.Protocol.Verifier.StackClaim)
    (hv : values.map (eval w) = ds.map Prod.snd)
    (hp : ∀ xs y, PointReads w xs y → y.length = n → C xs →
      Reads w (parts xs) (fun vs => vs.map (eval w) = ds.map (·.1 y))) :
    WalkRel w (stackBatchU values parts) (stockBatch ds) (fun q d => eval w q.1 = d.1 ∧
      ∀ xs y, PointReads w xs y → y.length = n → C xs → Reads w (q.2 xs) (fun v => eval w v = d.2 y)) := by
  have len : values.length = ds.length := by simpa using congrArg List.length hv
  unfold stackBatchU stockBatch
  by_cases ok : values.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims
  · simp only [len] at ok ⊢
    simp only [ok, guard_true, pure_bind, VerifierProgram.require, ite_true]
    apply (sample_stock w h.zero h.one).bindRel
    intro r
    apply (WalkReads.lift (powers_reads w h r ds.length)).bindRel
      (k := fun scales => pure (LeanVM.Protocol.Verifier.dot scales (ds.map Prod.snd),
        fun x => LeanVM.Protocol.Verifier.dot scales (ds.map (·.1 x))))
    intro scales
    have dot := dot_reads w h scales values
    rw [hv] at dot
    apply (WalkReads.lift dot).bindRel
      (k := fun v => pure (v, fun x => LeanVM.Protocol.Verifier.dot (scales.map (eval w)) (ds.map (·.1 x))))
    intro v
    refine WalkRel.ret ⟨rfl, fun xs y hy hl hc => ?_⟩
    exact Reads.calc (v := List.map (eval w)) (LeanVM.Protocol.Verifier.dot (scales.map (eval w))) (hp xs y hy hl hc)
      fun vs => dot_reads w h scales vs
  · intro t
    constructor
    intro s x b run
    simp [ok, Option.failure_eq_none] at run

/-- The extract direction of the batch at the point length `N` at which the opening calls the basis. -/
theorem stackBatchU_stockAt (w : Word → UInt64) (h : BaseWords w) (N n : Nat) (values : List Val)
    (parts : List Val → Build (List Val)) (ds : List LeanVM.Protocol.Verifier.StackClaim)
    (hv : values.map (eval w) = ds.map Prod.snd)
    (hp : ∀ xs y, PointReads w xs y → y.length = n → xs.length = N →
      Reads w (parts xs) (fun vs => vs.map (eval w) = ds.map (·.1 y))) :
    WalkRelU w (stackBatchU values parts) (stockBatch ds) (BatchReadsAtU w N n) :=
  (stackBatchU_relWhen w h n (·.length = N) values parts ds hv hp).toU (KeepsUnits.stackBatchU values parts)

theorem stackBatchU_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (values : List Val)
    (parts : List Val → Build (List Val)) (hc : ListBound values s)
    (len : values.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims) :
    Stage s t (stackBatchU values parts) (fun q b => ValBound q.1 b) := by
  simp only [stackBatchU, len, guard_true, pure_bind]
  apply (sample_stage hs ht.1).bind
  intro r u b hb sb hu hr
  apply (Stage.liftBuild hu (powers_sized_replay hb r hr values.length)).bind
  intro scales v d hd bd hv hsc
  apply (Stage.liftBuild hv (dot_replay hd scales _ hsc.1 (hc.lift (sb.trans bd)) (by simpa using hsc.2))).bind
  exact fun _ _ _ he _ hz hy => Stage.pure he hz hy

private theorem stackBatchU_forwardWith {s : Builder} (t : Transcript) (values : List Val)
    (parts : List Val → Build (List Val)) (ds : List LeanVM.Protocol.Verifier.StackClaim) (hc : ListBound values s)
    (hv : ∀ w, Agrees w s → values.map (eval w) = ds.map Prod.snd)
    {R : (Word → UInt64) → Val × Weight → E × (List E → E) → Prop}
    (rel : ∀ w, BaseWords w → Agrees w s → WalkRel w (stackBatchU values parts) (stockBatch ds) (R w)) :
    ForwardU s t (stackBatchU values parts) (stockBatch ds) (fun q b => ValBound q.1 b) R := by
  refine Forward.toU ?_ (KeepsUnits.stackBatchU values parts)
  by_cases ok : values.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims
  · apply Forward.ofCursor
    · simp only [stackBatchU, ok, guard_true, pure_bind]
      apply KeepsCursor.bind sample_keepsCursor
      intro _; apply KeepsCursor.bind (KeepsCursor.lift _)
      intro _; apply KeepsCursor.bind (KeepsCursor.lift _)
      exact fun _ => KeepsCursor.pure _
    · exact fun sync _ => stackBatchU_stage sync.allocated sync.ready values parts hc ok
    · exact fun w h hw => rel w h hw
  · constructor
    intro q q' y _ run
    have len : values.length = ds.length := by simpa using congrArg List.length (hv (hints s) fun _ _ => rfl)
    rw [len] at ok
    simp only [stockBatch, VerifierProgram.require, ite_eq_right ok] at run
    contradiction

/-- The replay of the batch at the point length `N` at which the opening calls the basis. -/
theorem stackBatchU_forwardAt {s : Builder} (t : Transcript) (N n : Nat) (values : List Val)
    (parts : List Val → Build (List Val)) (ds : List LeanVM.Protocol.Verifier.StackClaim) (hc : ListBound values s)
    (hv : ∀ w, Agrees w s → values.map (eval w) = ds.map Prod.snd)
    (hp : ∀ w, Agrees w s → ∀ xs y, PointReads w xs y → y.length = n → xs.length = N →
      Reads w (parts xs) (fun vs => vs.map (eval w) = ds.map (·.1 y))) :
    ForwardU s t (stackBatchU values parts) (stockBatch ds) (fun q b => ValBound q.1 b) (BatchReadsAtU · N n) :=
  stackBatchU_forwardWith t values parts ds hc hv fun w h hw =>
    stackBatchU_relWhen w h n (·.length = N) values parts ds (hv w hw) (hp w hw)

end VerifierCircuit.Proof
