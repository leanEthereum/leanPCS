module

public import VerifierCircuit.Proof.AsmUBase
public import VerifierCircuit.Proof.AsmUPublic
public import VerifierCircuit.Proof.ComposePinsPoolOpenings
public import VerifierCircuit.Proof.FinishPoolReady
public import VerifierCircuit.Proof.FinishSeedPermutation
public import VerifierCircuit.Proof.FinishUReadyRuns
public import VerifierCircuit.Proof.FinishWhirUProduct
public import VerifierCircuit.Proof.FinishWhirUUnitsLevel
public import VerifierCircuit.Proof.FinishWhirUUnitsWalk
public import VerifierCircuit.Proof.WhirLevelULadderOf
public import VerifierCircuit.Proof.WhirRuns
import Batteries.Control.Lemmas

/-! # The walk of a recording with no pending value

The walk of a range keeps `UnitsCalm`, and its last transcript step is a sample, so it ends with no pending value
(`walkU_flushed`). The Merkle openings of the pool keep the recording, the sponge and the units (`poolOpeningsUnits`).
A front recording is the public words, the seed and a run of the walk (`frontU_parts`). The ladder of this run is the
ladder of its size gadget (`walk_ladder`), so each fold of its largest config is positive (`front_folds`).
`FinishWhirUFinalRecorded.recordedU_unitCells` gives from these facts a compact address to each cell of a unit
selector of a complete recording.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal (Range)
open Security.Pi1 (Input)

variable {W : Word → Prop}

section
attribute [local instance] unitsInvariant

/-- A sample from `UnitsCalm` ends with no pending value. -/
private theorem sample_flushed (m : Nat) : WalkPost (UnitsCalm W m)
    (fun b t => UnitsCalm W m b t ∧ t.sponge.pending = []) Transcript.sample :=
  ⟨fun h run => ⟨(sample_calm m).run h run, flushes_sample.run ⟨h.1.1.queue.rate, fun g => absurd h.2 g⟩ run⟩⟩

/-- A lifted build step keeps `UnitsCalm` and the empty queue. -/
private theorem lift_flushed {α : Type} (m : Nat) {f : Build α} (h : PortsKept f) :
    WalkPost (fun b t => UnitsCalm W m b t ∧ t.sponge.pending = [])
      (fun b t => UnitsCalm W m b t ∧ t.sponge.pending = []) (liftM f : Walk α) :=
  ⟨fun hp run => ⟨(lift_ports m h).run hp.1 run, (SpongePost.lift (P := fun p => p.pending = []) f).run hp.2 run⟩⟩

/-- A step from `UnitsCalm` also runs from `UnitsCalm` with no pending value. -/
private theorem forget_flushed {α : Type} {m : Nat} {Q : Builder → Transcript → Prop} {f : Walk α}
    (h : WalkPost (UnitsCalm W m) Q f) : WalkPost (fun b t => UnitsCalm W m b t ∧ t.sponge.pending = []) Q f :=
  ⟨fun hp run => h.run hp.1 run⟩

/-- The walk of a range keeps `UnitsCalm` and ends with no pending value, since its last transcript step is a
sample. -/
theorem walkU_flushed (m : Nat) (l : LeanVM.Protocol.Verifier.Layout) (r : Range) (input : Digest) :
    WalkPost (UnitsCalm W m) (fun b t => UnitsCalm W m b t ∧ t.sponge.pending = []) (Universal.walk l r input) := by
  unfold Universal.walk
  repeat first
    | with_reducible apply WalkPost.bind | intro _ | with_reducible apply WalkPost.pureStep
    | with_reducible apply WalkPost.forVector
    | with_reducible apply WalkPost.mapList
    | with_reducible exact sample_flushed m
    | with_reducible apply lift_ports | with_reducible apply lift_flushed | with_reducible apply walkLift_calm
    | exact post_guard _ _
    | with_reducible exact readAnnouncedU_units m _ _ | with_reducible exact digest_calm m
    | with_reducible exact readOodU_units m _ | with_reducible exact busBalanceU_units m _ _ _ _ _
    | with_reducible exact tableSumcheckU_units m _ _ _ _ _ _
    | with_reducible exact keccakClaimsU_units m _ _ | with_reducible exact keccakReductionU_units m _ _ _ _ _ _ _
    | with_reducible exact ringSwitchU_units m _ _ _
    | bind_port
    | with_reducible apply Placements.new_ports | with_reducible apply expose_units
    | with_reducible apply powers_ports | with_reducible apply dot_ports
    | exact ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩
    | with_reducible apply forget_flushed

/-- The Merkle openings of the pool extend the recording and keep the sponge and the units. -/
theorem poolOpeningsUnits : OpeningsUnits Universal.Merkle.openings :=
  ⟨fun pool tree positions rowWords fold hf => ⟨open_ports pool tree positions rowWords fold hf,
    open_keepsUnits pool tree positions rowWords fold,
    fun run => (open_sponge pool tree positions rowWords fold).run run⟩,
    fun pool sizes => Pool.close_ports pool sizes⟩

end

/-- A front recording is the public words, the transcript seed and a run of the walk of the range. -/
theorem frontU_parts {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Input} {u : Bytes}
    {f : FrontTraceU} (front : recordedFrontU l r code i u f) :
    ∃ ws b t a, (publicWords i).run {} = some (ws,b) ∧
      (Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws).run b = some (t,a) ∧
      ((Universal.walk l r ws).run t).run a = some ((f.result,f.transcript),f.builder) := by
  change ((publicWords i).run {}).bind _ = _ at front
  obtain ⟨⟨ws,b⟩,pub,run⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨⟨t,a⟩,seed,walk⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨ws,b,t,a,pub,seed,walk⟩

section
attribute [local instance] growthInvariant

end

/-- The ladder of the opening of each run of the walk of a range is the ladder of its size gadget. -/
theorem walk_ladder {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {input : Digest} {s b : Builder}
    {t u : Transcript} {res : Universal.WalkResult}
    (run : ((Universal.walk l r input).run t).run s = some ((res, u), b)) :
    ∃ counts rows t' s', ((Universal.readAnnounced l r).run t).run s = some (((counts, rows), t'), s') ∧
      res.opening.ladder = counts.ladder := by
  unfold Universal.walk at run
  obtain ⟨⟨counts, rows⟩, t', s', sizes, rest⟩ := Pins.Front.walk_bind run
  refine ⟨counts, rows, t', s', sizes,
    (?_ : WalkReturns _ fun res : Universal.WalkResult => res.opening.ladder = counts.ladder).run rest⟩
  repeat first | refine WalkReturns.skip _ fun _ => ?_ | split
  all_goals first
    | exact WalkReturns.pure rfl
    | exact ⟨fun run => by simp [Option.failure_eq_none] at run⟩

/-- Each fold of the largest config of the ladder of a front recording is positive. -/
theorem front_folds {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Input} {u : Bytes}
    {f : FrontTraceU} (hr : r.layout code = some l) (front : recordedFrontU l r code i u f) :
    ∀ top, f.result.opening.ladder.top = some top → ∀ count ∈ top.folds, 0 < count := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  obtain ⟨counts, rows, t', s', sizes, ladderEq⟩ := walk_ladder walk
  obtain ⟨alloc, ready, -⟩ := initial_prefix pub seed rfl
  have shape := (readAnnouncedU_stock ladderOf_ladderChecked hr alloc ready sizes).2.2.2.2.1.2
  rw [ladderEq]
  intro top htop count hcount
  obtain ⟨row, hrow, htop'⟩ := Option.bind_eq_some_iff.mp htop
  obtain ⟨_, -, stock⟩ :=
    shape.stock top (List.mem_flatten.mpr ⟨row, List.mem_of_getLast? hrow, List.mem_of_getLast? htop'⟩)
  obtain ⟨level, hl, rfl⟩ := List.mem_map.mp hcount
  exact ladder_folds stock level hl

section
attribute [local instance] unitsInvariant

end

end VerifierCircuit.Proof
