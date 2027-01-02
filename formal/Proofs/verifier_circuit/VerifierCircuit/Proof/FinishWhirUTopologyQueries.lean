module

public import VerifierCircuit.Proof.FinishUTopology
public import VerifierCircuit.Proof.FinishUTopologyErase
public import Spec.VerifierCircuit.Universal.Whir
import Batteries.Control.Lemmas

/-! # Topology of the query slots of a range

The query slots of a level read the one-hot of its tree height only through its least value and its entries, so two
levels that agree up to the value of that one-hot give one program (`queries_erase`). Its samples past the first are
switched steps, and the program records one topology for any hints (`queriesU_topology`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Spec.VerifierCircuit.Universal.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The query slots do not read the value of the height one-hot. -/
theorem queries_erase (first : Val) (level : Level) : queries first (Erase.level level) = queries first level := rfl

namespace WalkPairU

/-- A lifted step of the recorder with a fixed topology keeps the units. -/
theorem liftEq {α : Type} {f : Build α} (h : FixedBuild f) : WalkPairU (liftM f) (liftM f) Eq :=
  StatePair.lift h.sameRuns

/-- A lifted option records nothing. -/
theorem optionEq {α : Type} (o : Option α) : WalkPairU (liftM o) (liftM o) Eq := liftEq (fixed_option o)

/-- A loop whose body records one topology for any hints. -/
theorem forInEq {α β : Type} (xs : List α) (b : β) {f : α → β → Walk (ForInStep β)}
    (step : ∀ x c, WalkPairU (f x c) (f x c) Eq) : WalkPairU (forIn xs b f) (forIn xs b f) Eq :=
  StatePair.loop (X := Eq) (List.forall₂_same.mpr fun _ _ => rfl) rfl fun x _ e c _ e' => e ▸ e' ▸
    (step x c).imp fun a _ h => h ▸ by cases a <;> constructor <;> rfl

/-- A map whose step records one topology for any hints. -/
theorem mapListEq {α β : Type} (xs : List α) {f : α → Walk β} (step : ∀ x, WalkPairU (f x) (f x) Eq) :
    WalkPairU (xs.mapM f) (xs.mapM f) Eq :=
  StatePair.mapEq (X := Eq) (fun x _ e => e ▸ step x) (List.forall₂_same.mpr fun _ _ => rfl)

end WalkPairU

theorem addTo_fixed (d : List (Val × Val)) (entry value : Val) : FixedBuild (OneHot.addTo d entry value) := by
  induction d with
  | nil => exact .pure rfl
  | cons p rest ih =>
    rw [OneHot.addTo]
    split
    · exact (add_topology _ _).bindEq fun _ => .pure rfl
    · exact ih.bindEq fun _ => .pure rfl

/-- The selection by a one-hot records a topology that the hints do not change. -/
theorem OneHot.select_topology (o : OneHot) (values : List Val) : FixedBuild (o.select values) := by
  unfold OneHot.select
  refine (Mirrors.guard _).bindEq fun _ => ?_
  cases values with
  | nil => exact ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩
  | cons first rest =>
    simp only
    split
    · exact .pure rfl
    · exact (Mirrors.foldEq _ _ fun p d => addTo_fixed d p.1 p.2).bindEq fun _ =>
        Mirrors.foldEq _ _ fun _ _ => (mul_topology _ _).bindEq fun _ => add_topology _ _

/-- A sample keeps the units and records one topology. -/
theorem sampleU_topology : WalkPairU Transcript.sample Transcript.sample Eq :=
  FixedWalk.toU sample_topology KeepsUnits.sample

/-- Two levels that agree up to the value of their height one-hot give the same query slots and record one topology,
for any hints. -/
theorem queriesU_topology (first : Val) {a b : Level} (h : Erase.level a = Erase.level b) :
    WalkPairU (queries first a) (queries first b) Eq := by
  rw [← queries_erase first b, ← h, queries_erase]
  unfold queries
  repeat with_reducible first
    | apply StatePair.bindEq | intro _ | apply WalkPairU.forInEq | apply WalkPairU.mapListEq
    | apply WalkPairU.liftEq (limbs_topology _) | apply WalkPairU.liftEq (bits_topology _ _)
    | apply WalkPairU.liftEq (pack_topology _ _) | apply WalkPairU.liftEq (add_topology _ _)
    | apply WalkPairU.liftEq (mul_topology _ _) | apply WalkPairU.liftEq (OneHot.select_topology _ _)
    | apply WalkPairU.liftEq (mux_topology _ _ _)
    | apply switched_pairU _ _ sampleU_topology fun _ => Mux.val_topology _ _ _ | exact StatePair.pure rfl | split

end VerifierCircuit.Proof
