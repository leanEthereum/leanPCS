module

public import VerifierCircuit.Proof.FinishWhirUUnitsKeccak
import VerifierCircuit.Proof.FinishFrontPorts
import Batteries.Control.Lemmas

/-! # The walk of a range keeps the unit selectors reaching

The seed of the transcript records its permutation, so it starts `UnitsCalm` with no unit (`seed_units`). The walk of
a range keeps `UnitsCalm` (`walkU_flushed` of `FinishWhirUProductRecorded`). Its switched steps are in the OOD
samples, the bus balance, the table sumcheck and the Keccak reduction. The announced sizes (`readAnnouncedU_units`),
the Keccak claims (`keccakClaimsU_units`) and the ring switch (`ringSwitchU_units`) have none.
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- An exposed word keeps the ports of `unitsInvariant`. -/
theorem expose_units (i : Word) : PortsKept (Word.expose i) :=
  ⟨fun run => ⟨KeepsPorts.eq (inv := growthInvariant) (growth_expose i) run, by cases run; exact fun _ _ h _ => h⟩⟩

/-- A loop over a vector keeps a predicate that each step keeps. -/
theorem WalkPost.forVector {α β : Type} {n : Nat} {P : Builder → Transcript → Prop} {f : α → β → Walk (ForInStep β)}
    (h : ∀ a b, WalkPost P P (f a b)) (xs : Vector α n) (b : β) : WalkPost P P (forIn xs b f) := by
  rcases xs with ⟨xs, rfl⟩
  simp only [Vector.forIn_mk]
  rw [← Array.forIn_toList]
  exact WalkPost.forList h _ _

/-- The announced sizes keep `UnitsCalm`. -/
theorem readAnnouncedU_units (m : Nat) (l : LeanVM.Protocol.Verifier.Layout) (r : Range) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Universal.readAnnounced l r) := by
  dsimp only [Universal.readAnnounced]
  repeat first
    | with_reducible apply WalkPost.seq | intro _ | with_reducible apply WalkPost.pureStep
    | with_reducible apply WalkPost.mapList | with_reducible apply lift_ports
    | with_reducible exact scalars_units m _ | with_reducible exact (reject_units m).2
    | bind_port
    | with_reducible apply Range.find_ports | with_reducible apply OneHot.new_ports
    | with_reducible apply OneHot.select_ports | with_reducible apply rowCountU_ports
    | with_reducible apply Counts.new_ports

/-- The Keccak claims keep `UnitsCalm`. -/
theorem keccakClaimsU_units (m : Nat) (out ins : List Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (keccakClaims out ins) := by
  unfold keccakClaims KeccakGkr.outputWeights
  exact WalkPost.seq (sample_calm m) fun _ => WalkPost.seq (lift_ports m (powers_ports _ _)) fun _ =>
    WalkPost.seq (lift_ports m (windowsP _ _ _)) fun _ => WalkPost.seq (lift_ports m (dot_ports _ _)) fun _ =>
    WalkPost.seq (lift_ports m (dot_ports _ _)) fun _ => WalkPost.pureStep _

/-- The ring switch keeps `UnitsCalm`. -/
theorem ringSwitchU_units (m : Nat) (pt s : List Val) (height : OneHot) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Universal.ringSwitch pt s height) := by
  unfold Universal.ringSwitch
  repeat first
    | with_reducible apply WalkPost.seq | intro _ | with_reducible apply WalkPost.pureStep
    | with_reducible apply lift_ports | with_reducible exact samples_calm m _
    | with_reducible apply coeffP | with_reducible apply targetP

/-- The seed of the transcript starts `UnitsCalm` with no unit, given a first public word that is no cached constant
after the IV is loaded. Then the seed permutation is recorded and lanes 18 and 21 are fresh words. -/
theorem seed_units {s b : Builder} {t : Transcript} {proof : LeanVM.Protocol.Compile.Bytes} {iv :
                                                                                              LeanVM.Protocol.Digest256}
    {input : Digest} (forest : AllocationForest s)
    (un : ∀ ws c, (iv.mapM Word.constant).run s = some (ws, c) → Uncached c input[0])
    (run : (Transcript.new proof iv input).run s = some (t, b)) : UnitsCalm (fun _ => False) 0 b t := by
  have ports : PortsKept (Transcript.new proof iv input) := by
    unfold Transcript.new Sponge.new; repeat port_step
  have ivPorts : PortsKept (iv.mapM Word.constant) := by repeat port_step
  have g : UnitsGrowth s b := KeepsPorts.eq (inv := unitsInvariant) ports run
  change ((Sponge.new iv input).run s).bind _ = _ at run
  obtain ⟨⟨sp, c⟩, built, last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  simp only [Sponge.new, StateT.run_bind] at built
  obtain ⟨⟨ws, c₁⟩, loaded, h⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨o, c₂⟩, perm, done⟩ := Option.bind_eq_some_iff.mp h
  cases done
  have forest₁ : AllocationForest c₁ :=
    (KeepsPorts.eq (inv := unitsInvariant) ivPorts loaded).1.allocationForest forest
  have seeded : input[0] ∈ (Sponge.seedLanes 0 ws input).toList := by
    simp only [Sponge.seedLanes, Vector.mem_toList_iff, Vector.mem_ofFn]
    exact ⟨4, by simp⟩
  have fresh := keccak_fresh perm forest₁ seeded (un ws c₁ loaded)
  exact ⟨⟨⟨g.1.allocationForest forest, ⟨Nat.zero_le _, fun _ => rfl⟩, fun _ m => (nomatch m),
    fun n _ => (fresh o[n] (by simp)).2, fun _ m => (by simp at m), fun _ w => w.elim⟩, fun _ _ => Nat.zero_le _⟩, rfl⟩

end VerifierCircuit.Proof
