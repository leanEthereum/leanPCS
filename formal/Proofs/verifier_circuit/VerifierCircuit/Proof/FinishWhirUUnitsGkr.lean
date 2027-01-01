module

public import VerifierCircuit.Proof.FinishWhirUUnitsRounds
public import VerifierCircuit.Proof.FinishUPortsBus
import Batteries.Control.Lemmas

/-! # The batched GKR keeps the unit selectors reaching

The children of a GKR step read padded scalars and end with `samples step`, so for a positive step they renew lanes 18
and 21 (`children_renews`). A layer after the root starts with a sample (`layer_renews`). So the three switched steps
of the batched GKR read their selectors (`verifyGkrGrandProductsU_units`), and so do the switched OOD samples
(`readOodU_units`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- A step that ends with lanes 18 and 21 at least the size of the builder at its start renews them. -/
theorem Renews.calm {α : Type} {f : Walk α} (h : ∀ n, WalkPost (UnitsSized W n) (UnitsCalm W n) f) : Renews W f :=
  fun n _ => ⟨fun hs run => .inl ((h n).run hs.1 run).1.2⟩

/-- A Build step that keeps the ports of `unitsInvariant` keeps `UnitsSized`. -/
theorem lift_sized {α : Type} (n : Nat) {f : Build α} (h : @KeepsPorts unitsInvariant _ f) :
    WalkPost (UnitsSized W n) (UnitsSized W n) (liftM f : Walk α) :=
  WalkPost.sized n (keepPorts_lift h) (lift_calm h)

/-- Samples keep `UnitsCalm`. -/
theorem samples_calm (m n : Nat) : WalkPost (UnitsCalm W m) (UnitsCalm W m) (Transcript.samples n) :=
  WalkPost.mapList (fun _ => sample_calm m) _

/-- Samples from no retained challenge renew lanes 18 and 21. -/
theorem samples_renews (n k : Nat) : WalkPost (UnitsSized W n) (UnitsCalm W n) (Transcript.samples (k + 1)) := by
  unfold Transcript.samples
  rw [List.range_succ_eq_map, List.mapM_cons]
  exact WalkPost.bind (sample_renewsCalm n) fun _ => WalkPost.bind (WalkPost.mapList (fun _ => sample_calm n) _)
    fun _ => WalkPost.pureStep _

/-- A scalar read with padding keeps `UnitsCalm`. -/
theorem scalarOr_calm (m : Nat) (padding : E) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Transcript.nextScalarOr padding) :=
  ⟨fun h r => (scalarOr_units m padding).run h.1 r⟩

private theorem product_keeps (xs : List Val) : @KeepsPorts unitsInvariant _ (product xs) :=
  keepPorts_fold (m := Build) _ _ fun _ _ => keepPorts_mul _ _

private theorem value_keeps (v : Val) : @KeepsPorts unitsInvariant _ v.value :=
  ⟨fun run => by cases run; exact unitsInvariant.refl _⟩

private theorem reads_ports (values : List Val) (step : Nat) : PortsKept (m := Walk) (values.mapM fun value => do
      let v ← value.value
      let padding := fun (k : Nat) => if k = 0 then v else 1
      (List.range (2 ^ step)).mapM fun k => Transcript.nextScalarOr (padding k)) :=
  keepPorts_list _ fun _ => PortActions.bind (keepPorts_lift (value_keeps _)) fun _ =>
    keepPorts_list _ fun _ => nextScalarOr_ports _

private theorem reads_calm (m : Nat) (values : List Val) (step : Nat) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (values.mapM fun value => do
      let v ← value.value
      let padding := fun (k : Nat) => if k = 0 then v else 1
      (List.range (2 ^ step)).mapM fun k => Transcript.nextScalarOr (padding k)) :=
  WalkPost.mapList (fun _ => WalkPost.bind (lift_calm (value_keeps _)) fun _ =>
    WalkPost.mapList (fun _ => scalarOr_calm m _) _) _

/-- The children of a GKR step keep `UnitsCalm`. -/
theorem children_calm (m : Nat) (values : List Val) (claim combiner : Val) (step : Nat) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Universal.children values claim combiner step) := by
  unfold Universal.children
  exact WalkPost.bind (reads_calm m values step) fun _ =>
    WalkPost.bind (lift_calm (keepPorts_list (m := Build) _ fun _ => product_keeps _)) fun _ =>
    WalkPost.bind (lift_calm (polyEval_ports _ _)) fun _ => WalkPost.bind (lift_calm (keepPorts_assert _ _)) fun _ =>
    WalkPost.bind (samples_calm m _) fun _ =>
    WalkPost.bind (lift_calm (keepPorts_list (m := Build) _ fun _ => mle_ports _ _)) fun _ => WalkPost.pureStep _

/-- The children of a positive GKR step renew lanes 18 and 21. -/
theorem children_renews (values : List Val) (claim combiner : Val) (k : Nat) :
    Renews W (Universal.children values claim combiner (k + 1)) := by
  unfold Universal.children
  exact Renews.of (fun n => WalkPost.sized n (reads_ports values (k + 1)) (reads_calm 0 values (k + 1))) fun n _ =>
    WalkPost.bind (lift_sized n (keepPorts_list (m := Build) _ fun _ => product_keeps _)) fun _ =>
    WalkPost.bind (lift_sized n (polyEval_ports _ _)) fun _ => WalkPost.bind (lift_sized n (keepPorts_assert _ _))
    fun _ => WalkPost.bind (samples_renews n k) fun _ =>
    WalkPost.bind (lift_calm (keepPorts_list (m := Build) _ fun _ => mle_ports _ _)) fun _ => WalkPost.pureStep _

private theorem layer_both (even : Val) (values point : List Val) :
    (∀ m, WalkPost (UnitsCalm W m) (UnitsCalm W m) (Universal.layer even values point)) ∧
      Renews W (Universal.layer even values point) := by
  unfold Universal.layer
  refine (fun (h : ∀ m (c : Val), WalkPost (UnitsCalm W m) (UnitsCalm W m) _) =>
    ⟨fun m => WalkPost.bind (sample_calm m) (h m), Renews.calm fun n => WalkPost.bind (sample_renewsCalm n) (h n)⟩) ?_
  intro m c
  refine WalkPost.bind (lift_calm (polyEval_ports _ _)) fun _ => ?_
  split
  · exact WalkPost.bind (switchedSumcheckU_units m _ _ _) fun _ => WalkPost.bind (children_calm m _ _ _ _) fun _ =>
      WalkPost.pureStep _
  · exact ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩

/-- A GKR layer after the root keeps `UnitsCalm`. -/
theorem layer_calm (m : Nat) (even : Val) (values point : List Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Universal.layer even values point) :=
  (layer_both even values point).1 m

/-- A GKR layer after the root renews lanes 18 and 21. -/
theorem layer_renews (even : Val) (values point : List Val) : Renews W (Universal.layer even values point) :=
  (layer_both even values point).2

private theorem gkrSwitch (m : Nat) (sel : Val) (keep : List Val × List Val) {step : Walk (List Val × List Val)}
    (grows : PortsKept step) (h : ∀ m, WalkPost (UnitsCalm W m) (UnitsCalm W m) step) (renew : Renews W step) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Transcript.switched sel keep step) :=
  ⟨fun hs run => ((switched_units m sel keep grows h renew fun a => Mux.prod_ports
    (Mux.list_ports fun x y => Mux.val_ports x sel y) (Mux.list_ports fun x y => Mux.val_ports x sel y) a keep).run
      hs run).weaken fun _ hj => .inl hj⟩

/-- The batched GKR keeps `UnitsCalm`: each of its switched steps renews lanes 18 and 21. -/
theorem verifyGkrGrandProductsU_units (m : Nat) (slots : GkrSlots) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Universal.verifyGkrGrandProducts slots) := by
  unfold Universal.verifyGkrGrandProducts
  dsimp only
  exact WalkPost.seq (scalar_calm m) fun _ => WalkPost.seq (scalar_calm m) fun _ =>
    WalkPost.seq (sample_calm m) fun _ =>
    WalkPost.seq (lift_calm (polyEval_ports _ _)) fun _ => WalkPost.seq (lift_calm (KeepsPorts.add _ _)) fun _ =>
    WalkPost.seq (gkrSwitch m _ _ (childrenU_ports _ _ _ _) (fun m => children_calm m _ _ _ _)
      (children_renews _ _ _ 0)) fun _ =>
    WalkPost.seq (gkrSwitch m _ _ (childrenU_ports _ _ _ _) (fun m => children_calm m _ _ _ _)
      (children_renews _ _ _ 1)) fun _ =>
    WalkPost.seq (WalkPost.forList (fun _ _ => WalkPost.seq (gkrSwitch m _ _ (layerU_ports _ _ _)
      (fun m => layer_calm m _ _ _) (layer_renews _ _ _)) fun _ => WalkPost.pureStep _) _ _) fun _ =>
    WalkPost.pureStep _

/-- The switched OOD samples keep `UnitsCalm`. -/
theorem readOodU_units (m : Nat) (stack : OneHot) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Universal.readOod stack) := by
  unfold Universal.readOod
  exact WalkPost.bind (lift_calm (OneHot.mask_ports _)) fun _ =>
    WalkPost.bind (WalkPost.mapList (fun _ => sampleSwitch_units m _) _) fun _ =>
      WalkPost.bind (scalar_calm m) fun _ => WalkPost.pureStep _

end VerifierCircuit.Proof
