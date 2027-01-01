module

public import VerifierCircuit.Proof.FinishWhirUUnitsSwitch
public import VerifierCircuit.Proof.FinishUPortsTranscript
import Batteries.Control.Lemmas

/-! # Switched samples, rounds and residual blocks keep the unit selectors reaching

A sample from no retained challenge renews lanes 18 and 21, and so does a sumcheck round. Four scalar reads renew them
from a nonempty queue and else leave four more pending values. So a switched sample (`sampleSwitch_units`), a switched
round (`round_units`, `switchedSumcheckU_units`) and a switched residual block (`block_units`) keep `UnitsCalm`.
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- A pure step keeps each predicate. -/
theorem WalkPost.pureStep {α : Type} {P : Builder → Transcript → Prop} (x : α) : WalkPost P P (pure x : Walk α) :=
  ⟨fun h r => by cases r; exact h⟩

/-- `WalkPost.bind` at one predicate. -/
theorem WalkPost.seq {α β : Type} {P : Builder → Transcript → Prop} {f : Walk α} {g : α → Walk β}
    (first : WalkPost P P f) (next : ∀ a, WalkPost P P (g a)) : WalkPost P P (f >>= g) :=
  WalkPost.bind first next

/-- `WalkPost` from either of two start predicates. -/
theorem WalkPost.or {α : Type} {P Q R : Builder → Transcript → Prop} {f : Walk α} (left : WalkPost P R f)
    (right : WalkPost Q R f) : WalkPost (fun b t => P b t ∨ Q b t) R f :=
  ⟨fun h r => h.elim (left.run · r) (right.run · r)⟩

/-- A map over a list keeps a predicate that each step keeps. -/
theorem WalkPost.mapList {α β : Type} {P : Builder → Transcript → Prop} {f : α → Walk β}
    (h : ∀ a, WalkPost P P (f a)) (xs : List α) : WalkPost P P (xs.mapM f) := by
  let _ : PortActions Walk := preserving P
  exact keepPorts_list (m := Walk) (f := f) xs h

/-- A loop over a list keeps a predicate that each step keeps. -/
theorem WalkPost.forList {α β : Type} {P : Builder → Transcript → Prop} {f : α → β → Walk (ForInStep β)}
    (h : ∀ a b, WalkPost P P (f a b)) (xs : List α) (b : β) : WalkPost P P (forIn xs b f) := by
  let _ : PortActions Walk := preserving P
  exact keepPorts_for (m := Walk) (f := f) xs b h

/-- A fold over a list keeps a predicate that each step keeps. -/
theorem WalkPost.foldList {α β : Type} {P : Builder → Transcript → Prop} {f : β → α → Walk β}
    (h : ∀ b a, WalkPost P P (f b a)) (xs : List α) (b : β) : WalkPost P P (xs.foldlM f b) := by
  let _ : PortActions Walk := preserving P
  exact keepPorts_fold (m := Walk) (f := f) xs b h

/-- A Build step that keeps the ports of `unitsInvariant` keeps `UnitsCalm`. -/
theorem lift_calm {α : Type} {m : Nat} {f : Build α} (h : @KeepsPorts unitsInvariant _ f) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (liftM f : Walk α) :=
  (units_liftBuild h).2

/-- A sample keeps `UnitsCalm`. -/
theorem sample_calm (m : Nat) : WalkPost (UnitsCalm W m) (UnitsCalm W m) Transcript.sample :=
  ⟨fun h r => (sample_units m).1.run h.1 r⟩

/-- A scalar read keeps `UnitsCalm`. -/
theorem scalar_calm (m : Nat) : WalkPost (UnitsCalm W m) (UnitsCalm W m) Transcript.nextScalar :=
  ⟨fun h r => (scalar_units m).run h.1 r⟩

/-- A digest read keeps `UnitsCalm`. -/
theorem digest_calm (m : Nat) : WalkPost (UnitsCalm W m) (UnitsCalm W m) Transcript.nextDigest :=
  ⟨fun h r => (digest_units m).run h.1 r⟩

/-- A step that extends the recording and keeps `UnitsCalm` keeps `UnitsSized`. -/
theorem WalkPost.sized {α : Type} {f : Walk α} (n : Nat) (grows : PortsKept f)
    (h : WalkPost (UnitsCalm W 0) (UnitsCalm W 0) f) : WalkPost (UnitsSized W n) (UnitsSized W n) f :=
  ⟨fun hs run => ⟨h.run hs.1 run, hs.2.trans (KeepsPorts.eq (inv := unitsInvariant) (grows _) run).1.size⟩⟩

/-- A step whose prefix keeps `UnitsSized` and whose rest renews lanes 18 and 21 renews them. -/
theorem Renews.of {α β : Type} {f : Walk α} {g : α → Walk β} (first : ∀ n, WalkPost (UnitsSized W n) (UnitsSized W n) f)
    (next : ∀ n a, WalkPost (UnitsSized W n) (UnitsCalm W n) (g a)) : Renews W (f >>= g) :=
  fun n _ => ⟨fun h run => .inl ((WalkPost.bind (first n) (next n)).run h.1 run).1.2⟩

/-- A sample from no retained challenge renews lanes 18 and 21. -/
theorem sample_renewsCalm (n : Nat) : WalkPost (UnitsSized W n) (UnitsCalm W n) Transcript.sample :=
  ⟨fun h r => (sample_units n).2.run h r⟩

/-- The polynomial of a sumcheck round keeps `UnitsCalm`. -/
theorem roundPoly_calm (m count : Nat) (claim : Val) (eq : Option Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Transcript.sumcheckRoundPoly count claim eq) := by
  unfold Transcript.sumcheckRoundPoly
  split
  · exact WalkPost.bind (scalar_calm m) fun _ => WalkPost.bind (scalars_units m _) fun _ =>
      WalkPost.bind (lift_calm (keepPorts_fold _ _ fun _ _ => keepPorts_add _ _)) fun _ =>
      WalkPost.bind (lift_calm (keepPorts_add _ _)) fun _ => WalkPost.pureStep _
  · exact WalkPost.bind (scalars_units m _) fun _ =>
      WalkPost.bind (lift_calm (keepPorts_fold _ _ fun _ _ => keepPorts_add _ _)) fun _ =>
      WalkPost.bind (lift_calm (keepPorts_mul _ _)) fun _ =>
      WalkPost.bind (lift_calm (keepPorts_add _ _)) fun _ => WalkPost.pureStep _

/-- A switched sample keeps `UnitsCalm`. -/
theorem sampleSwitch_units (m : Nat) (sel : Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Transcript.switched sel (Val.constant 0) Transcript.sample) :=
  ⟨fun h run => ((switched_units m sel _ sample_ports sample_calm (fun n _ => ⟨fun hs r =>
    .inl ((sample_renewsCalm n).run hs.1 r).1.2⟩) fun a => Mux.val_ports a sel _).run h run).weaken
      fun _ hj => .inl hj⟩

/-- A switched sumcheck round keeps `UnitsCalm`, and the cells of its selector reach held words after it. -/
theorem round_cells (m count : Nat) (sel claim : Val) (eq : Option Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm (fun j => W j ∨ SelectorCell sel j) m)
      (Transcript.switched sel (Val.constant 0, claim) (do
        let cs ← Transcript.sumcheckRoundPoly count claim eq
        let r ← Transcript.sample
        return (r, ← polyEval cs r))) := by
  have step (m : Nat) : WalkPost (UnitsCalm W m) (UnitsCalm W m) (do
      let cs ← Transcript.sumcheckRoundPoly count claim eq
      let r ← Transcript.sample
      return (r, ← polyEval cs r)) :=
    WalkPost.bind (roundPoly_calm m _ _ _) fun _ => WalkPost.bind (sample_calm m) fun _ =>
      WalkPost.bind (lift_calm (polyEval_ports _ _)) fun _ => WalkPost.pureStep _
  have grows : PortsKept (do
      let cs ← Transcript.sumcheckRoundPoly count claim eq
      let r ← Transcript.sample
      return (r, ← polyEval cs r)) :=
    PortActions.bind (sumcheckRoundPoly_ports _ _ _) fun _ => PortActions.bind sample_ports fun _ =>
      PortActions.bind (transcript_lift (polyEval_ports _ _)) fun _ => PortActions.pure _
  refine switched_units m sel _ grows step ?_ fun a =>
    Mux.prod_ports (fun a b => Mux.val_ports a sel b) (fun a b => Mux.val_ports a sel b) a _
  exact Renews.of (fun n => WalkPost.sized n (sumcheckRoundPoly_ports _ _ _) (roundPoly_calm 0 _ _ _)) fun n _ =>
    WalkPost.bind (sample_renewsCalm n) fun _ => WalkPost.bind (lift_calm (polyEval_ports _ _)) fun _ =>
      WalkPost.pureStep _

/-- A switched sumcheck round keeps `UnitsCalm`. -/
theorem round_units (m count : Nat) (sel claim : Val) (eq : Option Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Transcript.switched sel (Val.constant 0, claim) (do
      let cs ← Transcript.sumcheckRoundPoly count claim eq
      let r ← Transcript.sample
      return (r, ← polyEval cs r))) :=
  ⟨fun h run => ((round_cells m count sel claim eq).run h run).weaken fun _ hj => .inl hj⟩

/-- The switched sumcheck keeps `UnitsCalm`. -/
theorem switchedSumcheckU_units (m : Nat) (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (switchedSumcheck claim count rounds) := by
  unfold switchedSumcheck
  exact WalkPost.bind (WalkPost.forList (fun ⟨sel, eq⟩ acc =>
    WalkPost.bind (round_units m count sel acc.1 eq) fun ⟨_, _⟩ => WalkPost.pureStep _) _ _) fun _ =>
      WalkPost.pureStep _

/-- Scalar reads from a builder of at least the size `n` renew lanes 18 and 21 or append their values to the queue.
-/
theorem scalarsList_renews {α : Type} (n : Nat) :
    ∀ (xs : List α) (k : Nat), WalkPost (fun b t => UnitsSized W n b t ∧ t.sponge.pending.length = k)
      (fun b u => UnitsCalm W n b u ∨ UnitsSized W n b u ∧ u.sponge.pending.length = k + xs.length)
      (xs.mapM fun _ => Transcript.nextScalar)
  | [], k => ⟨fun h run => by cases run; exact .inr ⟨h.1, h.2⟩⟩
  | _ :: xs, k => by
    rw [List.mapM_cons]
    have all : WalkPost (UnitsCalm W n) (UnitsCalm W n) (xs.mapM fun _ => Transcript.nextScalar) :=
      WalkPost.mapList (fun _ => scalar_calm n) xs
    refine WalkPost.bind (Q := fun b t => UnitsCalm W n b t ∨ UnitsSized W n b t ∧ t.sponge.pending.length = k + 1)
      ⟨fun h r => ((scalar_renews n k).run ⟨h.1.1, h.1.2, h.2⟩ r).imp id fun ⟨c, s, l⟩ => ⟨⟨c, s⟩, l⟩⟩ fun _ => ?_
    refine WalkPost.bind (WalkPost.or (⟨fun h r => .inl (all.run h r)⟩) ?_) fun _ => WalkPost.pureStep _
    exact ⟨fun h r => ((scalarsList_renews n xs (k + 1)).run h r).imp id fun ⟨sized, len⟩ =>
      ⟨sized, by simp [len]; omega⟩⟩

/-- A switched residual block keeps `UnitsCalm`. -/
theorem block_units (m : Nat) (sel : Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m)
      (Transcript.switched sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)) :=
  ⟨fun h run => ((switched_units m sel _ (keepPorts_list _ fun _ => scalar_ports) (fun m => scalars_units m 4)
    (fun n k => ⟨fun hs r => ((scalarsList_renews n (List.range 4) k).run hs r).elim (fun calm => .inl calm.1.2)
      fun ⟨_, len⟩ => .inr (by simp [len])⟩) fun a => Mux.list_ports (fun a b => Mux.val_ports a sel b) a _).run
        h run).weaken fun _ hj => .inl hj⟩

end VerifierCircuit.Proof
