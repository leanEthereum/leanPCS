module

public import VerifierCircuit.Proof.FinishWhirUPorts

public import VerifierCircuit.Proof.FinishWhirUUnitsQueries
import Batteries.Control.Lemmas

/-! # A WHIR level keeps the unit selectors reaching

The Merkle opening is a hypothesis (`OpeningsUnits`): it extends the recording and keeps the sponge and the units. A
level keeps `UnitsCalm` (`levelU_units`). Its fold rounds, its samples and its last and next branches renew lanes 18
and 21 (the branches with their grind). The rows switch the opening, which keeps the sponge, at the selector of the fold
rounds, so a level with a fold round has read that selector before (hypothesis `folds`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Spec.VerifierCircuit.Universal.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- The facts of a Merkle opening that the unit selectors need: each run of `open` extends the recording and keeps
the sponge and the units, and `close` extends the recording. -/
structure OpeningsUnits (merkle : Openings) : Prop where
  opens (pool : merkle.Pool) (tree : Merkle.Tree) (positions : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val) : (∀ ws, @KeepsPorts unitsInvariant _ (fold ws)) →
      PortsKept (merkle.open pool tree positions rowWords fold) ∧
      KeepsUnits (merkle.open pool tree positions rowWords fold) ∧
      ∀ {s b t u a}, ((merkle.open pool tree positions rowWords fold).run t).run s = some ((a, u), b) →
        u.sponge = t.sponge
  close (pool : merkle.Pool) (sizes : Merkle.Sizes) : @KeepsPorts unitsInvariant _ (merkle.close pool sizes)

/-- A step after an option holds where it holds at each value of the option. -/
theorem WalkPost.option {α β : Type} {P R : Builder → Transcript → Prop} {o : Option α} {g : α → Walk β}
    (h : ∀ a, o = some a → WalkPost P R (g a)) : WalkPost P R (liftM o >>= g) := by
  constructor; intro s b t u v hp run
  cases e : o with
  | none => simp [e] at run
  | some a =>
    simp only [e] at run
    exact (h a e).run hp run

/-- `WalkPost` with a weaker end predicate. -/
theorem WalkPost.mono {α : Type} {P Q R : Builder → Transcript → Prop} {f : Walk α} (h : WalkPost P Q f)
    (imp : ∀ b t, Q b t → R b t) : WalkPost P R f :=
  ⟨fun hp run => imp _ _ (h.run hp run)⟩

/-- A condition holds where both of its branches hold. -/
theorem WalkPost.ite {α : Type} {P Q : Builder → Transcript → Prop} {c : Prop} [Decidable c] {f g : Walk α}
    (yes : c → WalkPost P Q f) (no : ¬c → WalkPost P Q g) : WalkPost P Q (if c then f else g) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

private theorem grind_calm (m : Nat) (sel : Val) (n : Nat) :
    WalkPost (UnitsCalm W m) (UnitsAt W m) (Transcript.grindCheckIf sel n) :=
  ⟨fun h r => (grindCheckIf_units m sel n).1.run h.1 r⟩

private theorem grind_renews (n : Nat) (sel : Val) :
    WalkPost (UnitsSized W n) (UnitsAt W n) (Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits) :=
  ⟨fun h r => ((grindCheckIf_units n sel _).2 (by decide)).run ⟨h.1.1, h.2⟩ r⟩

/-- A switched step of the rows keeps `UnitsCalm` at a selector whose cells are words of `W`. -/
theorem rowsU_units {merkle : Openings} (hm : OpeningsUnits merkle) (m : Nat) (pool : merkle.Pool)
    (tree : Merkle.Tree) (positions : List Val) (rowWords : OneHot) (fold : List Word → Build Val)
    (hf : ∀ ws, @KeepsPorts unitsInvariant _ (fold ws)) (known : ∀ j, SelectorCell tree.active j → W j) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (rows merkle pool tree positions rowWords fold) := by
  obtain ⟨grows, keeps, sponge⟩ := hm.opens pool tree positions rowWords fold hf
  exact switched_units_held m _ _ known grows (fun m => (units_quiet m grows keeps sponge).2)
    fun a => Mux.prod_ports (fun a b => Mux.list_ports (fun a b => Mux.val_ports a _ b) a b)
      (fun _ _ => KeepsPorts.pure _) a _

/-- The last branch of a level keeps `UnitsCalm`: its residual blocks, its grind and its sample. -/
theorem lastBranch_units (m : Nat) (sel : Val) (blocks : List Val) (keep : List Val × Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Transcript.switched sel keep (do
      let residual ← blocks.mapM fun block =>
        Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
      Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits
      let x ← Transcript.sample
      pure (residual.flatten, x))) := by
  have blocksPorts : PortsKept (blocks.mapM fun block =>
      Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)) :=
    keepPorts_list _ fun _ => switched_ports _ _ (keepPorts_list _ fun _ => scalar_ports)
      fun a => Mux.list_ports (fun a b => Mux.val_ports a _ b) a _
  refine ⟨fun h run => ((switched_units m sel keep ?grows (fun m => WalkPost.seq
    (WalkPost.mapList (fun _ => block_units m _) _) fun _ => WalkPost.bind (grind_calm m _ _) fun _ =>
      WalkPost.bind (sample_units m).1 fun _ => WalkPost.pureStep _) ?renew
    fun a => Mux.prod_ports (fun a b => Mux.list_ports (fun a b => Mux.val_ports a _ b) a b)
      (fun a b => Mux.val_ports a _ b) a _).run h run).weaken fun _ hj => .inl hj⟩
  · exact PortActions.bind blocksPorts fun _ => PortActions.bind (grindCheckIf_ports _ _) fun _ =>
      PortActions.bind sample_ports fun _ => PortActions.pure _
  · exact Renews.of (fun n => WalkPost.sized n blocksPorts (WalkPost.mapList (fun _ => block_units 0 _) _))
      fun n _ => WalkPost.bind (grind_renews n _) fun _ => WalkPost.bind (sample_units n).1 fun _ =>
        WalkPost.pureStep _

/-- The next branch of a level keeps `UnitsCalm`: its root, its OOD samples, its value, its grind and its sample. -/
theorem nextBranch_units (m : Nat) (sel : Val) (oods : List Val) (keep : (Digest × List Val) × Val × Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Transcript.switched sel keep (do
      let root ← Transcript.nextDigest
      let ood ← oods.mapM fun sample => Transcript.switched sample (Val.constant 0) Transcript.sample
      let value ← Transcript.nextScalar
      Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits
      let x ← Transcript.sample
      pure ((root, ood), value, x))) := by
  have oodPorts : PortsKept (oods.mapM fun sample => Transcript.switched sample (Val.constant 0) Transcript.sample) :=
    keepPorts_list _ fun _ => switched_ports _ _ sample_ports fun a => Mux.val_ports a _ _
  refine ⟨fun h run => ((switched_units m sel keep ?grows (fun m => WalkPost.seq (digest_calm m) fun _ =>
    WalkPost.seq (WalkPost.mapList (fun _ => sampleSwitch_units m _) _) fun _ => WalkPost.seq (scalar_calm m) fun _ =>
      WalkPost.bind (grind_calm m _ _) fun _ => WalkPost.bind (sample_units m).1 fun _ => WalkPost.pureStep _) ?renew
    fun a => Mux.prod_ports (fun a b => Mux.prod_ports (fun a b => Mux.vector_ports a _ b)
      (fun a b => Mux.list_ports (fun a b => Mux.val_ports a _ b) a b) a b)
      (fun a b => Mux.prod_ports (fun a b => Mux.val_ports a _ b) (fun a b => Mux.val_ports a _ b) a b) a _).run
        h run).weaken fun _ hj => .inl hj⟩
  · exact PortActions.bind digest_ports fun _ => PortActions.bind oodPorts fun _ =>
      PortActions.bind scalar_ports fun _ => PortActions.bind (grindCheckIf_ports _ _) fun _ =>
        PortActions.bind sample_ports fun _ => PortActions.pure _
  · exact Renews.of (fun n => WalkPost.sized n digest_ports (digest_calm 0)) fun n _ =>
      WalkPost.bind (WalkPost.sized n oodPorts (WalkPost.mapList (fun _ => sampleSwitch_units 0 _) _)) fun _ =>
        WalkPost.bind (WalkPost.sized n scalar_ports (scalar_calm 0)) fun _ =>
          WalkPost.bind (grind_renews n _) fun _ => WalkPost.bind (sample_units n).1 fun _ => WalkPost.pureStep _

/-- A level keeps `UnitsCalm`, given the facts of the Merkle opening and a fold round in the level. -/
theorem levelU_units {merkle : Openings} (hm : OpeningsUnits merkle) (state : FoldState) (pool : merkle.Pool)
    (ladder : Ladder) (level : Nat)
    (folds : ∀ top, ladder.top = some top → ∀ count, top.folds[level]? = some count → 0 < count) (m : Nat) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (state.level merkle pool ladder level) := by
  unfold FoldState.level
  dsimp only
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine WalkPost.option fun top htop => ?_
  refine WalkPost.option fun slot _ => ?_
  refine WalkPost.option fun count hcount => ?_
  obtain ⟨c, rfl⟩ : ∃ c, count = c + 1 := ⟨count - 1, by have := folds top htop count hcount; omega⟩
  rw [show List.range' 0 [:c + 1].size = 0 :: List.range' 1 c by simp [Std.Legacy.Range.size, List.range'_succ]]
  refine WalkPost.bind (Q := UnitsCalm (fun j => W j ∨ SelectorCell slot.active j) m) ?_ fun r =>
    WalkPost.mono (Q := UnitsCalm (fun j => W j ∨ SelectorCell slot.active j) m) ?_ fun _ _ h =>
      h.weaken fun _ hj => .inl hj
  · rw [List.forIn_cons]
    refine WalkPost.bind (WalkPost.bind (round_cells m 3 slot.active _ none) fun _ => WalkPost.pureStep _)
      fun step => ?_
    split
    · exact WalkPost.pureStep _
    · exact WalkPost.forList (fun _ _ => WalkPost.bind (round_units m 3 slot.active _ none) fun _ =>
        WalkPost.pureStep _) _ _
  refine WalkPost.seq (lastBranch_units m _ _ _) fun _ => WalkPost.seq (nextBranch_units m _ _ _) fun _ =>
    WalkPost.seq (queriesU_units m _ _) fun _ => ?_
  repeat first
    | with_reducible apply WalkPost.seq | intro _ | with_reducible apply lift_calm
    | with_reducible apply WalkPost.pureStep | with_reducible apply WalkPost.mapList
    | with_reducible apply WalkPost.forList | with_reducible apply WalkPost.ite
    | with_reducible exact sampleSwitch_units m _ | exact lift_calm (keepPorts_option _)
    | (refine rowsU_units hm m _ _ _ _ _ ?_ fun _ hj => .inr hj); intro _
      split <;> first
        | exact KeepsPorts.bind (KeepsPorts.pure _) fun _ => dot_ports _ _
        | refine KeepsPorts.bind (keepPorts_list (m := Build) _ fun g => ?_) fun _ => dot_ports _ _
          rcases g with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;>
            first | exact KeepsPorts.pure _ | exact keepPorts_buildFailure
    | exact coordinates_ports _ _ | exact levelWeights_ports .. | exact eqKernel_ports _
    | exact OneHot.new_ports _ _ _ | exact powers_ports _ _
    | exact dot_ports _ _ | exact KeepsPorts.add _ _ | exact KeepsPorts.mul _ _

end VerifierCircuit.Proof
