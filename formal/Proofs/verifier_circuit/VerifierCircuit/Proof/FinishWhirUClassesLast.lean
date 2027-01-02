module

public import VerifierCircuit.Proof.FinishWhirUClassesLastRound
public import Spec.VerifierCircuit.Universal.Whir
import VerifierCircuit.Proof.FinishUPortsCounts
import VerifierCircuit.Proof.ComposePinsUQuietPlace
import VerifierCircuit.Proof.FinishComputedPolynomial

/-! # Copy classes of the checks after the WHIR levels of a range

The residual evaluation of data values with no offset is a data value with no offset, at any coordinates. The checks
after the levels keep the classes of the input words, for any hints. Each assertion joins two data values (a fresh
evaluation and an opened value, or a fresh product and the claim), and each other step performs no join. The fold state
that the levels leave enters with its claim, its residual and its opened values as data values.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Config)
attribute [local instance] growthInvariant

private theorem novelPairs {s : Builder} (w : Val) (xs : List Val) (hs : ForestReady s) (cs : Coeffs s xs) :
    CellRun s (foldPairs (fun a b => do a.add (← w.mul b)) xs) (fun tail t => Coeffs t tail) := by
  match xs with
  | [] => exact .pure (by simp [Coeffs])
  | [a] => exact ⟨fun raw => by simp [foldPairs, Option.failure_eq_none] at raw⟩
  | a::b::rest =>
    have ha := cs a (by simp)
    have hb := cs b (by simp)
    simp only [foldPairs,bind_assoc]
    apply (CellRun.ofKeep (KeepsPorts.mul w b) (P := fun v t => Known t v ∧ v.offset = 0)
      (fun run => ⟨computed_mul_right hb.2 hb.1 run,(mul_offset_zero w b (.inr hb.2)).run run⟩)).bind
    rintro m u g ⟨cm,zm⟩
    apply (CellRun.ofKeep (KeepsPorts.add a m) (P := fun v t => Known t v ∧ v.offset = 0)
      (fun run => ⟨computed_add (ha.1.grow hs g) cm run,(add_zero_offsets a m ha.2 zm).run run⟩)).bind
    rintro n e q ⟨cn,zn⟩
    have head := growthInvariant.trans g q
    have hf := head.forest hs
    apply (novelPairs w rest hf (fun x mem => let ⟨c,z⟩ := cs x (by simp [mem]); ⟨c.grow hs head,z⟩)).bind
    intro tail b gtail htail
    exact .pure (by simpa only [Coeffs,List.forall_mem_cons] using And.intro (And.intro (cn.grow hf gtail) zn) htail)

/-- The residual evaluation of data values with no offset is a data value with no offset, at any coordinates. -/
theorem computed_novelEval {s t : Builder} {cs what : List Val} {v : Val} (hs : ForestReady s)
    (hc : ∀ a ∈ cs, DataValue s a ∧ a.offset = 0) (run : (Whir.novelEval cs what).run s = some (v,t)) :
    DataValue t v ∧ v.offset = 0 := by
  have fold (ys xs : List Val) {b : Builder} (hb : ForestReady b) (hx : Coeffs b xs) :
      CellRun b (ys.foldlM (fun xs w => foldPairs (fun a b => do a.add (← w.mul b)) xs) xs)
        (fun xs b => Coeffs b xs) := by
    induction ys generalizing xs b with
    | nil => exact .pure hx
    | cons w ws ih =>
      rw [List.foldlM_cons]
      exact (novelPairs w xs hb hx).bind fun zs _ g h => ih zs (g.forest hb) h
  unfold Whir.novelEval at run
  obtain ⟨⟨zs,b⟩,folded,last⟩ := Option.bind_eq_some_iff.mp run
  have known := ((fold what cs hs hc).run folded).2
  cases zs with
  | nil => cases last
  | cons a as => cases last; exact known _ (by simp)

/-- The checks after the levels keep the classes of the input words, for any hints. These are the residual checks of
the queries of the last level, the switched final sumcheck, the class point, the basis, the glued claims and the
terminal check. The fold state of the levels has a claim, a residual and opened values that are data values. -/
theorem lastU_classes (state : FoldState) (opening : Universal.Opening) {s tr} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (basis : ∀ p, KeepsPorts (opening.basis p))
    (quiet : ∀ p, Pins.Quietly (opening.basis p)) (claim : DataValue s state.claim) (zero : state.claim.offset = 0)
    (residual : ∀ v ∈ state.residual, DataValue s v ∧ v.offset = 0) (values : ∀ v ∈ state.values, DataValue s v) :
    InputWalk s tr (state.last opening) (fun _ _ _ => True) := by
  have select (candidate : Config → List Val) : KeepsPorts (opening.ladder.select candidate) :=
    keepPorts_list _ fun _ => Whir.Ladder.pick_ports _ _
  have selectQuiet (candidate : Config → List Val) : Pins.Quietly (opening.ladder.select candidate) :=
    Pins.Quietly.list _ fun _ => Pins.Whir.Ladder.pick_quiet _ _
  unfold FoldState.last
  dsimp only
  apply (InputWalk.loop _ _ _ (fun _ u b => u = tr ∧ RecordingGrowth s b) hs ⟨rfl,growthInvariant.refl s⟩ ?_).bind
  · rintro ⟨⟩ u b g ⟨rfl,-⟩
    have hb := g.forest hs
    apply (computed_switchedSumcheck _ _ hb queue (claim.grow hs g) zero).bind
    rintro ⟨tail,final⟩ u₁ b₁ g₁ ⟨-,hfinal,-⟩
    have h₁ := g₁.forest hb
    apply InputWalk.afterQuiet h₁ (select _) (selectQuiet _); intro point b₂ g₂ _
    have h₂ := g₂.forest h₁
    apply InputWalk.afterQuiet h₂ (select _) (selectQuiet _); intro rotated b₃ g₃ _
    have h₃ := g₃.forest h₂
    apply InputWalk.afterQuiet h₃ (basis _) (quiet _); intro weight b₄ g₄ _
    have h₄ := g₄.forest h₃
    apply InputWalk.afterQuiet h₄ (gluedSum_ports _ _) (by repeat quiet_step); intro glued b₅ g₅ _
    have h₅ := g₅.forest h₄
    apply InputWalk.afterQuiet h₅ (KeepsPorts.add weight glued) (Pins.Val.add_quiet _ _); intro sum b₆ g₆ _
    have h₆ := g₆.forest h₅
    have later := growthInvariant.trans g₂ (growthInvariant.trans g₃ (growthInvariant.trans g₄
      (growthInvariant.trans g₅ g₆)))
    have all := growthInvariant.trans g (growthInvariant.trans g₁ later)
    apply InputWalk.afterQuiet h₆ (mle_ports _ _) (Pins.multilinearEval_quiet _ _); intro m b₇ g₇ mle
    obtain ⟨hm,zm⟩ := computed_multilinear h₆ (fun a ma => ⟨(residual a ma).1.grow hs all,(residual a ma).2⟩) mle
    have h₇ := g₇.forest h₆
    apply InputWalk.afterQuiet h₇ (KeepsPorts.mul sum m) (Pins.Val.mul_quiet _ _); intro product b₈ g₈ mul
    have h₈ := g₈.forest h₇
    exact InputWalk.lift (KeepsPorts.assertEq product final) (P := fun _ _ _ => True) fun {x _} run => by
      cases x
      exact ⟨computed_assertion h₈ (computed_mul_right zm hm mul)
        (hfinal.grow h₁ (growthInvariant.trans later (growthInvariant.trans g₇ g₈))) run,trivial⟩
  rintro ⟨value,coords⟩ m _ u b hb ⟨rfl,g⟩
  apply InputWalk.afterQuiet hb (novelEval_ports _ _) (Pins.Whir.novelEval_quiet _ _); intro e b₁ g₁ run
  have he := (computed_novelEval hb (fun a ma => ⟨(residual a ma).1.grow hs g,(residual a ma).2⟩) run).1
  have h₁ := g₁.forest hb
  apply (InputWalk.lift (KeepsPorts.assertEq e value) (P := fun _ v t => v = u ∧ RecordingGrowth s t)
    fun {x _} run => ⟨computed_assertion h₁ he ((values value (List.of_mem_zip m).1).grow hs
      (growthInvariant.trans g g₁)) run,rfl,growthInvariant.trans g (growthInvariant.trans g₁
        ((KeepsPorts.assertEq e value).eq run))⟩).bind
  rintro ⟨⟩ v t _ post
  exact InputWalk.pure post

end VerifierCircuit.Proof
