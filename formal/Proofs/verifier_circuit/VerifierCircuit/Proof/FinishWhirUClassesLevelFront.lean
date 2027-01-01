module

public import VerifierCircuit.Proof.FinishWhirUPorts

public import VerifierCircuit.Proof.FinishWhirUClassesLevelFrontEnd
public import VerifierCircuit.Proof.FinishWhirUClassesLevel

/-! # Copy classes and front classes of a WHIR level of a range

A level of the ladder of the largest stack log keeps the classes of the input words, the front classes and a ready
queue with no retained challenge, for any hints and selectors (`levelU_frontClasses`). Each step keeps the front
classes on top of its copy classes. The level gives a claim and a residual of data values with no offset and opened
values of data values. The claim at the start is a data value with no offset, or the level has a fold round with the
constant one as its selector (`FoldsAt`). The bound of the pool and the walk evidence of the activity words and the
height entries after entry 0 of the ladder go through the opening of `OpeningsClasses`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Openings Ladder)
open Pins.Front (lift_run)

private theorem levelWeights_quiet (k : Nat) (o : OneHot) (eq : List Val) :
    Pins.Quietly (Universal.Whir.levelWeights k o eq) := by
  unfold Universal.Whir.levelWeights
  split
  · exact Pins.Quietly.bind (Pins.OneHot.mask_quiet _) fun _ =>
      Pins.Quietly.list _ fun _ => Pins.Val.mul_quiet _ _
  · exact Pins.Quietly.pure _
attribute [local instance] growthInvariant

private theorem roundFront (sel claim : Val) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none)
    (old : sel = .constant 1 ∨ DataValue s claim ∧ claim.offset = 0) (front : FrontClasses s tr) :
    InputWalk s tr (Transcript.switched sel (Val.constant 0, claim) (sumcheckRound 3 claim none))
      (fun p u b => (QueueReady u.sponge ∧ u.sponge.ground = none ∧ DataValue b p.2 ∧ p.2.offset = 0) ∧
        FrontClasses b u) :=
  have each (a : Val × Val) : PortsKept (Mux.mux a sel (Val.constant 0, claim)) :=
    Mux.prod_ports (fun a b => Mux.val_ports a sel b) (fun a b => Mux.val_ports a sel b) a _
  have ports : PortsKept (sumcheckRound 3 claim none) :=
    PortActions.bind (sumcheckRoundPoly_ports 3 claim none) fun _ => PortActions.bind sample_ports fun _ =>
      PortActions.bind (keepPorts_lift (polyEval_ports _ _)) fun _ => PortActions.pure _
  have fresh : FreshFront (sumcheckRound 3 claim none) :=
    FreshFront.bind (sumcheckRoundPoly_ports (act := FreshFront.actions) 3 claim none) fun _ =>
      FreshFront.bind FreshFront.sample fun _ => FreshFront.bind (FreshFront.lift (polyEval_ports _ _)) fun _ =>
        FreshFront.pure _
  (roundU_classes sel claim hs queue clear old).withQuietFront hs (switched_ports sel _ ports each)
    (Pins.switched_quiet sel _ (by unfold sumcheckRound; repeat quiet_step) fun a =>
      Pins.Mux.prod_quiet (fun _ _ => Pins.Mux.val_quiet _ _ _) (fun _ _ => Pins.Mux.val_quiet _ _ _) a _)
    (FreshFront.switched sel _ fresh each) front

/-- A level of the ladder of the largest stack log keeps the classes of the input words, the front classes and a ready
queue with no retained challenge, keeps the bound of the pool, and gives a claim and a residual of data values with
no offset and opened values of data values, for any hints and selectors. The claim at the start is a data value with no
offset, or the level folds with the constant one as its selector. The activity words and the height entries after
entry 0 of the ladder are words of the walk. Each level has one tree height or several heights of at least two bits.
The front classes hold at the start. -/
theorem levelU_frontClasses {merkle : Openings} {bound : merkle.Pool → Builder → Prop} {walk : Builder → Word → Prop}
    (h : OpeningsClasses merkle bound walk) (state : FoldState) (pool : merkle.Pool) (ladder : Ladder) (level : Nat)
    {s : Builder} {tr : Transcript} (hs : ForestReady s) (queue : QueueReady tr.sponge)
    (clear : tr.sponge.ground = none) (front : FrontClasses s tr) (hp : bound pool s)
    (cells : ∀ v ∈ ladder.levels.flatMap (fun slot => slot.active :: slot.height.entries.drop 1),
      ∀ c ∈ v.cells, ∀ i ∈ c.toList, walk s i)
    (depth : ∀ slot ∈ ladder.levels, slot.counts.length ≤ 1 ∨ 2 ≤ slot.height.low)
    (claim : DataValue s state.claim ∧ state.claim.offset = 0 ∨ FoldsAt ladder level)
    (residual : ∀ v ∈ state.residual, DataValue s v ∧ v.offset = 0) (values : ∀ v ∈ state.values, DataValue s v) :
    InputWalk s tr (state.level merkle pool ladder level) (LevelFrontClasses bound) := by
  unfold FoldState.level
  refine InputWalk.option fun top htop => InputWalk.option fun slot hslot => InputWalk.option fun count hcount => ?_
  have mslot := List.mem_of_getElem? hslot
  refine InputWalk.bindWith (LevelCarried.grow h) hs (⟨hp, cells, values, residual, front⟩ : LevelCarried bound walk
      tr pool (ladder.levels.flatMap (fun slot => slot.active :: slot.height.entries.drop 1)) state.values
      state.residual s)
    (P := fun (p : Val × List Val) u b => (QueueReady u.sponge ∧ u.sponge.ground = none ∧ DataValue b p.1 ∧
      p.1.offset = 0) ∧ FrontClasses b u) ?rounds ?rest
  case rounds =>
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine (InputWalk.loopLast _ _ _ (fun (p : Val × List Val) u b => (QueueReady u.sponge ∧
        u.sponge.ground = none ∧ (slot.active = .constant 1 ∨ DataValue b p.1 ∧ p.1.offset = 0)) ∧ FrontClasses b u)
      (fun p u b => (QueueReady u.sponge ∧ u.sponge.ground = none ∧ DataValue b p.1 ∧ p.1.offset = 0) ∧
        FrontClasses b u) hs ⟨⟨queue, clear, claim.symm.imp (fun f => f.1 slot hslot) id⟩, front⟩
      (fun _ _ _ ⟨⟨q, c, d, z⟩, f⟩ => ⟨⟨q, c, .inr ⟨d, z⟩⟩, f⟩) ?_).imp ?_
    · rintro _ _ ⟨c, _⟩ u b hb ⟨⟨q, cl, old⟩, f⟩
      refine (roundFront slot.active c hb q cl old f).bind fun x _ _ _ post => ?_
      obtain ⟨_, _⟩ := x
      exact InputWalk.pure post
    rintro ⟨c, fs⟩ u b - (post | ⟨empty, e, rfl, rfl⟩)
    · exact post
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    refine ⟨⟨queue, clear, claim.resolve_right fun f => ?_⟩, front⟩
    have : count = 0 := by simpa [Std.Legacy.Range.size] using empty
    exact absurd (f.2 top htop count hcount) (by omega)
  rintro ⟨c₀, fs⟩ u₁ b₁ g₁ r ⟨⟨q, cl, hc, zc⟩, f⟩
  have h₁ := g₁.forest hs
  refine (lastBranch_frontClasses slot.last slot.blocks h₁ q cl f).bindWith (LevelCarried.grow h) h₁
    ((r.move f).push ⟨hc, zc⟩) ?_
  rintro ⟨res, first⟩ u₂ b₂ g₂ r ⟨⟨q, cl, hres, hf, zf⟩, f⟩
  have h₂ := g₂.forest h₁
  refine (nextBranch_frontClasses slot.next slot.ood state.root first h₂ q cl hf zf f).bindWith (LevelCarried.grow h) h₂
    ((r.move f).append hres) ?_
  rintro ⟨⟨root, ood⟩, value, first⟩ u₃ b₃ g₃ r ⟨⟨q, cl, hv, zv, hf, zf⟩, f⟩
  have h₃ := g₃.forest h₂
  refine (queriesU_frontClasses first slot h₃ q cl hf (depth slot mslot) f).bindWith (LevelCarried.grow h) h₃
    ((r.move f).push ⟨hv, zv⟩) ?_
  rintro positions u₄ b₄ g₄ r ⟨⟨q, cl, hpos⟩, f⟩
  have h₄ := g₄.forest h₃
  have r := (r.move f).append hpos
  extract_lets tree glued sums jp
  have hrow (rowWords : OneHot) {b : Builder} (hb : ForestReady b)
      (r : LevelCarried bound walk u₄ pool (slot.active :: slot.height.entries.drop 1) state.values
        (positions ++ value :: (res ++ c₀ :: state.residual)) b) :
      InputWalk b u₄ (jp rowWords) (LevelFrontClasses bound) := by
    refine InputWalk.afterQuietWith (LevelCarried.grow h) hb r (eqKernel_ports _) (Pins.eqKernel_quiet _)
      fun eq b₅ g₅ r _ => ?_
    have h₅ := g₅.forest hb
    refine (switchedSample_frontClasses slot.next h₅ q cl r.onFront).bindWith (LevelCarried.grow h) h₅ r ?_
    rintro lambda u₆ b₆ g₆ r ⟨⟨hl, zl, q, cl⟩, f⟩
    have h₆ := g₆.forest h₅
    have r := (r.move f).push ⟨hl, zl⟩
    refine InputWalk.afterQuietWith (LevelCarried.grow h) h₆ r (levelWeights_ports _ _ _)
      (levelWeights_quiet _ _ _) fun factors bw gw r _ => ?_
    have h₆ := gw.forest h₆
    refine (rowsU_frontClasses h pool tree positions rowWords _ h₆ q cl r.onPool r.onWords
      (fun x m => r.onData x (by simp [m])) (fun ws => ?_) (fun ws => ?_) r.onFront).bindWith
        (LevelCarried.grow h) h₆ r ?_
    · split
      · exact PortActions.bind (PortActions.pure _) fun _ => dot_ports _ _
      · refine PortActions.bind (keepPorts_list _ fun g => ?_) fun _ => dot_ports _ _
        split
        · exact PortActions.pure _
        · exact keepPorts_buildFailure
    · split
      · exact Pins.Quietly.bind (Pins.Quietly.pure _) fun _ => Pins.dot_quiet _ _
      · refine Pins.Quietly.bind (Pins.Quietly.list _ fun g => ?_) fun _ => Pins.dot_quiet _ _
        split
        · exact Pins.Quietly.pure _
        · exact Pins.Quietly.fail
    rintro ⟨vals, pool'⟩ u₇ b₇ g₇ r ⟨⟨q, cl, hb₇, hvals⟩, f⟩
    have r := r.append hvals
    exact levelAfterRowsU_frontClasses h state slot top.logN c₀ fs res root ood value lambda positions vals pool'
      (g₇.forest h₆) q cl f hb₇ (fun x m => r.onData x (by simp at m ⊢; tauto)) r.onPlain
  have r₄ : LevelCarried bound walk u₄ pool (slot.active :: slot.height.entries.drop 1) state.values
      (positions ++ value :: (res ++ c₀ :: state.residual)) b₄ :=
    ⟨r.onPool, fun x m => r.onWords x (List.mem_flatMap.mpr ⟨slot, mslot, m⟩), r.onPlain, r.onData, r.onFront⟩
  split
  · rw [pure_bind]
    exact hrow ladder.lanes h₄ r₄
  · refine InputWalk.bind (P := fun _ v t => v = u₄ ∧ t = b₄) ⟨fun run => ?_⟩ fun o v t _ ⟨e₁, e₂⟩ => ?_
    · obtain ⟨one, rfl⟩ := lift_run run
      obtain ⟨rfl, -⟩ := oneHotFixed _ one
      exact ⟨growthInvariant.refl _, fun _ _ => id, rfl, rfl⟩
    subst e₁ e₂
    exact hrow o h₄ r₄

end VerifierCircuit.Proof
