-- New here: the last step's first two hops: the claimed values replaced off a bad event, the padding words drawn late.
module

public import Membership.Zk.Compose.EndClose.Flat

/-!
# From `gameA` to `gameLate`

* **`gameA_le`**, **`gameB_le`**: `gameA` and `gameB` output `true` within the probability that the run is not good
  (`RunGood`: the decision is constant, or the openings' claimed values are the data's and `T`'s data exists); the two
  games are one up to the verifier's claims, and one computation on a good run (`pr_le_add_bad`).
* **`gameB_pr`**: `gameB` outputs `true` as `gameLate witnessCells` does: the padding words are read only by the
  revealed values, so their draw commutes with `W`'s and `T`'s commitments and the challenges (`REq.swap_coins`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

section W

attribute [local instance] wZkLayout

/-! ## Identical until a bad event -/

/-- **Two games with one prefix** output `true` within the probability that the prefix's value is bad, if their ends
output `true` alike from every state on a value that is not bad. -/
theorem pr_le_add_bad {α : Type} (P : OracleComp LSpec α) (f g : α → OracleComp LSpec Bool) (B : α → Prop)
    (h : ∀ a, ¬ B a → ∀ σ c, Pr{let z ← runR (f a) σ c}[z.1.1 = true] = Pr{let z ← runR (g a) σ c}[z.1.1 = true])
    (σ : RomSim) (c : RomCache) :
    Pr{let z ← runR (P >>= f) σ c}[z.1.1 = true] ≤
      Pr{let z ← runR (P >>= g) σ c}[z.1.1 = true] + Pr{let z ← runR P σ c}[B z.1.1] := by
  rw [runR_bind, runR_bind]
  have key := prEvent_bind_le_add_of_forall_le (runR P σ c) (fun z ↦ runR (f z.1.1) z.1.2 z.2)
    (fun z ↦ runR (g z.1.1) z.1.2 z.2) (fun z ↦ (pure (B z.1.1) : ProbComp Prop)) (fun z ↦ z.1.1 = true)
    (fun z ↦ z.1.1 = true) (fun p ↦ p) (fun z ↦ by
      by_cases hB : B z.1.1
      · refine (prEvent_le_one _).trans (le_trans (le_of_eq ?_) le_add_self)
        simp [hB]
      · rw [h z.1.1 hB z.1.2 z.2]
        exact le_self_add)
  rw [bind_pure_comp, prEvent_map] at key
  exact key

/-- A game whose last step returns `b` outputs `true` with probability `1` or `0` as `b` is. -/
theorem pr_then_const {α : Type} (X : OracleComp LSpec α) (b : Bool) (σ : RomSim) (c : RomCache) :
    Pr{let z ← runR (X >>= fun _ ↦ (pure b : OracleComp LSpec Bool)) σ c}[z.1.1 = true] =
      if b = true then 1 else 0 := by
  rw [runR_bind]
  simp only [runR_pure]
  rw [bind_pure_comp, prEvent_map]
  split_ifs with hb
  · exact prEvent_eq_one_of_forall_mem_support _ _ fun _ _ ↦ hb
  · exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h ↦ hb h

/-! ## The claimed values -/

/-- **A decision that ignores the proof** and returns `b`. -/
def IsConst (g : GoodStart) : Prop := ∃ b : Bool, ∀ proof, g.1.2.2 proof = pure b

/-- **A good run**: the decision is constant, or the openings' claimed values are the data's and `T`'s data exists. -/
def RunGood (x : Run) : Prop :=
  IsConst x.g ∨ (wDataValue x = wValueR x.r ∧ tDataValue x = tValueR x.r ∧ (dataR x).isSome)

/-- The proof made reads only whether `T`'s data exists. -/
theorem proofOfAll_some (index : Option (Prover.Committed indexShapeD)) (d d' : TData) (wCom tCom : Commitment)
    (revealed : List E) (r : Option (Commitments × Claims)) (wO iO tO : Option Spec.Bytes) :
    proofOfAll index (some d) wCom tCom revealed r wO iO tO =
      proofOfAll index (some d') wCom tCom revealed r wO iO tO := by
  unfold proofOfAll
  rcases index with _ | _ <;> rcases r with _ | ⟨_, _⟩ <;> rcases wO with _ | _ <;> rcases iO with _ | _ <;>
    rcases tO with _ | _ <;> rfl

/-- An end whose decision is constant returns it. -/
theorem endWith_const (wp : WProve) (x : Run) (wv tv : E) (data : Option TData) {b : Bool}
    (hb : ∀ proof, x.g.1.2.2 proof = pure b) :
    endWith wp x wv tv data = (do
      let _ ← wp x.m.wC (wPointR x.r) wv
      let _ ← embedE (indexOpenE x.index x.r)
      let _ ← @lazyProve tZkLayout _ _ lazyOps _ (@fakePick tZkLayout tDataVars) Spec.Frame.logInvRate x.m.tC
        (tPointR x.r) tv
      pure ()) >>= fun _ ↦ pure b := by
  simp only [endWith, hb, embedE_pure', bind_assoc, pure_bind]

/-- **On a good run, `gameA`'s and `gameB`'s ends output `true` alike.** -/
theorem contA_contB (x : Run) (hx : RunGood x) (σ : RomSim) (c : RomCache) :
    Pr{let z ← runR (contA wProveLazy x) σ c}[z.1.1 = true] =
      Pr{let z ← runR (contB wProveLazy x) σ c}[z.1.1 = true] := by
  rcases hx with ⟨b, hb⟩ | ⟨hw, ht, hd⟩
  · rw [contA, contB, endWith_const _ _ _ _ _ hb, endWith_const _ _ _ _ _ hb, pr_then_const, pr_then_const]
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
    unfold contA contB endWith
    rw [hw, ht, hd]
    simp only [proofOfAll_some _ d ⟨#[], #[]⟩]

/-- `gameA` outputs `true` as its run from the first state does. -/
theorem pr_runRom {α : Type} (X : OracleComp LSpec α) (p : α → Prop) :
    Pr{let a ← runRom (simulateQ (lazyImpl plainBase) X)}[p a] =
      Pr{let z ← runR X (Common.SimState.init Common.KState320.zero) ∅}[p z.1.1] := by
  rw [runRom_eq_runR, prEvent_map]

/-- **`gameA` is `gameB` until the run is not good.** -/
theorem gameA_le (start : OracleComp ESpec GoodStart) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (gameA start))}[b = true] ≤
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (gameB start))}[b = true] +
        Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[¬ RunGood x] := by
  rw [pr_runRom, pr_runRom, pr_runRom]
  exact pr_le_add_bad _ _ _ _ (fun x hx σ c ↦ contA_contB x (not_not.mp hx) σ c) _ _

/-- **`gameB` is `gameA` until the run is not good.** -/
theorem gameB_le (start : OracleComp ESpec GoodStart) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (gameB start))}[b = true] ≤
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (gameA start))}[b = true] +
        Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[¬ RunGood x] := by
  rw [pr_runRom, pr_runRom, pr_runRom]
  exact pr_le_add_bad _ _ _ _ (fun x hx σ c ↦ (contA_contB x (not_not.mp hx) σ c).symm) _ _

/-! ## The padding words drawn late -/

/-- **Coins commute with a computation of the game** that does not read them. -/
theorem REq.swap_coins {α β γ : Type} (coins : Rpm.Coins α) (X : OracleComp LSpec β)
    (k : α → β → OracleComp LSpec γ) :
    REq (lazyOps.lift (Rpm.liftCoins coins) >>= fun a ↦ X >>= fun b ↦ k a b)
      (X >>= fun b ↦ lazyOps.lift (Rpm.liftCoins coins) >>= fun a ↦ k a b) := fun σ c ↦ by
  have hl : ∀ σ' c', runR (lazyOps.lift (Rpm.liftCoins coins)) σ' c' =
      (fun a ↦ ((a, σ'), c')) <$> coins.toProbComp := fun σ' c' ↦ runS_liftCoins coins σ' c'
  rw [runR_bind, hl, bind_map_left, runR_bind]
  simp only [runR_bind, hl, bind_map_left]
  exact relTriple_bind_bind_swap_eqRel

/-- **`gameB` outputs `true` as `gameLate witnessCells` does.** -/
theorem gameB_pr (start : OracleComp ESpec GoodStart) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (gameB start))}[b = true] =
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (gameLate witnessCells start))}[b = true] := by
  refine pr_eq_of_oeq (OEq.of_req ?_)
  unfold gameB preAWith gameLate contLate
  simp only [bind_assoc, pure_bind]
  refine REq.bind (REq.refl _) fun g ↦ REq.bind (REq.refl _) fun index ↦ ?_
  exact REq.swap_coins (draws paddingCount uniformWord) _ _

end W

/-- info: 'Membership.Zk.Compose.gameA_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gameA_le

/-- info: 'Membership.Zk.Compose.gameB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gameB_le

/-- info: 'Membership.Zk.Compose.gameB_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gameB_pr

end Membership.Zk.Compose

end
