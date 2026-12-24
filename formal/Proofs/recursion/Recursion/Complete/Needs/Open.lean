module

public import Recursion.Complete.Needs.Cost
public import Recursion.Complete.Needs.OpenGame

/-!
# π2's openings refused

The staged experiment is, three ways, a game with one honest opening whose shape the run chooses
(`Recursion.Complete.openingGameD`): `W`'s (`expN_eq_W`: before it, the label's hash; between its commitment and its
point, `α, γ`, `Q`'s commitment, `t` and the fold, the verifier, the setup's commitment), the setup's (`expN_eq_S`)
and `Q`'s (`expN_eq_Q`). So each is refused with probability at most leanPCS's `completenessBound` of the calls before
the opening (`openingGameD_le`, `Cost.lean`), within `Q + 2^62`: **`openNeeds`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Security.Recursion
open PcsUse (Always always_bind always_pure always_map)
open Membership.Completeness (someOr mergeE AlwaysE AlwaysOk CostE costE_bind costE_lift costE_pure costE_throw
  costE_mono costE_bind_always costE_someOr alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw alwaysE_bind
  alwaysE_lift alwaysE_pure alwaysE_throw)
open Membership.Soundness (cost_bind cost_pure cost_map cost_mono cost_bind_always)

/-! ## Common pieces -/

/-- What the run holds after the label's hash. -/
abbrev B1 : Type := B0 × Bytes

/-- **Before `W`'s commitment**: before π2's prover, then the label's hash. -/
def preW (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : ExceptT NOut Rpm.Comp B1 :=
  pre0 d program adversary >>= fun b ↦ (liftM (seedOf d b) : ExceptT NOut Rpm.Comp Bytes) >>= fun seed ↦
    pure (b, seed)

/-- A stop of a step: one of `s`. -/
theorem alwaysE_someOr' {α : Type} (x : Rpm.Comp (Option α)) {e : NOut} {P : NOut → Prop} (h : P e) :
    AlwaysE (someOr x e) P :=
  Membership.Completeness.alwaysE_someOr x h

/-- A step's value has what every `some` of the computation has. -/
theorem alwaysOk_someOr {α ε : Type} (x : Rpm.Comp (Option α)) (e : ε) {R : α → Prop}
    (h : Always x fun o ↦ ∀ a, o = some a → R a) : AlwaysOk (someOr x e) R := by
  unfold someOr
  refine alwaysOk_bind (alwaysOk_lift _ h) fun o ho ↦ ?_
  rcases o with _ | a
  · exact alwaysOk_throw _ _
  · exact alwaysOk_pure (ho a rfl)

/-- **Before π2's prover**, the stops are the setup's, π1's and the claim's form's. -/
theorem alwaysE_pre0_stop (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    AlwaysE (pre0 d program adversary) fun o ↦ o.stop = some .setup ∨ o.stop = some .pi1 ∨ o.stop = some .scope := by
  unfold pre0
  refine alwaysE_bind (alwaysE_lift _ _) fun s ↦ ?_
  match s with
  | none => exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_throw (Or.inl rfl)
  | some st =>
    refine alwaysE_bind (alwaysE_lift _ _) fun choice ↦ alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_
    match o with
    | none => exact alwaysE_throw (Or.inr (Or.inl rfl))
    | some pi1 =>
      dsimp only
      split
      · exact alwaysE_throw (Or.inr (Or.inr rfl))
      · exact alwaysE_pure _ _

theorem alwaysE_preW (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) {s : Stop}
    (hs : s ≠ .setup ∧ s ≠ .pi1 ∧ s ≠ .scope) : AlwaysE (preW d program adversary) fun o ↦ ¬ o.stop = some s := by
  unfold preW
  refine alwaysE_bind ((alwaysE_pre0_stop d program adversary).mono fun o ho h ↦ ?_) fun _ ↦
    alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _
  rw [h] at ho
  rcases ho with h' | h' | h' <;> cases h' <;> simp_all

/-- What the run holds after the label's hash: a claim of π2's form, a 32-byte seed. -/
def PreW (x : B1) : Prop := PreOk x.1 ∧ x.2.length = 32

theorem alwaysOk_preW (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : AlwaysOk (preW d program adversary) PreW := by
  unfold preW
  exact alwaysOk_bind (alwaysOk_pre0 d program adversary) fun b hb ↦
    alwaysOk_bind (alwaysOk_lift _ (Pi2.Sound.always_keccak _)) fun _ hs ↦ alwaysOk_pure ⟨hb, hs⟩

/-- **Before `W`'s commitment**, at most `2^41 + Q + 2^32 + 1` calls. -/
theorem preW_cost (hp : Pi1Honest) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    {adversary : Setup → Rpm.Comp CompletenessChoice} {Q : ℕ}
    (hQ : ∀ st, (adversary st).QueryCostAtMost Rpm.permutationCallCost Q) :
    CostE (preW d program adversary) (2 ^ 40 + 2 ^ 40 + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0)) := by
  unfold preW
  exact costE_bind_always (pre0_cost hp d program hQ) (alwaysOk_pre0 d program adversary) fun b hb ↦
    costE_bind (costE_lift (seed_cost hb)) fun _ ↦ costE_pure _ _

/-- A stop of π2's prover is not one of `s` unless it is. -/
theorem stopB_ne {d : Spec.Recursion.Deployment} {b : B0} {s s' : Stop} (h : s ≠ s') : ¬ (stopB d b s).stop = some s' :=
  fun e ↦ h (Option.some.inj e)

/-- `leanPCS`'s completeness bound grows with the calls. -/
theorem completenessBound_mono {a b : ℕ} (h : a ≤ b) : LeanPcs.completenessBound a ≤ LeanPcs.completenessBound b := by
  unfold LeanPcs.completenessBound
  have : (a : ℚ) ≤ b := by exact_mod_cast h
  gcongr

/-! ## `W`'s opening -/

section W

variable (d : Spec.Recursion.Deployment)

/-- What `W`'s game carries from its commitment to its point. -/
abbrev GW (x : B1) : Type := QCom d x.1 × (Unit × Chan) × Reduced × SCom d x.1

/-- **Between `W`'s commitment and its point.** -/
def midW (x : B1) (wc : LeanPcs.Commitment) :
    ExceptT NOut Rpm.Comp (GW d x × Vector E (instOf d x.1).circuit.witnessShape.n) := do
  let r1 ← someOr ((midWQ Rpm.queryPermutation wc).run (chan0 x.2 (readsOf d x.1))).run (stopB d x.1 .commit)
  let qCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (qShapeOf (instOf d x.1).circuit)
    (qWordsOf (instOf d x.1) (wOf d x.1) r1.1.1 r1.1.2)) (stopB d x.1 .commit)
  let r2 ← someOr ((tailQ Rpm.queryPermutation (instOf d x.1) (wOf d x.1) qCom.commitment).run r1.2).run
    (stopB d x.1 .commit)
  let reduced ← someOr ((instOf d x.1).verifyWith Rpm.queryPermutation (claimOf x.1.2.1).bytes r2.2.data)
    (stopB d x.1 .verify)
  let sCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (instOf d x.1).circuit.setupShape
    (setupWords (instOf d x.1).circuit)) (stopB d x.1 .commit)
  pure ((qCom, r2, reduced, sCom), Membership.toPoint _ reduced.witness.1)

/-- **After `W`'s opening.** -/
def restW (x : B1) (_ : WCom d x.1) (p : GW d x × Vector E (instOf d x.1).circuit.witnessShape.n) (pw : Bytes) :
    ExceptT NOut Rpm.Comp NOut :=
  kPS d x.1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 pw

set_option maxHeartbeats 4000000 in
/-- **The staged experiment is `W`'s opening game.** -/
theorem expN_eq_W (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice) :
    expN d program adversary = openingGameD (Γ := GW d) (fun x ↦ (instOf d x.1).circuit.witnessShape)
      (preW d program adversary)
      (fun x ↦ stackOf (instOf d x.1).circuit.witnessShape.n (wWordsOf (instOf d x.1).circuit (wOf d x.1)))
      (midW d) (fun x ↦ stopB d x.1 .commit) (fun x _ ↦ stopB d x.1 .wProve) (restW d) := by
  unfold expN openingGameD preW
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b ↦ ?_
  rw [after0_eq]
  refine bind_congr fun seed ↦ ?_
  unfold kW kM kQ kT kV kS kPW midW restW
  simp only [bind_assoc, pure_bind]

set_option maxHeartbeats 4000000 in
theorem alwaysE_midW (x : B1) (c : LeanPcs.Commitment) :
    AlwaysE (midW d x c) fun z ↦ ¬ z.stop = some .wProve := by
  unfold midW
  exact alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦ alwaysE_pure _ _

set_option maxHeartbeats 4000000 in
theorem always_restW (x : B1) (c : WCom d x.1) (p : GW d x × Vector E (instOf d x.1).circuit.witnessShape.n)
    (o : Bytes) : Always (restW d x c p o).run fun r ↦ ¬ (mergeE r).stop = some .wProve := by
  unfold restW kPS
  refine alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .wProve) (alwaysE_someOr' _ (stopB_ne (by decide)))
    fun _ ↦ ?_
  unfold kPQ
  refine alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .wProve) (alwaysE_someOr' _ (stopB_ne (by decide)))
    fun _ ↦ ?_
  unfold kF
  exact alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .wProve) (alwaysE_lift _ _) fun _ h ↦ by cases h

/-- `W`'s game's calls between its commitment and its point. -/
abbrev midWCalls : ℕ := (LeanPcs.VCalls.blocks (32 + (120 + 64)) + LeanPcs.VCalls.blocks 32) +
  (2 ^ 40 + ((LeanPcs.VCalls.blocks 96 + LeanPcs.VCalls.blocks 248) + (2 ^ 6 + (2 ^ 40 + 0))))

set_option maxHeartbeats 4000000 in
theorem midW_cost (hd : Deployed) (hdd : d ∈ deployments .values) (x : B1) (hx : PreW x) (c : LeanPcs.Commitment) :
    (midW d x c).run.QueryCostAtMost Rpm.permutationCallCost midWCalls := by
  have hok : ChanOk 120 (chan0 x.2 (readsOf d x.1)) :=
    ⟨hx.2, by simp only [chan0, Chan.init]; have := readsOf_length hd hdd x.1; omega⟩
  have hfold : (instOf d x.1).spec.fold = .values := hd.fold d hdd x.1.1.pi1
  have hrow : (instOf d x.1).circuit.logRow = 3 := hd.logRow d hdd x.1.1.pi1
  have hcl := (Pi2.Sound.publicInputOf_spec hx.1).1
  unfold midW
  refine costE_bind_always (costE_someOr (midWQ_cost c 120 _ hok).1 _)
    (alwaysOk_someOr _ _ (midWQ_cost c 120 _ hok).2) fun r1 hr1 ↦ ?_
  refine costE_bind (costE_someOr (PcsUse.commit_cost _ _) _) fun qCom ↦ ?_
  refine costE_bind (costE_someOr (tailQ_cost hfold hrow (wOf d x.1) qCom.commitment r1.2 hr1).1 _)
    fun _ ↦ ?_
  refine costE_bind (costE_someOr (verify_cost hd hdd x.1.1 hcl) _) fun _ ↦ ?_
  exact costE_bind (costE_someOr (PcsUse.commit_cost _ _) _) fun _ ↦ costE_pure _ 0

set_option maxHeartbeats 4000000 in
/-- **`W`'s opening is refused** with probability at most leanPCS's completeness bound. -/
theorem pr_wProve_le (hp : Pi1Honest) (hd : Deployed) (hdd : d ∈ deployments .values) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) (Q : ℕ) (hb : Budget adversary Q) :
    Rpm.Pr (Rpm.run (gameN d program adversary)) (fun o ↦ o.stop = some .wProve) ≤
      LeanPcs.completenessBound (Q + 2 ^ 62) := by
  have h1 : 2 ^ 40 + 2 ^ 40 + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0) + midWCalls < 2 ^ 250 := by
    have := hb.2
    simp only [midWCalls, LeanPcs.VCalls.blocks]
    omega
  have h2 : 2 ^ 40 + 2 ^ 40 + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0) + midWCalls ≤ Q + 2 ^ 62 := by
    simp only [midWCalls, LeanPcs.VCalls.blocks]
    omega
  have key := openingGameD_le (Γ := GW d) (fun x ↦ (instOf d x.1).circuit.witnessShape) (preW d program adversary)
    (fun x ↦ stackOf (instOf d x.1).circuit.witnessShape.n (wWordsOf (instOf d x.1).circuit (wOf d x.1)))
    (midW d) (fun x ↦ stopB d x.1 .commit) (fun x _ ↦ stopB d x.1 .wProve) (restW d)
    (fun o ↦ o.stop = some .wProve) PreW (fun x _ ↦ (pi2Shapes_valid (hd.facts d hdd x.1.1)).1)
    (alwaysE_preW d program adversary ⟨by decide, by decide, by decide⟩) (alwaysOk_preW d program adversary)
    (fun _ ↦ stopB_ne (by decide)) (alwaysE_midW d) (always_restW d) (preW_cost hp d program hb.1)
    (midW_cost d hd hdd) h1
  rw [← expN_eq_W] at key
  exact key.trans (completenessBound_mono h2)

end W

end Recursion.Complete

end
