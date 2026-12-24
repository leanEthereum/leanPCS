module

public import Recursion.Complete.Needs.Cost
public import Recursion.Complete.Needs.OpenGame

/-!
# π2's openings refused

The staged experiment is, three ways, a game with one honest opening whose shape the run chooses
(`Recursion.Complete.openingGameD`): `W`'s (`expN_eq_W`: before it, the label's hash; between its commitment and its
point, `α, γ`, `Q`'s commitment, `t` and the fold, the verifier, the setup's commitment), the setup's (`expN_eq_S`)
and `Q`'s (`expN_eq_Q`). So each is refused with probability at most leanPCS's `completenessBound` of the calls before
the opening (`openingGameD_le`, `Cost.lean`), within `Q + 2^34`: **`openNeeds`**.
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

/-- **Before `W`'s commitment**, at most `2^31 + Q + 2^32 + 1` calls. -/
theorem preW_cost (hp : Pi1Honest) (d : Spec.Recursion.Deployment) {F : Fold} (hd : Deployed F)
    (hdd : d ∈ deployments F) (program : Spec.KeccakVm.Program)
    {adversary : Setup → Rpm.Comp CompletenessChoice} {Q : ℕ}
    (hQ : ∀ st, (adversary st).QueryCostAtMost Rpm.permutationCallCost Q) :
    CostE (preW d program adversary) (commitMax + commitMax + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0)) := by
  unfold preW
  exact costE_bind_always (pre0_cost hp d hd hdd program hQ) (alwaysOk_pre0 d program adversary) fun b hb ↦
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
  let r2 ← someOr ((tailQ Rpm.queryPermutation (instOf d x.1) (wOf d x.1) (claimOf x.1.2.1).bytes (readsOf d x.1)
    r1.1.1 r1.1.2 qCom.commitment).run r1.2).run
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
  (commitMax + (tailCalls + (2 ^ 6 + (commitMax + 0))))

set_option maxHeartbeats 4000000 in
theorem midW_cost {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (x : B1) (hx : PreW x) (c : LeanPcs.Commitment) :
    (midW d x c).run.QueryCostAtMost Rpm.permutationCallCost midWCalls := by
  have hok : ChanOk 120 (chan0 x.2 (readsOf d x.1)) :=
    ⟨hx.2, by simp only [chan0, Chan.init]; have := readsOf_length hd hdd x.1; omega⟩
  have hfold : (instOf d x.1).spec.fold = F := hd.fold d hdd x.1.1.pi1
  have hrow : (instOf d x.1).circuit.logRow = Pi2.Sound.foldLogRow F := hd.logRow d hdd x.1.1.pi1
  have hcl := (Pi2.Sound.publicInputOf_spec hx.1).1
  unfold midW
  refine costE_bind_always (costE_someOr (midWQ_cost c 120 _ hok).1 _)
    (alwaysOk_someOr _ _ (midWQ_cost c 120 _ hok).2) fun r1 hr1 ↦ ?_
  refine costE_bind (costE_someOr (commitQ_cost (hd.facts d hdd x.1.1) _) _) fun qCom ↦ ?_
  refine costE_bind (costE_someOr (tailQ_costF hfold hrow (wOf d x.1) _ _ _ _ qCom.commitment r1.2 hr1).1 _)
    fun _ ↦ ?_
  refine costE_bind (costE_someOr (verify_cost hd hdd x.1.1 hcl) _) fun _ ↦ ?_
  exact costE_bind (costE_someOr (commitS_cost (hd.facts d hdd x.1.1) _) _) fun _ ↦ costE_pure _ 0

set_option maxHeartbeats 4000000 in
/-- **`W`'s opening is refused** with probability at most leanPCS's completeness bound. -/
theorem pr_wProve_le (hp : Pi1Honest) {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) (Q : ℕ) (hb : Budget adversary Q) :
    Rpm.Pr (Rpm.run (gameN d program adversary)) (fun o ↦ o.stop = some .wProve) ≤
      LeanPcs.completenessBound (Q + 2 ^ 34) := by
  have h1 : commitMax + commitMax + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0) + midWCalls < 2 ^ 250 := by
    have := hb.2
    simp only [midWCalls, LeanPcs.VCalls.blocks, tailCalls, commitMax, openMax]
    omega
  have h2 : commitMax + commitMax + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0) + midWCalls ≤ Q + 2 ^ 34 := by
    simp only [midWCalls, LeanPcs.VCalls.blocks, tailCalls, commitMax, openMax]
    omega
  have key := openingGameD_le (Γ := GW d) (fun x ↦ (instOf d x.1).circuit.witnessShape) (preW d program adversary)
    (fun x ↦ stackOf (instOf d x.1).circuit.witnessShape.n (wWordsOf (instOf d x.1).circuit (wOf d x.1)))
    (midW d) (fun x ↦ stopB d x.1 .commit) (fun x _ ↦ stopB d x.1 .wProve) (restW d)
    (fun o ↦ o.stop = some .wProve) PreW (fun x _ ↦ (pi2Shapes_valid (hd.facts d hdd x.1.1)).1)
    (alwaysE_preW d program adversary ⟨by decide, by decide, by decide⟩) (alwaysOk_preW d program adversary)
    (fun _ ↦ stopB_ne (by decide)) (alwaysE_midW d) (always_restW d) (preW_cost hp d hd hdd program hb.1)
    (midW_cost d hd hdd) h1
  rw [← expN_eq_W] at key
  exact key.trans (completenessBound_mono h2)

end W

/-! ## The setup's opening -/

section S

variable (d : Spec.Recursion.Deployment)

/-- What the run holds before the setup's commitment: π1's run, `W`'s and `Q`'s tables, the channel, the reduction. -/
abbrev SPre : Type := (b : B0) × WCom d b × QCom d b × (Unit × Chan) × Reduced

/-- **Before the setup's commitment**: `W`'s, `α, γ`, `Q`'s, `t` and the fold, the verifier. -/
def preS (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice) :
    ExceptT NOut Rpm.Comp (SPre d) := do
  let x ← preW d program adversary
  let wCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (instOf d x.1).circuit.witnessShape
    (stackOf (instOf d x.1).circuit.witnessShape.n (wWordsOf (instOf d x.1).circuit (wOf d x.1))))
    (stopB d x.1 .commit)
  let r1 ← someOr ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 x.2 (readsOf d x.1))).run
    (stopB d x.1 .commit)
  let qCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (qShapeOf (instOf d x.1).circuit)
    (qWordsOf (instOf d x.1) (wOf d x.1) r1.1.1 r1.1.2)) (stopB d x.1 .commit)
  let r2 ← someOr ((tailQ Rpm.queryPermutation (instOf d x.1) (wOf d x.1) (claimOf x.1.2.1).bytes (readsOf d x.1)
    r1.1.1 r1.1.2 qCom.commitment).run r1.2).run
    (stopB d x.1 .commit)
  let reduced ← someOr ((instOf d x.1).verifyWith Rpm.queryPermutation (claimOf x.1.2.1).bytes r2.2.data)
    (stopB d x.1 .verify)
  pure ⟨x.1, wCom, qCom, r2, reduced⟩

/-- **Between the setup's commitment and its point**: `W`'s opening. -/
def midS (y : SPre d) (_ : LeanPcs.Commitment) :
    ExceptT NOut Rpm.Comp (Bytes × Vector E (instOf d y.1).circuit.setupShape.n) := do
  let pw ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation y.2.1 (Membership.toPoint _ y.2.2.2.2.witness.1))
    (stopB d y.1 .wProve)
  pure (pw, Membership.toPoint _ y.2.2.2.2.setup.1)

/-- **After the setup's opening.** -/
def restS (y : SPre d) (_ : SCom d y.1) (p : Bytes × Vector E (instOf d y.1).circuit.setupShape.n) (ps : Bytes) :
    ExceptT NOut Rpm.Comp NOut :=
  kPQ d y.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 p.1 ps

set_option maxHeartbeats 4000000 in
/-- **The staged experiment is the setup's opening game.** -/
theorem expN_eq_S (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice) :
    expN d program adversary = openingGameD (Γ := fun _ ↦ Bytes) (fun y : SPre d ↦ (instOf d y.1).circuit.setupShape)
      (preS d program adversary) (fun y ↦ setupWords (instOf d y.1).circuit) (midS d)
      (fun y ↦ stopB d y.1 .commit) (fun y _ ↦ stopB d y.1 .sProve) (restS d) := by
  unfold expN openingGameD preS preW
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b ↦ ?_
  rw [after0_eq]
  refine bind_congr fun seed ↦ ?_
  unfold kW kM kQ kT kV kS kPW kPS midS restS
  simp only [bind_assoc, pure_bind]

set_option maxHeartbeats 4000000 in
theorem alwaysE_preS (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice) :
    AlwaysE (preS d program adversary) fun z ↦ ¬ z.stop = some .sProve := by
  unfold preS
  exact alwaysE_bind (alwaysE_preW d program adversary ⟨by decide, by decide, by decide⟩) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦ alwaysE_pure _ _

set_option maxHeartbeats 4000000 in
theorem alwaysE_midS (y : SPre d) (c : LeanPcs.Commitment) :
    AlwaysE (midS d y c) fun z ↦ ¬ z.stop = some .sProve := by
  unfold midS
  exact alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦ alwaysE_pure _ _

set_option maxHeartbeats 4000000 in
theorem always_restS (y : SPre d) (c : SCom d y.1) (p : Bytes × Vector E (instOf d y.1).circuit.setupShape.n)
    (o : Bytes) : Always (restS d y c p o).run fun r ↦ ¬ (mergeE r).stop = some .sProve := by
  unfold restS kPQ
  refine alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .sProve) (alwaysE_someOr' _ (stopB_ne (by decide)))
    fun _ ↦ ?_
  unfold kF
  exact alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .sProve) (alwaysE_lift _ _) fun _ h ↦ by cases h

/-- The setup's game's calls before its commitment, past `preW`'s. -/
abbrev preSCalls : ℕ := commitMax + ((LeanPcs.VCalls.blocks (32 + (120 + 64)) + LeanPcs.VCalls.blocks 32) +
  (commitMax + (tailCalls + (2 ^ 6 + 0))))

set_option maxHeartbeats 4000000 in
theorem preS_cost (hp : Pi1Honest) {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (program : Spec.KeccakVm.Program)
    {adversary : Setup → Rpm.Comp CompletenessChoice} {Q : ℕ}
    (hQ : ∀ st, (adversary st).QueryCostAtMost Rpm.permutationCallCost Q) :
    CostE (preS d program adversary)
      (commitMax + commitMax + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0) + preSCalls) := by
  unfold preS
  refine costE_bind_always (preW_cost hp d hd hdd program hQ) (alwaysOk_preW d program adversary) fun x hx ↦ ?_
  have hok : ChanOk 120 (chan0 x.2 (readsOf d x.1)) :=
    ⟨hx.2, by simp only [chan0, Chan.init]; have := readsOf_length hd hdd x.1; omega⟩
  have hfold : (instOf d x.1).spec.fold = F := hd.fold d hdd x.1.1.pi1
  have hrow : (instOf d x.1).circuit.logRow = Pi2.Sound.foldLogRow F := hd.logRow d hdd x.1.1.pi1
  have hcl := (Pi2.Sound.publicInputOf_spec hx.1).1
  refine costE_bind (costE_someOr (commitW_cost (hd.facts d hdd x.1.1) _) _) fun wCom ↦ ?_
  refine costE_bind_always (costE_someOr (midWQ_cost wCom.commitment 120 _ hok).1 _)
    (alwaysOk_someOr _ _ (midWQ_cost wCom.commitment 120 _ hok).2) fun r1 hr1 ↦ ?_
  refine costE_bind (costE_someOr (commitQ_cost (hd.facts d hdd x.1.1) _) _) fun qCom ↦ ?_
  refine costE_bind (costE_someOr (tailQ_costF hfold hrow (wOf d x.1) _ _ _ _ qCom.commitment r1.2 hr1).1 _)
    fun _ ↦ ?_
  exact costE_bind (costE_someOr (verify_cost hd hdd x.1.1 hcl) _) fun _ ↦ costE_pure _ 0

set_option maxHeartbeats 4000000 in
theorem midS_cost {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (y : SPre d) (c : LeanPcs.Commitment) :
    (midS d y c).run.QueryCostAtMost Rpm.permutationCallCost (openMax + 0) := by
  unfold midS
  exact costE_bind (costE_someOr (proveW_cost (hd.facts d hdd y.1.1) _ _) _) fun _ ↦ costE_pure _ 0

set_option maxHeartbeats 4000000 in
/-- **The setup's opening is refused** with probability at most leanPCS's completeness bound. -/
theorem pr_sProve_le (hp : Pi1Honest) {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) (Q : ℕ) (hb : Budget adversary Q) :
    Rpm.Pr (Rpm.run (gameN d program adversary)) (fun o ↦ o.stop = some .sProve) ≤
      LeanPcs.completenessBound (Q + 2 ^ 34) := by
  have h1 : commitMax + commitMax + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0) + preSCalls + (openMax + 0) <
      2 ^ 250 := by
    have := hb.2
    simp only [preSCalls, LeanPcs.VCalls.blocks, tailCalls, commitMax, openMax]
    omega
  have h2 : commitMax + commitMax + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0) + preSCalls + (openMax + 0) ≤
      Q + 2 ^ 34 := by
    simp only [preSCalls, LeanPcs.VCalls.blocks, tailCalls, commitMax, openMax]
    omega
  have key := openingGameD_le (Γ := fun _ ↦ Bytes) (fun y : SPre d ↦ (instOf d y.1).circuit.setupShape)
    (preS d program adversary) (fun y ↦ setupWords (instOf d y.1).circuit) (midS d)
    (fun y ↦ stopB d y.1 .commit) (fun y _ ↦ stopB d y.1 .sProve) (restS d)
    (fun o ↦ o.stop = some .sProve) (fun _ ↦ True) (fun y _ ↦ (pi2Shapes_valid (hd.facts d hdd y.1.1)).2.2)
    (alwaysE_preS d program adversary) ((Membership.Soundness.always_true _).mono fun _ _ _ _ ↦ trivial)
    (fun _ ↦ stopB_ne (by decide)) (alwaysE_midS d) (always_restS d) (preS_cost d hp hd hdd program hb.1)
    (fun y _ c ↦ midS_cost d hd hdd y c) h1
  rw [← expN_eq_S] at key
  exact key.trans (completenessBound_mono h2)

end S

/-! ## `Q`'s opening -/

section Q

variable (d : Spec.Recursion.Deployment)

/-- What the run holds before `Q`'s commitment: π1's run, `W`'s table, `α, γ` and the channel. -/
abbrev QPre : Type := (b : B0) × WCom d b × ((E × E) × Chan)

/-- **Before `Q`'s commitment**: `W`'s, `α, γ`. -/
def preQ (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice) :
    ExceptT NOut Rpm.Comp (QPre d) := do
  let x ← preW d program adversary
  let wCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (instOf d x.1).circuit.witnessShape
    (stackOf (instOf d x.1).circuit.witnessShape.n (wWordsOf (instOf d x.1).circuit (wOf d x.1))))
    (stopB d x.1 .commit)
  let r1 ← someOr ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 x.2 (readsOf d x.1))).run
    (stopB d x.1 .commit)
  pure ⟨x.1, wCom, r1⟩

/-- What `Q`'s game carries from its commitment to its point. -/
abbrev GQ (_ : QPre d) : Type := (Unit × Chan) × Reduced × Bytes × Bytes

/-- **Between `Q`'s commitment and its point**: `t` and the fold, the verifier, the setup's commitment, `W`'s and the
setup's openings. -/
def midQ (y : QPre d) (qc : LeanPcs.Commitment) :
    ExceptT NOut Rpm.Comp (GQ d y × Vector E (qShapeOf (instOf d y.1).circuit).n) := do
  let r2 ← someOr ((tailQ Rpm.queryPermutation (instOf d y.1) (wOf d y.1) (claimOf y.1.2.1).bytes (readsOf d y.1)
    y.2.2.1.1 y.2.2.1.2 qc).run y.2.2.2).run (stopB d y.1 .commit)
  let reduced ← someOr ((instOf d y.1).verifyWith Rpm.queryPermutation (claimOf y.1.2.1).bytes r2.2.data)
    (stopB d y.1 .verify)
  let sCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (instOf d y.1).circuit.setupShape
    (setupWords (instOf d y.1).circuit)) (stopB d y.1 .commit)
  let pw ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation y.2.1 (Membership.toPoint _ reduced.witness.1))
    (stopB d y.1 .wProve)
  let ps ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation sCom (Membership.toPoint _ reduced.setup.1))
    (stopB d y.1 .sProve)
  pure ((r2, reduced, pw, ps), Membership.toPoint _ reduced.quotient.1)

/-- **After `Q`'s opening.** -/
def restQ (y : QPre d) (_ : QCom d y.1) (p : GQ d y × Vector E (qShapeOf (instOf d y.1).circuit).n) (pq : Bytes) :
    ExceptT NOut Rpm.Comp NOut :=
  kF d y.1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 pq

set_option maxHeartbeats 4000000 in
/-- **The staged experiment is `Q`'s opening game.** -/
theorem expN_eq_Q (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice) :
    expN d program adversary = openingGameD (Γ := GQ d) (fun y : QPre d ↦ qShapeOf (instOf d y.1).circuit)
      (preQ d program adversary) (fun y ↦ qWordsOf (instOf d y.1) (wOf d y.1) y.2.2.1.1 y.2.2.1.2) (midQ d)
      (fun y ↦ stopB d y.1 .commit) (fun y _ ↦ stopB d y.1 .qProve) (restQ d) := by
  unfold expN openingGameD preQ preW
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b ↦ ?_
  rw [after0_eq]
  refine bind_congr fun seed ↦ ?_
  unfold kW kM kQ kT kV kS kPW kPS kPQ midQ restQ
  simp only [bind_assoc, pure_bind]

set_option maxHeartbeats 4000000 in
theorem alwaysE_preQ (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice) :
    AlwaysE (preQ d program adversary) fun z ↦ ¬ z.stop = some .qProve := by
  unfold preQ
  exact alwaysE_bind (alwaysE_preW d program adversary ⟨by decide, by decide, by decide⟩) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦ alwaysE_pure _ _

/-- What the run holds before `Q`'s commitment: a claim of π2's form, nothing pending on the channel. -/
def PreQ (y : QPre d) : Prop := PreOk y.1 ∧ ChanOk 0 y.2.2.2

set_option maxHeartbeats 4000000 in
theorem alwaysOk_preQ {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : AlwaysOk (preQ d program adversary) (PreQ d) := by
  unfold preQ
  refine alwaysOk_bind (alwaysOk_preW d program adversary) fun x hx ↦ ?_
  have hok : ChanOk 120 (chan0 x.2 (readsOf d x.1)) :=
    ⟨hx.2, by simp only [chan0, Chan.init]; have := readsOf_length hd hdd x.1; omega⟩
  refine alwaysOk_bind (alwaysOk_someOr _ _ (Membership.Soundness.always_true _ |>.mono fun _ _ _ _ ↦ trivial))
    fun wCom _ ↦ ?_
  exact alwaysOk_bind (alwaysOk_someOr _ _ (midWQ_cost wCom.commitment 120 _ hok).2) fun _ hr1 ↦
    alwaysOk_pure ⟨hx.1, hr1⟩

set_option maxHeartbeats 4000000 in
theorem alwaysE_midQ (y : QPre d) (c : LeanPcs.Commitment) :
    AlwaysE (midQ d y c) fun z ↦ ¬ z.stop = some .qProve := by
  unfold midQ
  exact alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦
    alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦ alwaysE_pure _ _

set_option maxHeartbeats 4000000 in
theorem always_restQ (y : QPre d) (c : QCom d y.1) (p : GQ d y × Vector E (qShapeOf (instOf d y.1).circuit).n)
    (o : Bytes) : Always (restQ d y c p o).run fun r ↦ ¬ (mergeE r).stop = some .qProve := by
  unfold restQ kF
  exact alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .qProve) (alwaysE_lift _ _) fun _ h ↦ by cases h

/-- `Q`'s game's calls before its commitment, past `preW`'s. -/
abbrev preQCalls : ℕ := commitMax + ((LeanPcs.VCalls.blocks (32 + (120 + 64)) + LeanPcs.VCalls.blocks 32) + 0)

/-- `Q`'s game's calls between its commitment and its point. -/
abbrev midQCalls : ℕ := tailCalls +
  (2 ^ 6 + (commitMax + (openMax + (openMax + 0))))

set_option maxHeartbeats 4000000 in
theorem preQ_cost (hp : Pi1Honest) {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (program : Spec.KeccakVm.Program)
    {adversary : Setup → Rpm.Comp CompletenessChoice} {Q : ℕ}
    (hQ : ∀ st, (adversary st).QueryCostAtMost Rpm.permutationCallCost Q) :
    CostE (preQ d program adversary)
      (commitMax + commitMax + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0) + preQCalls) := by
  unfold preQ
  refine costE_bind_always (preW_cost hp d hd hdd program hQ) (alwaysOk_preW d program adversary) fun x hx ↦ ?_
  have hok : ChanOk 120 (chan0 x.2 (readsOf d x.1)) :=
    ⟨hx.2, by simp only [chan0, Chan.init]; have := readsOf_length hd hdd x.1; omega⟩
  refine costE_bind (costE_someOr (commitW_cost (hd.facts d hdd x.1.1) _) _) fun wCom ↦ ?_
  exact costE_bind (costE_someOr (midWQ_cost wCom.commitment 120 _ hok).1 _) fun _ ↦ costE_pure _ 0

set_option maxHeartbeats 4000000 in
theorem midQ_cost {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (y : QPre d) (hy : PreQ d y)
    (c : LeanPcs.Commitment) : (midQ d y c).run.QueryCostAtMost Rpm.permutationCallCost midQCalls := by
  have hfold : (instOf d y.1).spec.fold = F := hd.fold d hdd y.1.1.pi1
  have hrow : (instOf d y.1).circuit.logRow = Pi2.Sound.foldLogRow F := hd.logRow d hdd y.1.1.pi1
  have hcl := (Pi2.Sound.publicInputOf_spec hy.1).1
  unfold midQ
  refine costE_bind (costE_someOr (tailQ_costF hfold hrow (wOf d y.1) _ _ _ _ c y.2.2.2 hy.2).1 _) fun _ ↦ ?_
  refine costE_bind (costE_someOr (verify_cost hd hdd y.1.1 hcl) _) fun _ ↦ ?_
  refine costE_bind (costE_someOr (commitS_cost (hd.facts d hdd y.1.1) _) _) fun _ ↦ ?_
  refine costE_bind (costE_someOr (proveW_cost (hd.facts d hdd y.1.1) _ _) _) fun _ ↦ ?_
  exact costE_bind (costE_someOr (proveS_cost (hd.facts d hdd y.1.1) _ _) _) fun _ ↦ costE_pure _ 0

set_option maxHeartbeats 4000000 in
/-- **`Q`'s opening is refused** with probability at most leanPCS's completeness bound. -/
theorem pr_qProve_le (hp : Pi1Honest) {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) (Q : ℕ) (hb : Budget adversary Q) :
    Rpm.Pr (Rpm.run (gameN d program adversary)) (fun o ↦ o.stop = some .qProve) ≤
      LeanPcs.completenessBound (Q + 2 ^ 34) := by
  have h1 : commitMax + commitMax + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0) + preQCalls + midQCalls <
      2 ^ 250 := by
    have := hb.2
    simp only [preQCalls, midQCalls, LeanPcs.VCalls.blocks, tailCalls, commitMax, openMax]
    omega
  have h2 : commitMax + commitMax + (Q + (2 ^ 32 + 0)) + (LeanPcs.VCalls.blocks 124 + 0) + preQCalls + midQCalls ≤
      Q + 2 ^ 34 := by
    simp only [preQCalls, midQCalls, LeanPcs.VCalls.blocks, tailCalls, commitMax, openMax]
    omega
  have key := openingGameD_le (Γ := GQ d) (fun y : QPre d ↦ qShapeOf (instOf d y.1).circuit)
    (preQ d program adversary) (fun y ↦ qWordsOf (instOf d y.1) (wOf d y.1) y.2.2.1.1 y.2.2.1.2) (midQ d)
    (fun y ↦ stopB d y.1 .commit) (fun y _ ↦ stopB d y.1 .qProve) (restQ d)
    (fun o ↦ o.stop = some .qProve) (PreQ d) (fun y _ ↦ (pi2Shapes_valid (hd.facts d hdd y.1.1)).2.1)
    (alwaysE_preQ d program adversary) (alwaysOk_preQ d hd hdd program adversary)
    (fun _ ↦ stopB_ne (by decide)) (alwaysE_midQ d) (always_restQ d) (preQ_cost d hp hd hdd program hb.1)
    (midQ_cost d hd hdd) h1
  rw [← expN_eq_Q] at key
  exact key.trans (completenessBound_mono h2)

end Q

/-! ## The three openings -/

/-- **π2's openings refused**: at most three times leanPCS's completeness bound, given `Pi1Honest` and `Deployed`,
with either fold. -/
theorem openNeedsF (hp : Pi1Honest) {F : Fold} (hd : Deployed F) : OpenNeedsF F := by
  intro d hdd program adversary Q hb
  have hw := pr_wProve_le d hp hd hdd program adversary Q hb
  have hs := pr_sProve_le d hp hd hdd program adversary Q hb
  have hq := pr_qProve_le d hp hd hdd program adversary Q hb
  have s1 := PcsUse.Pr_run_or_le (gameN d program adversary) (fun o ↦ o.stop = some .wProve)
    (fun o ↦ o.stop = some .sProve ∨ o.stop = some .qProve)
  have s2 := PcsUse.Pr_run_or_le (gameN d program adversary) (fun o ↦ o.stop = some .sProve)
    (fun o ↦ o.stop = some .qProve)
  beta_reduce at s1 s2
  unfold OpenEv
  linarith

/-- **π2's openings refused** at D8t. -/
theorem openNeeds (hp : Pi1Honest) (hd : Deployed .values) : OpenNeeds := openNeedsF hp hd

end Recursion.Complete

/-- info: 'Recursion.Complete.openNeedsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.openNeedsF

/-- info: 'Recursion.Complete.openNeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.openNeeds

end
