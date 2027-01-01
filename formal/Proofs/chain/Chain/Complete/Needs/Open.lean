module

public import Chain.Complete.Needs.Cost
public import PcsUse.Opening

/-!
# π2's openings refused

Each of π2's three openings is refused with probability at most leanPCS's completeness bound (`openNeeds`).
-/

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (bytecodeWords)
open Pi2.Complete.Alg (wWordsOf)
open Pi2.Sound (quotientShape)
open Security.Recursion
open PcsUse (Always always_bind always_pure always_map)
open PcsUse.Honest (someOr mergeE AlwaysE AlwaysOk CostE costE_bind costE_lift costE_pure costE_throw
  costE_mono costE_bind_always costE_someOr alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw alwaysE_bind
  alwaysE_lift alwaysE_pure alwaysE_throw)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono cost_bind_always)
open PcsUse.Opening (openingGame openingGame_le)

-- The programs' predicates, kept folded: elaborating against them would unfold the programs.
attribute [local irreducible] PcsUse.Always PcsUse.Honest.AlwaysE Rpm.Free.QueryCostAtMost

/-! ## Common pieces -/

/-- A step's value has what every `some` of the computation has. -/
theorem alwaysOk_someOr {α ε : Type} (x : Rpm.Comp (Option α)) (e : ε) {R : α → Prop}
    (h : Always x fun o ↦ ∀ a, o = some a → R a) : AlwaysOk (someOr x e) R := by
  unfold someOr
  refine alwaysOk_bind (alwaysOk_lift _ h) fun o ho ↦ ?_
  rcases o with _ | a
  · exact alwaysOk_throw _ _
  · exact alwaysOk_pure (ho a rfl)

/-- The staged steps that stop at another stop than the game's (`stopB_ne`), then the result: the game's stop never
happens (`alwaysE_bind`, `alwaysE_someOr'`). -/
local macro "other_stops" : tactic =>
  `(tactic| repeat' first
    | exact alwaysE_pure _ _
    | refine alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦ ?_)

end

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (bytecodeWords)
open Pi2.Complete.Alg (wWordsOf)
open Pi2.Sound (quotientShape)
open Security.Pi1
open Security.Recursion (Setup)
open PcsUse (Always always_bind always_pure always_map)
open PcsUse.Honest (someOr mergeE AlwaysE AlwaysOk CostE costE_bind costE_lift costE_pure costE_throw
  costE_mono costE_bind_always costE_someOr alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw alwaysE_bind
  alwaysE_lift alwaysE_pure alwaysE_throw)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono cost_bind_always)
open PcsUse.Opening (openingGame openingGame_le)

-- The programs' predicates, kept folded: elaborating against them would unfold the programs.
attribute [local irreducible] PcsUse.Always PcsUse.Honest.AlwaysE Rpm.Free.QueryCostAtMost

/-! ## Common pieces -/

/-- What the run holds after the label's hash. -/
abbrev B1 : Type := B0 × Bytes

/-- Before `W`'s commitment, the run before π2's prover, then the label's hash. -/
def preW (T : Target) (pre : ExceptT NOut Rpm.Comp B0) : ExceptT NOut Rpm.Comp B1 :=
  pre >>= fun b ↦ (liftM (seedOf T b) : ExceptT NOut Rpm.Comp Bytes) >>= fun seed ↦
    pure (b, seed)

/-- A stop of a step, one of `s`. -/
theorem alwaysE_someOr' {α : Type} (x : Rpm.Comp (Option α)) {e : NOut} {P : NOut → Prop} (h : P e) :
    AlwaysE (someOr x e) P :=
  PcsUse.Honest.alwaysE_someOr x h

/-- Before π2's prover, the stops are the setups', π1's and the claim's form's. -/
theorem alwaysE_pre0_stop (d : Deployment) (T : Target) (base : StockProver)
    (a : Setup → Rpm.Comp (Input × Execution)) :
    AlwaysE (pre0 d T base a) fun o ↦ o.stop = some .setup ∨ o.stop = some .pi1 ∨ o.stop = some .scope := by
  unfold pre0
  refine alwaysE_bind (alwaysE_lift _ _) fun s ↦ ?_
  match s with
  | none => exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_throw (Or.inl rfl)
  | some st =>
    refine alwaysE_bind (alwaysE_lift _ _) fun c ↦ ?_
    split
    · exact alwaysE_throw (Or.inr (Or.inl rfl))
    · split
      · exact alwaysE_throw (Or.inr (Or.inl rfl))
      · refine alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_
        match o with
        | none => exact alwaysE_throw (Or.inr (Or.inl rfl))
        | some proof =>
          refine alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun _ ↦ ?_
          split
          · exact alwaysE_throw (Or.inr (Or.inl rfl))
          · split
            · exact alwaysE_throw (Or.inr (Or.inr rfl))
            · exact alwaysE_pure _ _

theorem alwaysE_preW (T : Target) {pre : ExceptT NOut Rpm.Comp B0}
    (hstop : AlwaysE pre fun o ↦ o.stop = some .setup ∨ o.stop = some .pi1 ∨ o.stop = some .scope) {s : Stop}
    (hs : s ≠ .setup ∧ s ≠ .pi1 ∧ s ≠ .scope) : AlwaysE (preW T pre) fun o ↦ ¬ o.stop = some s := by
  unfold preW
  refine alwaysE_bind (hstop.mono fun o ho h ↦ ?_) fun _ ↦
    alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _
  rw [h] at ho
  rcases ho with h' | h' | h' <;> cases h' <;> simp_all

/-- What the run holds after the label's hash, a claim of π2's form and a 40-byte seed. -/
def PreW (x : B1) : Prop := PreOk x.1 ∧ x.2.length = 40

theorem alwaysOk_preW (T : Target) {pre : ExceptT NOut Rpm.Comp B0} (hok : AlwaysOk pre PreOk) :
    AlwaysOk (preW T pre) PreW := by
  unfold preW
  exact alwaysOk_bind hok fun b hb ↦
    alwaysOk_bind (alwaysOk_lift _ (Pi2.Sound.always_chainStateWith_length _)) fun _ hs ↦ alwaysOk_pure ⟨hb, hs⟩

/-- After `preW`, `W`'s channel holds a 40-byte state and π2's reads, at most 120 bytes pending. -/
theorem PreW.chanOk {T : Target} (hd : Deployed T) {x : B1} (hx : PreW x) : ChanOk 120 (chan0 x.2 (readsOf T x.1)) :=
  ⟨hx.2, by simp only [chan0, Chan.init]; have := readsOf_length hd x.1; omega⟩

/-- Before `W`'s commitment, at most `2^31 + Q + 2^34 + 1` calls. -/
theorem preW_cost (T : Target) {pre : ExceptT NOut Rpm.Comp B0} {Q : ℕ}
    (hcost : CostE pre (commitMax + commitMax + (Q + (2 ^ 34 + 0)))) (hok : AlwaysOk pre PreOk) :
    CostE (preW T pre) (commitMax + commitMax + (Q + (2 ^ 34 + 0)) + (LeanPcs.Sound.Calls.blocks 132 + 0)) := by
  unfold preW
  exact costE_bind_always hcost hok fun b hb ↦ costE_bind (costE_lift (seed_cost hb)) fun _ ↦ costE_pure _ _

/-- A stop of π2's prover is not one of `s` unless it is. -/
theorem stopB_ne {T : Target} {b : B0} {s s' : Stop} (h : s ≠ s') : ¬ (stopB T b s).stop = some s' :=
  fun e ↦ h (Option.some.inj e)

/-- The staged steps that stop at another stop than the game's (`stopB_ne`), then the result. The game's stop never
happens (`alwaysE_bind`, `alwaysE_someOr'`). -/
local macro "other_stops" : tactic =>
  `(tactic| repeat' first
    | exact alwaysE_pure _ _
    | refine alwaysE_bind (alwaysE_someOr' _ (stopB_ne (by decide))) fun _ ↦ ?_)

/-! ## `W`'s opening -/

section W

variable (T : Target)

/-- What `W`'s game carries from its commitment to its point. -/
abbrev GW (x : B1) : Type := QCom T x.1 × (Unit × Chan) × Reduced × SCom T x.1

/-- The run between `W`'s commitment and its point. -/
def midW (x : B1) (wc : Spec.LeanPcs.Commitment) :
    ExceptT NOut Rpm.Comp (GW T x × Vector E (instOf T x.1).circuit.witnessShape.n) := do
  let r1 ← someOr ((midWQ Rpm.queryPermutation wc).run (chan0 x.2 (readsOf T x.1))).run (stopB T x.1 .commit)
  let qCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (quotientShape (instOf T x.1).circuit)
    (qWordsOf (instOf T x.1) (wOf T x.1) r1.1.1 r1.1.2)) (stopB T x.1 .commit)
  let r2 ← someOr ((tailQ Rpm.queryPermutation (instOf T x.1) (wOf T x.1) x.1.claim.bytes (readsOf T x.1)
    r1.1.1 r1.1.2 qCom.commitment).run r1.2).run
    (stopB T x.1 .commit)
  let reduced ← someOr ((instOf T x.1).verifyWith Rpm.queryPermutation x.1.claim.bytes r2.2.data)
    (stopB T x.1 .verify)
  let sCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (instOf T x.1).circuit.setupShape
    (setupWords (instOf T x.1).circuit)) (stopB T x.1 .commit)
  pure ((qCom, r2, reduced, sCom), Membership.toPoint _ reduced.witness.1)

/-- The run after `W`'s opening. -/
def restW (x : B1) (_ : WCom T x.1) (p : GW T x × Vector E (instOf T x.1).circuit.witnessShape.n) (pw : Bytes) :
    ExceptT NOut Rpm.Comp NOut :=
  kPS T x.1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 pw

/-- The staged experiment is `W`'s opening game. -/
theorem expN_eq_W (pre : ExceptT NOut Rpm.Comp B0) :
    expN T pre = openingGame (Γ := GW T) (fun x ↦ (instOf T x.1).circuit.witnessShape)
      (preW T pre)
      (fun x ↦ stackOf (instOf T x.1).circuit.witnessShape.n (wWordsOf (instOf T x.1).circuit (wOf T x.1)))
      (midW T) (fun x ↦ stopB T x.1 .commit) (fun x _ ↦ stopB T x.1 .wProve) (restW T) := by
  unfold expN openingGame preW
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b ↦ ?_
  rw [after0_eq]
  refine bind_congr fun seed ↦ ?_
  unfold kW kM kQ kT kV kS kPW midW restW
  simp only [bind_assoc, pure_bind]

theorem alwaysE_midW (x : B1) (c : Spec.LeanPcs.Commitment) :
    AlwaysE (midW T x c) fun z ↦ ¬ z.stop = some .wProve := by
  unfold midW
  other_stops

theorem always_restW (x : B1) (c : WCom T x.1) (p : GW T x × Vector E (instOf T x.1).circuit.witnessShape.n)
    (o : Bytes) : Always (restW T x c p o).run fun r ↦ ¬ (mergeE r).stop = some .wProve := by
  unfold restW kPS
  refine alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .wProve) (alwaysE_someOr' _ (stopB_ne (by decide)))
    fun _ ↦ ?_
  unfold kPQ
  refine alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .wProve) (alwaysE_someOr' _ (stopB_ne (by decide)))
    fun _ ↦ ?_
  unfold kF
  exact alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .wProve) (alwaysE_lift _ _) fun _ ↦ always_pure fun h ↦ by cases h

/-- `W`'s game's calls between its commitment and its point. -/
abbrev midWCalls : ℕ := LeanPcs.Sound.Calls.blocks (40 + (120 + 40)) +
  (commitMax + (tailCalls + (2 ^ 6 + (commitMax + 0))))

theorem midW_cost (hd : Deployed T) (x : B1) (hx : PreW x)
    (c : Spec.LeanPcs.Commitment) :
    (midW T x c).run.QueryCostAtMost Rpm.permutationCallCost midWCalls := by
  have hok := PreW.chanOk hd hx
  have hfold : (instOf T x.1).spec.fold = T.fold := hd.fold x.1.setup.fixed
  have hrow : (instOf T x.1).circuit.logRow = Pi2.Sound.foldLogRow T.fold := hd.logRow x.1.setup.fixed
  have hcl := (Pi2.Sound.publicInputOf_spec hx.1).1
  unfold midW
  refine costE_bind_always (costE_someOr (midWQ_cost c 120 _ hok).1 _)
    (alwaysOk_someOr _ _ (midWQ_cost c 120 _ hok).2) fun r1 hr1 ↦ ?_
  refine costE_bind (costE_someOr (commitQ_cost (hd.facts x.1.setup) _) _) fun qCom ↦ ?_
  refine costE_bind (costE_someOr (tailQ_costF hfold hrow (wOf T x.1) _ _ _ _ qCom.commitment r1.2 hr1).1 _)
    fun _ ↦ ?_
  refine costE_bind (costE_someOr (verify_cost hd x.1.setup hcl) _) fun _ ↦ ?_
  exact costE_bind (costE_someOr (commitS_cost (hd.facts x.1.setup) _) _) fun _ ↦ costE_pure _ 0

/-- `W`'s opening is refused with probability at most leanPCS's completeness bound. -/
theorem pr_wProve_le (hd : Deployed T) (pre : ExceptT NOut Rpm.Comp B0) (Q : ℕ)
    (hpre : PreFacts T pre Q) :
    Rpm.Pr (Rpm.run (gameN T pre)) (fun o ↦ o.stop = some .wProve) ≤
      Security.LeanPcs.completenessBound (Q + 2 ^ 35) := by
  have h1 : commitMax + commitMax + (Q + (2 ^ 34 + 0)) + (LeanPcs.Sound.Calls.blocks 132 + 0) + midWCalls < 2 ^ 250 :=
    by
    have := hpre.small
    simp only [midWCalls, LeanPcs.Sound.Calls.blocks, tailCalls, commitMax]
    omega
  have h2 : commitMax + commitMax + (Q + (2 ^ 34 + 0)) + (LeanPcs.Sound.Calls.blocks 132 + 0) + midWCalls ≤ Q + 2 ^
    35 := by
    simp only [midWCalls, LeanPcs.Sound.Calls.blocks, tailCalls, commitMax]
    omega
  have key := openingGame_le (Γ := GW T) (fun x ↦ (instOf T x.1).circuit.witnessShape) (preW T pre)
    (fun x ↦ stackOf (instOf T x.1).circuit.witnessShape.n (wWordsOf (instOf T x.1).circuit (wOf T x.1)))
    (midW T) (fun x ↦ stopB T x.1 .commit) (fun x _ ↦ stopB T x.1 .wProve) (restW T)
    (fun o ↦ o.stop = some .wProve) PreW (fun x _ ↦ (pi2Shapes_valid (hd.facts x.1.setup)).1)
    (alwaysE_preW T hpre.stop ⟨by decide, by decide, by decide⟩) (alwaysOk_preW T hpre.ok)
    (fun _ ↦ stopB_ne (by decide)) (alwaysE_midW T) (always_restW T) (preW_cost T hpre.cost hpre.ok)
    (midW_cost T hd) h1
  rw [← expN_eq_W] at key
  exact key.trans (PcsUse.completenessBound_mono h2)

end W

/-! ## The setup's opening -/

section S

variable (T : Target)

/-- What the run holds before the setup's commitment. It holds the run before π2's prover, `W`'s and `Q`'s tables,
the channel and the reduction. -/
abbrev SPre : Type := (b : B0) × WCom T b × QCom T b × (Unit × Chan) × Reduced

/-- The run before the setup's commitment. It covers `W`'s, `α, γ`, `Q`'s, `t` and the fold, and the verifier. -/
def preS (pre : ExceptT NOut Rpm.Comp B0) :
    ExceptT NOut Rpm.Comp (SPre T) := do
  let x ← preW T pre
  let wCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (instOf T x.1).circuit.witnessShape
    (stackOf (instOf T x.1).circuit.witnessShape.n (wWordsOf (instOf T x.1).circuit (wOf T x.1))))
    (stopB T x.1 .commit)
  let r1 ← someOr ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 x.2 (readsOf T x.1))).run
    (stopB T x.1 .commit)
  let qCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (quotientShape (instOf T x.1).circuit)
    (qWordsOf (instOf T x.1) (wOf T x.1) r1.1.1 r1.1.2)) (stopB T x.1 .commit)
  let r2 ← someOr ((tailQ Rpm.queryPermutation (instOf T x.1) (wOf T x.1) x.1.claim.bytes (readsOf T x.1)
    r1.1.1 r1.1.2 qCom.commitment).run r1.2).run
    (stopB T x.1 .commit)
  let reduced ← someOr ((instOf T x.1).verifyWith Rpm.queryPermutation x.1.claim.bytes r2.2.data)
    (stopB T x.1 .verify)
  pure ⟨x.1, wCom, qCom, r2, reduced⟩

/-- The run between the setup's commitment and its point. It covers `W`'s opening. -/
def midS (y : SPre T) (_ : Spec.LeanPcs.Commitment) :
    ExceptT NOut Rpm.Comp (Bytes × Vector E (instOf T y.1).circuit.setupShape.n) := do
  let pw ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation y.2.1 (Membership.toPoint _ y.2.2.2.2.witness.1))
    (stopB T y.1 .wProve)
  pure (pw, Membership.toPoint _ y.2.2.2.2.setup.1)

/-- The run after the setup's opening. -/
def restS (y : SPre T) (_ : SCom T y.1) (p : Bytes × Vector E (instOf T y.1).circuit.setupShape.n) (ps : Bytes) :
    ExceptT NOut Rpm.Comp NOut :=
  kPQ T y.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 p.1 ps

/-- The staged experiment is the setup's opening game. -/
theorem expN_eq_S (pre : ExceptT NOut Rpm.Comp B0) :
    expN T pre = openingGame (Γ := fun _ ↦ Bytes) (fun y : SPre T ↦ (instOf T y.1).circuit.setupShape)
      (preS T pre) (fun y ↦ setupWords (instOf T y.1).circuit) (midS T)
      (fun y ↦ stopB T y.1 .commit) (fun y _ ↦ stopB T y.1 .sProve) (restS T) := by
  unfold expN openingGame preS preW
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b ↦ ?_
  rw [after0_eq]
  refine bind_congr fun seed ↦ ?_
  unfold kW kM kQ kT kV kS kPW kPS midS restS
  simp only [bind_assoc, pure_bind]

theorem alwaysE_preS {pre : ExceptT NOut Rpm.Comp B0}
    (hstop : AlwaysE pre fun o ↦ o.stop = some .setup ∨ o.stop = some .pi1 ∨ o.stop = some .scope) :
    AlwaysE (preS T pre) fun z ↦ ¬ z.stop = some .sProve := by
  unfold preS
  refine alwaysE_bind (alwaysE_preW T hstop ⟨by decide, by decide, by decide⟩) fun _ ↦ ?_
  other_stops

theorem alwaysE_midS (y : SPre T) (c : Spec.LeanPcs.Commitment) :
    AlwaysE (midS T y c) fun z ↦ ¬ z.stop = some .sProve := by
  unfold midS
  other_stops

theorem always_restS (y : SPre T) (c : SCom T y.1) (p : Bytes × Vector E (instOf T y.1).circuit.setupShape.n)
    (o : Bytes) : Always (restS T y c p o).run fun r ↦ ¬ (mergeE r).stop = some .sProve := by
  unfold restS kPQ
  refine alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .sProve) (alwaysE_someOr' _ (stopB_ne (by decide)))
    fun _ ↦ ?_
  unfold kF
  exact alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .sProve) (alwaysE_lift _ _) fun _ ↦ always_pure fun h ↦ by cases h

/-- The setup's game's calls before its commitment, past `preW`'s. -/
abbrev preSCalls : ℕ := commitMax + (LeanPcs.Sound.Calls.blocks (40 + (120 + 40)) +
  (commitMax + (tailCalls + (2 ^ 6 + 0))))

theorem preS_cost (hd : Deployed T) {pre : ExceptT NOut Rpm.Comp B0} {Q : ℕ}
    (hcost : CostE pre (commitMax + commitMax + (Q + (2 ^ 34 + 0)))) (hok : AlwaysOk pre PreOk) :
    CostE (preS T pre)
      (commitMax + commitMax + (Q + (2 ^ 34 + 0)) + (LeanPcs.Sound.Calls.blocks 132 + 0) + preSCalls) := by
  unfold preS
  refine costE_bind_always (preW_cost T hcost hok) (alwaysOk_preW T hok) fun x hx ↦ ?_
  have hok := PreW.chanOk hd hx
  have hfold : (instOf T x.1).spec.fold = T.fold := hd.fold x.1.setup.fixed
  have hrow : (instOf T x.1).circuit.logRow = Pi2.Sound.foldLogRow T.fold := hd.logRow x.1.setup.fixed
  have hcl := (Pi2.Sound.publicInputOf_spec hx.1).1
  refine costE_bind (costE_someOr (commitW_cost (hd.facts x.1.setup) _) _) fun wCom ↦ ?_
  refine costE_bind_always (costE_someOr (midWQ_cost wCom.commitment 120 _ hok).1 _)
    (alwaysOk_someOr _ _ (midWQ_cost wCom.commitment 120 _ hok).2) fun r1 hr1 ↦ ?_
  refine costE_bind (costE_someOr (commitQ_cost (hd.facts x.1.setup) _) _) fun qCom ↦ ?_
  refine costE_bind (costE_someOr (tailQ_costF hfold hrow (wOf T x.1) _ _ _ _ qCom.commitment r1.2 hr1).1 _)
    fun _ ↦ ?_
  exact costE_bind (costE_someOr (verify_cost hd x.1.setup hcl) _) fun _ ↦ costE_pure _ 0

theorem midS_cost (hd : Deployed T) (y : SPre T) (c : Spec.LeanPcs.Commitment) :
    (midS T y c).run.QueryCostAtMost Rpm.permutationCallCost (openMax + 0) := by
  unfold midS
  exact costE_bind (costE_someOr (proveW_cost (hd.facts y.1.setup) _ _) _) fun _ ↦ costE_pure _ 0

/-- The setup's opening is refused with probability at most leanPCS's completeness bound. -/
theorem pr_sProve_le (hd : Deployed T) (pre : ExceptT NOut Rpm.Comp B0) (Q : ℕ)
    (hpre : PreFacts T pre Q) :
    Rpm.Pr (Rpm.run (gameN T pre)) (fun o ↦ o.stop = some .sProve) ≤
      Security.LeanPcs.completenessBound (Q + 2 ^ 35) := by
  have h1 : commitMax + commitMax + (Q + (2 ^ 34 + 0)) + (LeanPcs.Sound.Calls.blocks 132 + 0) + preSCalls + (openMax +
    0) <
      2 ^ 250 := by
    have := hpre.small
    simp only [preSCalls, LeanPcs.Sound.Calls.blocks, tailCalls, commitMax, openMax]
    omega
  have h2 : commitMax + commitMax + (Q + (2 ^ 34 + 0)) + (LeanPcs.Sound.Calls.blocks 132 + 0) + preSCalls + (openMax +
    0) ≤
      Q + 2 ^ 35 := by
    simp only [preSCalls, LeanPcs.Sound.Calls.blocks, tailCalls, commitMax, openMax]
    omega
  have key := openingGame_le (Γ := fun _ ↦ Bytes) (fun y : SPre T ↦ (instOf T y.1).circuit.setupShape)
    (preS T pre) (fun y ↦ setupWords (instOf T y.1).circuit) (midS T)
    (fun y ↦ stopB T y.1 .commit) (fun y _ ↦ stopB T y.1 .sProve) (restS T)
    (fun o ↦ o.stop = some .sProve) (fun _ ↦ True) (fun y _ ↦ (pi2Shapes_valid (hd.facts y.1.setup)).2.2)
    (alwaysE_preS T hpre.stop) ((PcsUse.Chain.always_true _).mono fun _ _ _ _ ↦ trivial)
    (fun _ ↦ stopB_ne (by decide)) (alwaysE_midS T) (always_restS T) (preS_cost T hd hpre.cost hpre.ok)
    (fun y _ c ↦ midS_cost T hd y c) h1
  rw [← expN_eq_S] at key
  exact key.trans (PcsUse.completenessBound_mono h2)

end S

/-! ## `Q`'s opening -/

section Q

variable (T : Target)

/-- What the run holds before `Q`'s commitment. It holds the run before π2's prover, `W`'s table, `α, γ` and the
channel. -/
abbrev QPre : Type := (b : B0) × WCom T b × ((E × E) × Chan)

/-- The run before `Q`'s commitment. It covers `W`'s and `α, γ`. -/
def preQ (pre : ExceptT NOut Rpm.Comp B0) :
    ExceptT NOut Rpm.Comp (QPre T) := do
  let x ← preW T pre
  let wCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (instOf T x.1).circuit.witnessShape
    (stackOf (instOf T x.1).circuit.witnessShape.n (wWordsOf (instOf T x.1).circuit (wOf T x.1))))
    (stopB T x.1 .commit)
  let r1 ← someOr ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 x.2 (readsOf T x.1))).run
    (stopB T x.1 .commit)
  pure ⟨x.1, wCom, r1⟩

/-- What `Q`'s game carries from its commitment to its point. -/
abbrev GQ (_ : QPre T) : Type := (Unit × Chan) × Reduced × Bytes × Bytes

/-- The run between `Q`'s commitment and its point. It covers `t` and the fold, the verifier, the setup's
commitment, and `W`'s and the setup's openings. -/
def midQ (y : QPre T) (qc : Spec.LeanPcs.Commitment) :
    ExceptT NOut Rpm.Comp (GQ T y × Vector E (quotientShape (instOf T y.1).circuit).n) := do
  let r2 ← someOr ((tailQ Rpm.queryPermutation (instOf T y.1) (wOf T y.1) y.1.claim.bytes (readsOf T y.1)
    y.2.2.1.1 y.2.2.1.2 qc).run y.2.2.2).run (stopB T y.1 .commit)
  let reduced ← someOr ((instOf T y.1).verifyWith Rpm.queryPermutation y.1.claim.bytes r2.2.data)
    (stopB T y.1 .verify)
  let sCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (instOf T y.1).circuit.setupShape
    (setupWords (instOf T y.1).circuit)) (stopB T y.1 .commit)
  let pw ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation y.2.1 (Membership.toPoint _ reduced.witness.1))
    (stopB T y.1 .wProve)
  let ps ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation sCom (Membership.toPoint _ reduced.setup.1))
    (stopB T y.1 .sProve)
  pure ((r2, reduced, pw, ps), Membership.toPoint _ reduced.quotient.1)

/-- The run after `Q`'s opening. -/
def restQ (y : QPre T) (_ : QCom T y.1) (p : GQ T y × Vector E (quotientShape (instOf T y.1).circuit).n) (pq : Bytes) :
    ExceptT NOut Rpm.Comp NOut :=
  kF T y.1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 pq

/-- The staged experiment is `Q`'s opening game. -/
theorem expN_eq_Q (pre : ExceptT NOut Rpm.Comp B0) :
    expN T pre = openingGame (Γ := GQ T) (fun y : QPre T ↦ quotientShape (instOf T y.1).circuit)
      (preQ T pre) (fun y ↦ qWordsOf (instOf T y.1) (wOf T y.1) y.2.2.1.1 y.2.2.1.2) (midQ T)
      (fun y ↦ stopB T y.1 .commit) (fun y _ ↦ stopB T y.1 .qProve) (restQ T) := by
  unfold expN openingGame preQ preW
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b ↦ ?_
  rw [after0_eq]
  refine bind_congr fun seed ↦ ?_
  unfold kW kM kQ kT kV kS kPW kPS kPQ midQ restQ
  simp only [bind_assoc, pure_bind]

theorem alwaysE_preQ {pre : ExceptT NOut Rpm.Comp B0}
    (hstop : AlwaysE pre fun o ↦ o.stop = some .setup ∨ o.stop = some .pi1 ∨ o.stop = some .scope) :
    AlwaysE (preQ T pre) fun z ↦ ¬ z.stop = some .qProve := by
  unfold preQ
  refine alwaysE_bind (alwaysE_preW T hstop ⟨by decide, by decide, by decide⟩) fun _ ↦ ?_
  other_stops

/-- What the run holds before `Q`'s commitment. The claim has π2's form and nothing is pending on the channel. -/
def PreQ (y : QPre T) : Prop := PreOk y.1 ∧ ChanOk 0 y.2.2.2

theorem alwaysOk_preQ (hd : Deployed T) {pre : ExceptT NOut Rpm.Comp B0} (hok : AlwaysOk pre PreOk) :
    AlwaysOk (preQ T pre) (PreQ T) := by
  unfold preQ
  refine alwaysOk_bind (alwaysOk_preW T hok) fun x hx ↦ ?_
  have hok := PreW.chanOk hd hx
  refine alwaysOk_bind (alwaysOk_someOr _ _ (PcsUse.Chain.always_true _ |>.mono fun _ _ _ _ ↦ trivial))
    fun wCom _ ↦ ?_
  exact alwaysOk_bind (alwaysOk_someOr _ _ (midWQ_cost wCom.commitment 120 _ hok).2) fun _ hr1 ↦
    alwaysOk_pure ⟨hx.1, hr1⟩

theorem alwaysE_midQ (y : QPre T) (c : Spec.LeanPcs.Commitment) :
    AlwaysE (midQ T y c) fun z ↦ ¬ z.stop = some .qProve := by
  unfold midQ
  other_stops

theorem always_restQ (y : QPre T) (c : QCom T y.1) (p : GQ T y × Vector E (quotientShape (instOf T y.1).circuit).n)
    (o : Bytes) : Always (restQ T y c p o).run fun r ↦ ¬ (mergeE r).stop = some .qProve := by
  unfold restQ kF
  exact alwaysN_bind (Q := fun z ↦ ¬ z.stop = some .qProve) (alwaysE_lift _ _) fun _ ↦ always_pure fun h ↦ by cases h

/-- `Q`'s game's calls before its commitment, past `preW`'s. -/
abbrev preQCalls : ℕ := commitMax + (LeanPcs.Sound.Calls.blocks (40 + (120 + 40)) + 0)

/-- `Q`'s game's calls between its commitment and its point. -/
abbrev midQCalls : ℕ := tailCalls +
  (2 ^ 6 + (commitMax + (openMax + (openMax + 0))))

theorem preQ_cost (hd : Deployed T) {pre : ExceptT NOut Rpm.Comp B0} {Q : ℕ}
    (hcost : CostE pre (commitMax + commitMax + (Q + (2 ^ 34 + 0)))) (hok : AlwaysOk pre PreOk) :
    CostE (preQ T pre)
      (commitMax + commitMax + (Q + (2 ^ 34 + 0)) + (LeanPcs.Sound.Calls.blocks 132 + 0) + preQCalls) := by
  unfold preQ
  refine costE_bind_always (preW_cost T hcost hok) (alwaysOk_preW T hok) fun x hx ↦ ?_
  have hok := PreW.chanOk hd hx
  refine costE_bind (costE_someOr (commitW_cost (hd.facts x.1.setup) _) _) fun wCom ↦ ?_
  exact costE_bind (costE_someOr (midWQ_cost wCom.commitment 120 _ hok).1 _) fun _ ↦ costE_pure _ 0

theorem midQ_cost (hd : Deployed T) (y : QPre T) (hy : PreQ T y)
    (c : Spec.LeanPcs.Commitment) : (midQ T y c).run.QueryCostAtMost Rpm.permutationCallCost midQCalls := by
  have hfold : (instOf T y.1).spec.fold = T.fold := hd.fold y.1.setup.fixed
  have hrow : (instOf T y.1).circuit.logRow = Pi2.Sound.foldLogRow T.fold := hd.logRow y.1.setup.fixed
  have hcl := (Pi2.Sound.publicInputOf_spec hy.1).1
  unfold midQ
  refine costE_bind (costE_someOr (tailQ_costF hfold hrow (wOf T y.1) _ _ _ _ c y.2.2.2 hy.2).1 _) fun _ ↦ ?_
  refine costE_bind (costE_someOr (verify_cost hd y.1.setup hcl) _) fun _ ↦ ?_
  refine costE_bind (costE_someOr (commitS_cost (hd.facts y.1.setup) _) _) fun _ ↦ ?_
  refine costE_bind (costE_someOr (proveW_cost (hd.facts y.1.setup) _ _) _) fun _ ↦ ?_
  exact costE_bind (costE_someOr (proveS_cost (hd.facts y.1.setup) _ _) _) fun _ ↦ costE_pure _ 0

/-- `Q`'s opening is refused with probability at most leanPCS's completeness bound. -/
theorem pr_qProve_le (hd : Deployed T) (pre : ExceptT NOut Rpm.Comp B0) (Q : ℕ)
    (hpre : PreFacts T pre Q) :
    Rpm.Pr (Rpm.run (gameN T pre)) (fun o ↦ o.stop = some .qProve) ≤
      Security.LeanPcs.completenessBound (Q + 2 ^ 35) := by
  have h1 : commitMax + commitMax + (Q + (2 ^ 34 + 0)) + (LeanPcs.Sound.Calls.blocks 132 + 0) + preQCalls + midQCalls <
      2 ^ 250 := by
    have := hpre.small
    simp only [preQCalls, midQCalls, LeanPcs.Sound.Calls.blocks, tailCalls, commitMax, openMax]
    omega
  have h2 : commitMax + commitMax + (Q + (2 ^ 34 + 0)) + (LeanPcs.Sound.Calls.blocks 132 + 0) + preQCalls + midQCalls ≤
      Q + 2 ^ 35 := by
    simp only [preQCalls, midQCalls, LeanPcs.Sound.Calls.blocks, tailCalls, commitMax, openMax]
    omega
  have key := openingGame_le (Γ := GQ T) (fun y : QPre T ↦ quotientShape (instOf T y.1).circuit)
    (preQ T pre) (fun y ↦ qWordsOf (instOf T y.1) (wOf T y.1) y.2.2.1.1 y.2.2.1.2) (midQ T)
    (fun y ↦ stopB T y.1 .commit) (fun y _ ↦ stopB T y.1 .qProve) (restQ T)
    (fun o ↦ o.stop = some .qProve) (PreQ T) (fun y _ ↦ (pi2Shapes_valid (hd.facts y.1.setup)).2.1)
    (alwaysE_preQ T hpre.stop) (alwaysOk_preQ T hd hpre.ok)
    (fun _ ↦ stopB_ne (by decide)) (alwaysE_midQ T) (always_restQ T) (preQ_cost T hd hpre.cost hpre.ok)
    (midQ_cost T hd) h1
  rw [← expN_eq_Q] at key
  exact key.trans (PcsUse.completenessBound_mono h2)

end Q

/-! ## The three openings -/

/-- π2's openings refused, at most three times leanPCS's completeness bound, given `Deployed`. -/
theorem openNeeds {T : Target} (hd : Deployed T) : OpenNeeds T := by
  intro pre Q hpre
  have hw := pr_wProve_le T hd pre Q hpre
  have hs := pr_sProve_le T hd pre Q hpre
  have hq := pr_qProve_le T hd pre Q hpre
  have s1 := PcsUse.Pr_run_or_le (gameN T pre) (fun o ↦ o.stop = some .wProve)
    (fun o ↦ o.stop = some .sProve ∨ o.stop = some .qProve)
  have s2 := PcsUse.Pr_run_or_le (gameN T pre) (fun o ↦ o.stop = some .sProve)
    (fun o ↦ o.stop = some .qProve)
  beta_reduce at s1 s2
  unfold OpenEv
  linarith

end Chain.Complete

end
