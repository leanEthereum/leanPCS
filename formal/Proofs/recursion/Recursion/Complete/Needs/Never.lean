module

public import Recursion.Complete.Needs.Bound
public import Recursion.Complete.Needs.Stages
public import Recursion.Complete.Accept
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import PcsUse.Chain
public import PcsUse.Honest
public import Pi1.Sound.End

/-!
# The stops that never happen

On the staged experiment, a choice in scope whose π1 run does not fail never stops at the setup, π1's prover, the
claim's form or a commitment, and a run with no stop makes π2's proof (**`neverNeeds`**, given `Deployed`): every
commitment is of a valid shape (π1's setup at the deployments' shapes, `pi1SetupShape_valid`; π2's from
`Pi2.Sound.Facts`), so it is made (`PcsUse.Honest.always_commit_some`); the channel's steps between them
(sends and challenges, the fold values) never fail (`NoFail`); π1's prover making no proof makes π1's run fail; a
choice in scope has π2's claim (`claimOf_facts`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Security.Recursion
open PcsUse (Always always_bind always_pure always_map)
open Membership.Completeness PcsUse.Honest (someOr mergeE PcsUse.Honest.AlwaysE alwaysE_bind alwaysE_lift alwaysE_pure alwaysE_throw
  alwaysE_lift_bind always_commit_some run_lift_bind)

/-! ## Staged runs -/

/-- **A step that always returns a value never stops.** -/
theorem alwaysE_someOr_never {ε α : Type} {x : Rpm.Comp (Option α)} (h : Always x fun o ↦ o.isSome) (e : ε)
    (P : ε → Prop) : AlwaysE (someOr x e) P := by
  unfold someOr
  refine alwaysE_lift_bind _ h fun o ho ↦ ?_
  rcases o with _ | c
  · cases ho
  · exact alwaysE_pure _ _

theorem alwaysE_someOr {ε α : Type} (x : Rpm.Comp (Option α)) {e : ε} {P : ε → Prop} (h : P e) :
    AlwaysE (someOr x e) P :=
  PcsUse.Honest.alwaysE_someOr x h

/-! ## The channel never fails -/

/-- **A channel computation that never fails**, from any state. -/
def NoFail {α : Type} (x : ChanM Rpm.Comp α) : Prop := ∀ s, Always (x.run s).run fun o ↦ o.isSome

theorem noFail_bind {α β : Type} {x : ChanM Rpm.Comp α} {f : α → ChanM Rpm.Comp β} (hx : NoFail x)
    (hf : ∀ a, NoFail (f a)) : NoFail (x >>= f) := fun s ↦ by
  rw [run_bind']
  refine always_bind (hx s) fun o ho ↦ ?_
  rcases o with _ | ⟨a, s'⟩
  · cases ho
  · exact hf a s'

theorem noFail_pure {α : Type} (a : α) : NoFail (pure a : ChanM Rpm.Comp α) := fun _ ↦ rfl

theorem noFail_send (b : Bytes) : NoFail (send (m := Rpm.Comp) b) := fun _ ↦ rfl

theorem noFail_liftChan {α : Type} (x : Rpm.Comp α) : NoFail (liftChan x) := fun s ↦ by
  rw [← bind_pure (liftChan x), run_liftChan_bind]
  exact always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ rfl

theorem noFail_sampleWith : NoFail (sampleWith (m := Rpm.Comp) Rpm.queryPermutation) := by
  unfold sampleWith
  exact noFail_bind (fun _ ↦ rfl) fun _ ↦ noFail_bind (noFail_liftChan _) fun _ ↦
    noFail_bind (fun _ ↦ rfl) fun _ ↦ noFail_pure _

theorem noFail_forIn {α β : Type} (f : α → β → ChanM Rpm.Comp (ForInStep β)) (hf : ∀ a b, NoFail (f a b)) :
    ∀ (l : List α) (b : β), NoFail (forIn l b f)
  | [], b => noFail_pure b
  | a :: l, b => by
    rw [List.forIn_cons]
    refine noFail_bind (hf a b) fun r ↦ ?_
    rcases r with b' | b'
    · exact noFail_pure b'
    · exact noFail_forIn f hf l b'

theorem noFail_midWQ (wc : LeanPcs.Commitment) : NoFail (midWQ Rpm.queryPermutation wc) :=
  noFail_bind (noFail_send _) fun _ ↦ noFail_bind noFail_sampleWith fun _ ↦
    noFail_bind noFail_sampleWith fun _ ↦ noFail_pure _

theorem noFail_tailQ (inst : Instance) (w : Array K) (claim reads : Bytes)
    (alpha gamma : E) (qc : LeanPcs.Commitment) :
    NoFail (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) := by
  unfold tailQ
  refine noFail_bind (noFail_send _) fun _ ↦ noFail_bind noFail_sampleWith fun _ ↦ ?_
  cases inst.spec.fold
  · unfold foldStage valuesStage
    exact noFail_bind (noFail_forIn _ (fun _ _ ↦ noFail_bind (noFail_send _) fun _ ↦ noFail_pure _) _ _)
      fun _ ↦ noFail_bind (noFail_send _) fun _ ↦ noFail_bind noFail_sampleWith fun _ ↦ noFail_pure _
  · unfold foldStage blockStage
    exact noFail_bind (noFail_forIn _ (fun _ _ ↦ noFail_bind (noFail_send _) fun _ ↦ noFail_pure _) _ _)
      fun _ ↦ noFail_bind noFail_sampleWith fun _ ↦
        noFail_bind (noFail_forIn _ (fun _ _ ↦ noFail_bind (noFail_send _) fun _ ↦ noFail_pure _) _ _)
          fun _ ↦ noFail_bind noFail_sampleWith fun _ ↦ noFail_pure _

/-! ## Valid shapes -/

/-- **π1's setup shapes at the deployments are valid.** -/
theorem pi1SetupShape_valid {F : Fold} : ∀ d ∈ deployments F, (Spec.Pi1.setupShape d.pi1Shape).Valid := by
  intro d hd
  simp only [deployments, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact Pi1.Sound.setupShape_valid _ (by simp [Security.Pi1.shapes, Spec.Recursion.reference])
  · exact Pi1.Sound.setupShape_valid _ (by simp [Security.Pi1.shapes, Spec.Recursion.bench8])

/-- **π2's shapes at a deployment's instance are valid** (`Pi2.Sound.Facts`: `16 ≤ log N ≤ 24`). -/
theorem pi2Shapes_valid {inst : Instance} (h : Pi2.Sound.Facts inst) :
    inst.circuit.witnessShape.Valid ∧ (qShapeOf inst.circuit).Valid ∧ inst.circuit.setupShape.Valid := by
  have h1 := h.logN_ge
  have h2 := h.logN_le
  refine ⟨shape_valid ?_ ?_, shape_valid ?_ ?_, shape_valid ?_ ?_⟩ <;>
    simp only [stackVars, minLogStack] <;> omega

/-- `Always` through a map, back. -/
theorem always_of_map {α β : Type} {f : α → β} {P : β → Prop} :
    ∀ {c : Rpm.Comp α}, Always (f <$> c) P → Always c fun a ↦ P (f a)
  | .pure _, h => h
  | .query _ k, h => fun r ↦ always_of_map (c := k r) (h r)

/-- **An honest commitment of a valid shape is made.** -/
theorem always_honestCommitment {shape : LeanPcs.Shape} (hv : shape.Valid) (w : Vector K (2 ^ shape.n)) :
    Always (Security.Frame.honestCommitment shape w) fun r ↦ r.1.isSome := by
  have h : Always (Prod.fst <$> Security.Frame.honestCommitment shape w) fun o ↦ o.isSome := by
    rw [Security.Frame.honestCommitment, PcsUse.fst_recorded]
    exact always_map ((always_commit_some hv w).mono fun o h ↦ by
      rcases o with _ | c
      · cases h
      · rfl)
  exact always_of_map h

theorem instanceAt_circuit (d : Spec.Recursion.Deployment) (st : Setup) :
    (instanceAt d st).circuit = circuitAt d st.pi1 := rfl

set_option maxHeartbeats 4000000 in
/-- **The setup always has commitments**, given `Deployed`. -/
theorem always_setup {F : Fold} (hd : Deployed F) {d : Spec.Recursion.Deployment} (hdd : d ∈ deployments F)
    (program : Spec.KeccakVm.Program) : Always (setup d program) fun o ↦ o.isSome := by
  unfold setup
  refine always_bind (P := fun r ↦ r.1.isSome) (always_honestCommitment (shape := Spec.Pi1.setupShape d.pi1Shape)
    (pi1SetupShape_valid d hdd) (Spec.Pi1.setupWords program d.pi1Shape)) fun r hr ↦ ?_
  match r, hr with
  | (some pi1, l1), _ =>
    have hv2 : (circuitAt d pi1).setupShape.Valid := (pi2Shapes_valid (hd.facts d hdd (Setup.mk pi1 default []))).2.2
    exact always_bind (P := fun r ↦ r.1.isSome) (always_honestCommitment (shape := (circuitAt d pi1).setupShape)
      hv2 (Spec.Pi2.setupWords (circuitAt d pi1))) fun r' hr' ↦ match r', hr' with
        | (some _, _), _ => rfl

/-! ## The event -/

/-- What a stop of π2's prover never is for a choice in scope whose π1 run does not fail: a stop of `NeverEv`. -/
theorem not_neverEv_stopB {d : Spec.Recursion.Deployment} {program : Spec.KeccakVm.Program} (b : B0) {s : Stop}
    (hs : s ≠ .setup ∧ s ≠ .pi1 ∧ s ≠ .scope ∧ s ≠ .commit) : ¬ NeverEv d program (stopB d b s) := by
  rintro ⟨-, -, h⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs
  simp only [stopB, stopOut, Option.some.injEq] at h
  rcases h with h | h | h | h | ⟨h, -⟩
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · cases h

/-- A run with no stop that made π2's proof is not in `NeverEv`. -/
theorem not_neverEv_made {d : Spec.Recursion.Deployment} {program : Spec.KeccakVm.Program} {o : NOut}
    (hs : o.stop = none) (hm : o.out.made = true) : ¬ NeverEv d program o := by
  rintro ⟨-, -, h⟩
  rw [hs] at h
  rcases h with h | h | h | h | ⟨-, h⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · rw [hm] at h
    cases h

/-- **Before π2's prover**, no stop of `NeverEv`. -/
theorem alwaysE_pre0 {F : Fold} (hd : Deployed F) {d : Spec.Recursion.Deployment} (hdd : d ∈ deployments F)
    (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice) :
    AlwaysE (pre0 d program adversary) fun o ↦ ¬ NeverEv d program o := by
  unfold pre0
  refine alwaysE_lift_bind _ (always_setup hd hdd program) fun s hs ↦ ?_
  rcases s with _ | st
  · cases hs
  · dsimp only
    refine alwaysE_bind (alwaysE_lift _ _) fun choice ↦ alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_
    rcases o with _ | pi1
    · exact alwaysE_throw fun ⟨_, h, _⟩ ↦ by cases h
    · dsimp only
      rcases hpi : Spec.Pi2.publicInputOf (claimOf choice).bytes with _ | publicInput
      · refine alwaysE_throw fun ⟨hv, _, _⟩ ↦ ?_
        have hv' : choice.Valid d program := hv
        obtain ⟨h1, -, -, h4, h5⟩ := hv'
        rw [(claimOf_facts h1 h4 h5).2.2.2.2] at hpi
        cases hpi
      · exact alwaysE_pure _ _

set_option maxHeartbeats 8000000 in
/-- **π2's prover and the frame check**: no stop of `NeverEv`, and a proof made with no stop. -/
theorem always_after0 {F : Fold} (hd : Deployed F) {d : Spec.Recursion.Deployment} (hdd : d ∈ deployments F)
    (program : Spec.KeccakVm.Program) (b : B0) :
    Always (after0 d b).run fun r ↦ ¬ NeverEv d program (mergeE r) := by
  have hf := hd.facts d hdd b.1
  obtain ⟨vW, vQ, vS⟩ := pi2Shapes_valid hf
  have nv : ∀ s : Stop, s ≠ .setup ∧ s ≠ .pi1 ∧ s ≠ .scope ∧ s ≠ .commit →
      ¬ NeverEv d program (stopB d b s) := fun s hs ↦ not_neverEv_stopB b hs
  let Q : NOut → Prop := fun o ↦ ¬ NeverEv d program o
  rw [after0_eq]
  refine alwaysN_bind (Q := Q) (alwaysE_lift _ _) fun seed ↦ ?_
  unfold kW
  refine alwaysN_bind (Q := Q) (alwaysE_someOr_never (always_commit_some vW _) _ _) fun wCom ↦ ?_
  unfold kM
  refine alwaysN_bind (Q := Q) (alwaysE_someOr_never (noFail_midWQ _ _) _ _) fun r1 ↦ ?_
  unfold kQ
  refine alwaysN_bind (Q := Q) (alwaysE_someOr_never (always_commit_some vQ _) _ _) fun qCom ↦ ?_
  unfold kT
  refine alwaysN_bind (Q := Q) (alwaysE_someOr_never (noFail_tailQ _ _ _ _ _ _ _ _) _ _) fun r2 ↦ ?_
  unfold kV
  refine alwaysN_bind (Q := Q) (alwaysE_someOr _ (nv .verify (by decide))) fun reduced ↦ ?_
  unfold kS
  refine alwaysN_bind (Q := Q) (alwaysE_someOr_never (always_commit_some vS _) _ _) fun sCom ↦ ?_
  unfold kPW
  refine alwaysN_bind (Q := Q) (alwaysE_someOr _ (nv .wProve (by decide))) fun pw ↦ ?_
  unfold kPS
  refine alwaysN_bind (Q := Q) (alwaysE_someOr _ (nv .sProve (by decide))) fun ps ↦ ?_
  unfold kPQ
  refine alwaysN_bind (Q := Q) (alwaysE_someOr _ (nv .qProve (by decide))) fun pq ↦ ?_
  unfold kF
  exact alwaysN_bind (Q := Q) (alwaysE_lift _ _) fun _ ↦ not_neverEv_made rfl rfl

/-- **The stops that never happen have probability zero**, given `Deployed`, with either fold. -/
theorem neverNeedsF {F : Fold} (hd : Deployed F) : NeverNeedsF F := by
  intro d hdd program adversary Q _
  refine le_antisymm ((PcsUse.Pr_run_le_of_always (P := fun o ↦ ¬ NeverEv d program o) (q := fun _ ↦ False)
    (always_map ?_)
    fun o h hn ↦ h hn).trans (le_of_eq (PcsUse.Pr_run_false _))) (PcsUse.Pr_run_nonneg _ _)
  exact alwaysN_bind (Q := fun o ↦ ¬ NeverEv d program o) (alwaysE_pre0 hd hdd program adversary) fun b ↦ always_after0 hd hdd program b

/-- **The stops that never happen have probability zero** at D8t. -/
theorem neverNeeds (hd : Deployed .values) : NeverNeeds := neverNeedsF hd

end Recursion.Complete

/-- info: 'Recursion.Complete.neverNeedsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.neverNeedsF

/-- info: 'Recursion.Complete.neverNeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.neverNeeds

end
