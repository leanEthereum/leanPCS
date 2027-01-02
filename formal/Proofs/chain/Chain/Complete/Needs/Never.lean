module

public import Chain.Complete.Needs.Bound
public import Chain.Complete.Needs.Stages
public import Chain.Complete.End
public import Chain.Complete.Accept
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import PcsUse.Chain
public import PcsUse.Honest
import Base.Facts
public import Chain.Complete.Needs.Stream

/-!
# The stops that never happen

The channel's steps never fail (`NoFail`: `noFail_midWQ`, `noFail_tailQ`), and an honest commitment of a valid shape is
always made (`always_honestCommitment`). A frame failure never stops before π2's prover makes its proof (`neverNeeds`).
-/

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open Pi2.Sound (quotientShape)
open Security.Recursion
open PcsUse (Always always_bind always_pure always_map)
open PcsUse.Honest (someOr mergeE AlwaysE alwaysE_bind alwaysE_lift alwaysE_pure alwaysE_throw
  alwaysE_lift_bind always_commit_some)
open Spec.LeanPcs (ValidSize)

-- The programs' predicates, kept folded: elaborating against them would unfold the programs.
attribute [local irreducible] PcsUse.Always PcsUse.Honest.AlwaysE Rpm.Free.QueryCostAtMost

/-! ## Staged runs -/

/-- **A step that always returns a value never stops.** -/
theorem alwaysE_someOr_never {ε α : Type} {x : Rpm.Comp (Option α)} (h : Always x fun o ↦ o.isSome) (e : ε)
    (P : ε → Prop) : AlwaysE (someOr x e) P := by
  unfold someOr
  refine alwaysE_lift_bind _ h fun o ho ↦ ?_
  rcases o with _ | c
  · cases ho
  · exact alwaysE_pure _ _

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

theorem noFail_pure {α : Type} (a : α) : NoFail (pure a : ChanM Rpm.Comp α) := fun _ ↦ always_pure rfl

theorem noFail_send (b : Bytes) : NoFail (send (m := Rpm.Comp) b) := fun _ ↦ always_pure rfl

theorem noFail_liftChan {α : Type} (x : Rpm.Comp α) : NoFail (liftChan x) := fun s ↦ by
  rw [← bind_pure (liftChan x), run_liftChan_bind]
  exact always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ always_pure rfl

theorem noFail_sampleWith : NoFail (sampleWith (m := Rpm.Comp) Rpm.queryPermutation) := by
  unfold sampleWith
  exact noFail_bind (fun _ ↦ always_pure rfl) fun _ ↦ noFail_bind (noFail_liftChan _) fun _ ↦
    noFail_bind (fun _ ↦ always_pure rfl) fun _ ↦ noFail_pure _

theorem noFail_samplePairWith : NoFail (samplePairWith (m := Rpm.Comp) Rpm.queryPermutation) := by
  unfold samplePairWith
  exact noFail_bind (fun _ ↦ always_pure rfl) fun _ ↦ noFail_bind (noFail_liftChan _) fun _ ↦
    noFail_bind (fun _ ↦ always_pure rfl) fun _ ↦ noFail_pure _

theorem noFail_forIn {α β : Type} (f : α → β → ChanM Rpm.Comp (ForInStep β)) (hf : ∀ a b, NoFail (f a b)) :
    ∀ (l : List α) (b : β), NoFail (forIn l b f)
  | [], b => noFail_pure b
  | a :: l, b => by
    rw [List.forIn_cons]
    refine noFail_bind (hf a b) fun r ↦ ?_
    rcases r with b' | b'
    · exact noFail_pure b'
    · exact noFail_forIn f hf l b'

theorem noFail_midWQ (wc : Spec.LeanPcs.Commitment) : NoFail (midWQ Rpm.queryPermutation wc) :=
  noFail_bind (noFail_send _) fun _ ↦ noFail_samplePairWith

theorem noFail_tailQ (inst : Instance) (w : Array K) (claim reads : Bytes)
    (alpha gamma : E) (qc : Spec.LeanPcs.Commitment) :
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

/-- **An honest commitment of a valid shape is made.** -/
theorem always_honestCommitment {n : Nat} (hv : ValidSize n) (w : Vector K (2 ^ n)) :
    Always (Security.Frame.honestCommitment n w) fun r ↦ r.1.isSome := by
  have h : Always (Prod.fst <$> Security.Frame.honestCommitment n w) fun o ↦ o.isSome := by
    rw [Security.Frame.honestCommitment, PcsUse.fst_recorded]
    exact always_map ((always_commit_some hv w).mono fun o h ↦ by
      rcases o with _ | c
      · cases h
      · rfl)
  exact PcsUse.always_of_map h

end

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Pi2.Sound (quotientShape)
open Security.Pi1
open Security.Recursion (Setup)
open PcsUse (Always always_bind always_pure always_map)
open PcsUse.Honest (someOr mergeE AlwaysE alwaysE_bind alwaysE_lift alwaysE_pure alwaysE_throw
  alwaysE_lift_bind always_commit_some)

-- The programs' predicates, kept folded: elaborating against them would unfold the programs.
attribute [local irreducible] PcsUse.Always PcsUse.Honest.AlwaysE Rpm.Free.QueryCostAtMost

/-- The setups always have commitments, given a valid first shape and `Deployed`. -/
theorem always_setup {T : Target} (hv : Spec.LeanPcs.ValidSize T.shape) (hd : Deployed T) :
    Always T.setup fun o ↦ o.isSome := by
  unfold Target.setup
  refine always_bind (P := fun r ↦ r.1.isSome) (always_honestCommitment hv T.words) fun r hr ↦ ?_
  match r, hr with
  | (some root, l1), _ =>
    have hv2 : Spec.LeanPcs.ValidSize (T.circuitAt root).setupShape :=
      (pi2Shapes_valid (hd.facts (Setup.mk root default []))).2.2
    exact always_bind (P := fun r ↦ r.1.isSome) (always_honestCommitment (n := (T.circuitAt root).setupShape)
      hv2 (Spec.Pi2.setupWords (T.circuitAt root))) fun r' hr' ↦ match r', hr' with
        | (some _, _), _ => always_pure rfl

/-! ## The event -/

/-- A stop of π2's prover that `NeverEv` does not name is not in `NeverEv`. -/
theorem not_neverEv_stopB {T : Target} (b : B0) {s : Stop}
    (hs : s ≠ .setup ∧ s ≠ .pi1 ∧ s ≠ .scope ∧ s ≠ .commit) : ¬ NeverEv (stopB T b s) := by
  rintro ⟨-, h⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs
  simp only [stopB, stopOut, Option.some.injEq] at h
  rcases h with h | h | h | h | ⟨h, -⟩
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · cases h

/-- A run with no stop that made π2's proof is not in `NeverEv`. -/
theorem not_neverEv_made {o : NOut} (hs : o.stop = none) (hm : o.out.made = true) : ¬ NeverEv o := by
  rintro ⟨-, h⟩
  rw [hs] at h
  rcases h with h | h | h | h | ⟨-, h⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · rw [hm] at h
    cases h

/-- Before π2's prover, no stop of `NeverEv`. -/
theorem alwaysE_pre0 {T : Target} (hv : Spec.LeanPcs.ValidSize T.shape) (hd : Deployed T) (d : Deployment)
    (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) :
    AlwaysE (pre0 d T base a) fun o ↦ ¬ NeverEv o := by
  unfold pre0
  refine alwaysE_lift_bind _ (always_setup hv hd) fun s hs ↦ ?_
  rcases s with _ | st
  · cases hs
  · dsimp only
    refine alwaysE_bind (alwaysE_lift _ _) fun c ↦ ?_
    split
    · exact alwaysE_throw fun ⟨h, _⟩ ↦ by cases h
    · split
      · exact alwaysE_throw fun ⟨h, _⟩ ↦ by cases h
      · refine alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_
        rcases o with _ | proof
        · exact alwaysE_throw fun ⟨h, _⟩ ↦ by cases h
        · refine alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun _ ↦ ?_
          split
          · exact alwaysE_throw fun ⟨h, _⟩ ↦ by cases h
          · rcases hpi : Spec.Pi2.publicInputOf (claimOf d c.1).bytes with _ | publicInput
            · rw [(claimOf_facts d c.1).publicInput] at hpi
              cases hpi
            · exact alwaysE_pure _ _

/-- π2's prover and the frame check. No stop of `NeverEv`, and a proof made with no stop. -/
theorem always_after0 {T : Target} (hd : Deployed T) (b : B0) :
    Always (after0 T b).run fun r ↦ ¬ NeverEv (mergeE r) := by
  have hf := hd.facts b.setup
  obtain ⟨vW, vQ, vS⟩ := pi2Shapes_valid hf
  have nv : ∀ s : Stop, s ≠ .setup ∧ s ≠ .pi1 ∧ s ≠ .scope ∧ s ≠ .commit → ¬ NeverEv (stopB T b s) :=
    fun s hs ↦ not_neverEv_stopB b hs
  let Q : NOut → Prop := fun o ↦ ¬ NeverEv o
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
  refine alwaysN_bind (Q := Q) (PcsUse.Honest.alwaysE_someOr _ (nv .verify (by decide))) fun reduced ↦ ?_
  unfold kS
  refine alwaysN_bind (Q := Q) (alwaysE_someOr_never (always_commit_some vS _) _ _) fun sCom ↦ ?_
  unfold kPW
  refine alwaysN_bind (Q := Q) (PcsUse.Honest.alwaysE_someOr _ (nv .wProve (by decide))) fun pw ↦ ?_
  unfold kPS
  refine alwaysN_bind (Q := Q) (PcsUse.Honest.alwaysE_someOr _ (nv .sProve (by decide))) fun ps ↦ ?_
  unfold kPQ
  refine alwaysN_bind (Q := Q) (PcsUse.Honest.alwaysE_someOr _ (nv .qProve (by decide))) fun pq ↦ ?_
  unfold kF
  exact alwaysN_bind (Q := Q) (alwaysE_lift _ _) fun _ ↦ always_pure (not_neverEv_made rfl rfl)

/-- The stops that never happen have probability zero, given `Deployed`. -/
theorem neverNeeds {T : Target} (hd : Deployed T) : NeverNeeds T := by
  intro pre Q hpre
  refine le_antisymm ((PcsUse.Pr_run_le_of_always (P := fun o ↦ ¬ NeverEv o) (q := fun _ ↦ False)
    (always_map ?_)
    fun o h hn ↦ h hn).trans (le_of_eq (PcsUse.Pr_run_false _))) (PcsUse.Pr_run_nonneg _ _)
  exact alwaysN_bind (Q := fun o ↦ ¬ NeverEv o) hpre.never fun b ↦ always_after0 hd b

end Chain.Complete

end
