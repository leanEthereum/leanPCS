module

public import Recursion.Complete.Accept
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import PcsUse.Chain
public import PcsUse.Honest
public import Pi2.Sound.Openings

/-!
# The honest frame is never rejected for no reason

On every run of the traced experiment (`expT`) the honest part is its value at the function the final edges give
(`PcsUse.Honest.bridge`, `evalAt_honestWith`), and so are the setup's commitments (`evalAt_setupF`). There
`honest_accepts` applies: a choice in scope whose π1 proof was made with π1's recorded graph returning its claims and
whose π2 proof was made, the frame check's `α` not degenerate, is accepted. So that event has probability zero
(**`zero`**).
-/

@[expose] public section

namespace Recursion.Complete

open OracleComp OracleSpec
open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Security.Recursion
open Membership.Completeness PcsUse.Honest (FComp fwdF embed evalAt embed_pure embed_bind embed_fwdF evalAt_bind evalAt_fwdF
  liftId liftId_pure liftId_bind bridge mem_support_runFrom_bind mem_support_runFrom)

/-! ## The honest part through a monad morphism -/

section Morphism

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind in
theorem honestWith_natural (hp : Pi1Honest) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (st : Setup) (choice : CompletenessChoice) :
    φ (honestWith π d program st choice) = honestWith (fun x ↦ φ (π x)) d program st choice := by
  have hk : (fun x ↦ φ (Spec.Frame.keccakPermutation (m := m) x)) = Spec.Frame.keccakPermutation :=
    funext fun x ↦ hpure _
  unfold honestWith
  rw [hbind, hp.natural φ hpure hbind, hk]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | pi1
  · exact hpure _
  · simp only
    rw [hbind, proveWith_natural φ hpure hbind]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | pi2
    · exact hpure _
    · simp only
      rw [hbind, checkTWith_natural φ hpure hbind]
      exact bind_congr fun _ ↦ hpure _

end Morphism

/-- **The honest part at a function** is its run over the function, in `Id`. -/
theorem evalAt_honestWith (hp : Pi1Honest) (g : KeccakState → KeccakState) (d : Spec.Recursion.Deployment)
    (program : Spec.KeccakVm.Program) (st : Setup) (choice : CompletenessChoice) :
    evalAt g (honestWith fwdF d program st choice) = pure (Id.run (honestWith (m := Id) g d program st choice)) := by
  have h1 : (fun y ↦ evalAt g (fwdF y)) = fun y ↦ pure (g y) := funext (evalAt_fwdF g)
  rw [honestWith_natural (evalAt g) (evalAt_pure g) (evalAt_bind g) fwdF hp, h1]
  exact (honestWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g hp d program st choice).symm
where
  evalAt_pure (g : KeccakState → KeccakState) {α : Type} (a : α) : evalAt g (pure a : FComp α) = pure a := rfl

/-- **The honest part in `Id`**, its matches. -/
theorem honestWith_id (g : KeccakState → KeccakState) (d : Spec.Recursion.Deployment)
    (program : Spec.KeccakVm.Program) (st : Setup) (choice : CompletenessChoice) :
    Id.run (honestWith (m := Id) g d program st choice) =
      match Id.run (Spec.Pi1.proveWith (m := Id) Spec.Frame.keccakPermutation g d.pi1Shape programIv program
          choice.publicInput choice.witness) with
      | none => ⟨choice, false, true, false, none, (instanceAt d st).circuit⟩
      | some pi1 =>
        match Id.run (Spec.Pi2.proveWith (m := Id) g (instanceAt d st) (planAt d.fold d.pi1Shape programIv st.pi1)
            (claimOf choice).bytes pi1.stream) with
        | none => ⟨choice, false, pi1FailsOf d st choice pi1, false, none, (instanceAt d st).circuit⟩
        | some pi2 =>
          ⟨choice, (Id.run (checkTWith (m := Id) g d st (frameOf choice pi1 pi2))).2, pi1FailsOf d st choice pi1, true,
            (Id.run (checkTWith (m := Id) g d st (frameOf choice pi1 pi2))).1, (instanceAt d st).circuit⟩ := by
  unfold honestWith
  rfl

/-! ## The setup -/

section Setup

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The setup's two commitments** over `π`: π1's setup words', then π2's at π1's commitment. -/
def setupWith (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) :
    m (Option (LeanPcs.Commitment × LeanPcs.Commitment)) := do
  let c1 ← (·.map (·.commitment)) <$> LeanPcs.Prover.commit π (Spec.Pi1.setupShape d.pi1Shape)
    (Spec.Pi1.setupWords program d.pi1Shape)
  match c1 with
  | none => pure none
  | some c1 => (fun c2 ↦ c2.map (c1, ·)) <$> ((·.map (·.commitment)) <$>
      LeanPcs.Prover.commit π (circuitAt d c1).setupShape (setupWords (circuitAt d c1)))

end Setup

section Morphism

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind in
theorem setupWith_natural (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) :
    φ (setupWith π d program) = setupWith (fun x ↦ φ (π x)) d program := by
  unfold setupWith
  simp only [map_eq_bind_pure_comp, bind_assoc, hbind, LeanPcs.Natural.commit_natural φ hpure hbind,
    Function.comp, pure_bind]
  refine bind_congr fun c ↦ ?_
  rcases c with _ | c
  · exact hpure _
  · simp only [Option.map_some, hbind, hpure, LeanPcs.Natural.commit_natural φ hpure hbind]

end Morphism

/-- A recorded computation's value, read and mapped. -/
theorem recorded_pure_fst {α β : Type} (c : Rpm.Comp α) (f : α → β) :
    (Security.Frame.recorded c >>= fun b ↦ pure (f b.1)) = f <$> c := by
  conv_rhs => rw [← PcsUse.fst_recorded c, Functor.map_map, map_eq_bind_pure_comp]
  rfl

/-- **The setup's commitments**, read off the setup. -/
theorem setup_map (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) :
    (·.map fun st ↦ (st.pi1, st.pi2)) <$> setup d program = setupWith Rpm.queryPermutation d program := by
  unfold setup Security.Frame.honestCommitment setupWith
  set A : Rpm.Comp (Option LeanPcs.Commitment) :=
    (fun o : Option (LeanPcs.Prover.Committed (Spec.Pi1.setupShape d.pi1Shape)) ↦ o.map (·.commitment)) <$>
      LeanPcs.Prover.commit Rpm.queryPermutation (Spec.Pi1.setupShape d.pi1Shape)
        (Spec.Pi1.setupWords program d.pi1Shape) with hA
  rw [map_bind]
  conv_rhs => rw [← PcsUse.fst_recorded A, bind_map_left]
  refine bind_congr fun a ↦ ?_
  obtain ⟨c1, l1⟩ := a
  rcases c1 with _ | c1
  · rfl
  · simp only [map_bind, map_pure, Option.map_map]
    refine (bind_congr fun b ↦ ?_).trans (recorded_pure_fst _ (Option.map fun x ↦ (c1, x)))
    exact congrArg pure (by rcases b.1 <;> rfl)

/-- **The setup's commitments embedded.** -/
theorem embed_setupWith (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) :
    embed (setupWith fwdF d program) = setupWith Rpm.queryPermutation d program := by
  have h1 : (fun y ↦ embed (fwdF y)) = Rpm.queryPermutation := funext embed_fwdF
  rw [setupWith_natural embed embed_pure embed_bind, h1]

/-- **The setup's commitments at a function** are their run over it, in `Id`. -/
theorem evalAt_setupWith (g : KeccakState → KeccakState) (d : Spec.Recursion.Deployment)
    (program : Spec.KeccakVm.Program) :
    evalAt g (setupWith fwdF d program) = pure (Id.run (setupWith (m := Id) g d program)) := by
  have h1 : (fun y ↦ evalAt g (fwdF y)) = fun y ↦ pure (g y) := funext (evalAt_fwdF g)
  rw [setupWith_natural (evalAt g) (fun _ ↦ rfl) (evalAt_bind g), h1]
  exact (setupWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g d program).symm

/-! ## The event of probability zero -/

/-- **Rejected for no reason**: a choice in scope, π1's honest run not failing on its own, π2's proof made, the
frame check's `α` not degenerate, and the frame rejected. -/
def Zero (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (o : TOut) : Prop :=
  o.choice.Valid d program ∧ o.made = true ∧ o.pi1Fails = false ∧
    (∀ h, o.head = some h → h.alpha ∉ Pi2.Complete.alphaBad o.circuit) ∧ o.accepted = false

set_option maxHeartbeats 1000000 in
/-- **The honest frame is never rejected for no reason.** -/
theorem zero {F : Fold} (hw : Pi2.Complete.WitnessFacts F) (ha : AlgebraClaims F) (hnz : WitnessNonzero F)
    (hp : Pi1Honest)
    (hd : Deployed F) {d : Spec.Recursion.Deployment} (hdd : d ∈ deployments F) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) (Q : ℕ)
    (hQ : ∀ st, (adversary st).QueryCostAtMost Rpm.permutationCallCost Q) (hQs : Q < 2 ^ 200) :
    Rpm.Pr (Rpm.run (expT d program adversary)) (Zero d program) = 0 := by
  refine le_antisymm ?_ (Rpm.Pr_nonneg _ _)
  have h0 := PcsUse.ofReal_Pr_run_eq (expT d program adversary) (Zero d program)
  suffices hz : Pr{let y ← PcsUse.runFrom (expT d program adversary) []}[Zero d program y] = 0 by
    rw [hz] at h0
    exact_mod_cast ENNReal.ofReal_eq_zero.mp h0
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun o ho hZ ↦ ?_
  obtain ⟨hvalid, hmade, hpf, hhead, hacc⟩ := hZ
  obtain ⟨p, hp', ho⟩ := mem_support_runFrom_bind ho
  have hsc := (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (Pi2.Sound.setup_cost d program)
  have hp2 : p.2.length ≤ 2 ^ 41 := by
    simpa using (LeanPcs.Complete.ext_of_support hsc [] (by norm_num) p hp').2
  rcases hpi : p.1 with _ | st
  · rw [hpi] at ho
    obtain ⟨q, -, ho⟩ := mem_support_runFrom_bind ho
    rw [PcsUse.runFrom_pure, support_pure, Set.mem_singleton_iff] at ho
    rw [ho] at hmade
    cases hmade
  rw [hpi] at ho
  obtain ⟨q, hq, ho⟩ := mem_support_runFrom_bind ho
  obtain ⟨hext1, -⟩ := LeanPcs.Complete.ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1
    (hQ st)) p.2 (by omega) q hq
  obtain ⟨r, hr, rfl⟩ := mem_support_runFrom ho
  set g := LeanPcs.Complete.gOf r.2
  have hg : ∀ x y, Common.forwardLookup r.2 x = some y → g x = y := LeanPcs.Complete.gOf_agrees r.2
  obtain ⟨hext2, hev⟩ := bridge g (honestWith fwdF d program st q.1) q.2 r hr
  obtain ⟨t, ht⟩ := hev hg
  -- the setup at `g`
  have hps : ((p.1.map fun st ↦ (st.pi1, st.pi2)), p.2) ∈
      support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (embed (setupWith fwdF d program)))).run
        []) := by
    rw [embed_setupWith, ← setup_map, Rpm.toOracleComp_map, simulateQ_map, StateT.run_map, support_map]
    exact ⟨p, hp', rfl⟩
  obtain ⟨-, hsev⟩ := bridge g (setupWith fwdF d program) [] _ hps
  obtain ⟨t', ht'⟩ := hsev fun x y hxy ↦ hg x y (hext2 x y (hext1 x y hxy))
  rw [evalAt_setupWith, hpi, StateT.run_pure] at ht'
  simp only [Option.map_some] at ht'
  obtain ⟨sc, hsc2, hsc2'⟩ : ∃ sc, Id.run (LeanPcs.Prover.commit (M := Id) g (circuitAt d st.pi1).setupShape
      (setupWords (circuitAt d st.pi1))) = some sc ∧ sc.commitment = st.pi2 := by
    unfold setupWith at ht'
    simp only [Id.run_bind, Id.run_map] at ht'
    split at ht'
    · cases ht'
    · rename_i c1 hc1
      simp only [Id.run_map, Option.map_map] at ht'
      rcases h2 : Id.run (LeanPcs.Prover.commit (M := Id) g (circuitAt d c1).setupShape
        (setupWords (circuitAt d c1))) with _ | c2
      · rw [h2] at ht'; cases ht'
      · rw [h2] at ht'
        have hh : some (c1, c2.commitment) = some (st.pi1, st.pi2) := ht'
        obtain ⟨h21, h22⟩ := Prod.mk.inj (Option.some.inj hh)
        subst h21
        exact ⟨c2, h2, h22⟩
  -- the honest part at `g`
  rw [evalAt_honestWith hp, StateT.run_pure] at ht
  rw [← ht, honestWith_id] at hvalid hmade hpf hhead hacc
  rcases h1 : Id.run (Spec.Pi1.proveWith (m := Id) Spec.Frame.keccakPermutation g d.pi1Shape programIv program
      q.1.publicInput q.1.witness) with _ | pi1
  · simp only [h1] at hmade; cases hmade
  simp only [h1] at hvalid hmade hpf hhead hacc
  rcases h2 : Id.run (Spec.Pi2.proveWith (m := Id) g (instanceAt d st) (planAt d.fold d.pi1Shape programIv st.pi1)
      (claimOf q.1).bytes pi1.stream) with _ | pi2
  · simp only [h2] at hmade; cases hmade
  simp only [h2] at hvalid hmade hpf hhead hacc
  have hvalid2 : q.1.Valid d program := hvalid
  have hpf2 : pi1FailsOf d st q.1 pi1 = false := hpf
  have hacc2 : (Id.run (checkTWith (m := Id) g d st (frameOf q.1 pi1 pi2))).2 = false := hacc
  have hhead2 : ∀ h, (Id.run (checkTWith (m := Id) g d st (frameOf q.1 pi1 pi2))).1 = some h →
      h.alpha ∉ Pi2.Complete.alphaBad (instanceAt d st).circuit := hhead
  obtain ⟨head, hh, hacc'⟩ := honest_accepts hw ha hnz hp hd hdd g program st hsc2 hsc2' hvalid2 h1 hpf2 h2
  rw [hacc' (hhead2 head hh)] at hacc2
  cases hacc2

end Recursion.Complete

/-- info: 'Recursion.Complete.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.zero

end
