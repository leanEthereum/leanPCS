module

public import Chain.Complete.Accept
public import Chain.Sound.Openings
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import PcsUse.Chain
public import PcsUse.Honest
public import Pi2.Sound.Openings

/-!
# The honest frame is never rejected for no reason

A frame failure with π2's proof made and the frame check's `α` not degenerate has probability zero (`zero`).
-/

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open OracleComp OracleSpec
open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Field
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open Security.Recursion
open PcsUse.Honest (FComp fwdF embed evalAt embed_pure embed_bind embed_fwdF evalAt_bind evalAt_fwdF
  liftId liftId_pure liftId_bind bridge mem_support_runFrom_bind mem_support_runFrom)

/-! ## The setup -/

/-- A recorded computation's value, read and mapped. -/
theorem recorded_pure_fst {α β : Type} (c : Rpm.Comp α) (f : α → β) :
    (Security.Frame.recorded c >>= fun b ↦ pure (f b.1)) = f <$> c := by
  conv_rhs => rw [← PcsUse.fst_recorded c, Functor.map_map, map_eq_bind_pure_comp]
  rfl

end

open OracleComp OracleSpec
open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanPcs.Field
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security.Pi1
open Security.Recursion (Setup)
open PcsUse.Honest (FComp fwdF embed evalAt embed_pure embed_bind embed_fwdF evalAt_bind evalAt_fwdF
  liftId liftId_pure liftId_bind bridge mem_support_runFrom_bind mem_support_runFrom)

/-! ## The honest run at a function -/

/-- The honest run after π1's proof at a function is its run over the function, in `Id`. -/
theorem evalAt_restWith (g : KeccakState → KeccakState) (d : Deployment) (T : Target) (st : Setup) (i : Input)
    (proof : Pi1.Proof) :
    evalAt g (restWith fwdF d T st i proof) = pure (Id.run (restWith (m := Id) g d T st i proof)) := by
  have h1 : (fun y ↦ evalAt g (fwdF y)) = fun y ↦ pure (g y) := funext (evalAt_fwdF g)
  rw [restWith_natural (evalAt g) (PcsUse.Honest.evalAt_morphism_pure g) (evalAt_bind g) fwdF, h1]
  exact (restWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g d T st i proof).symm

/-- π1's check at a function passes. The reading's claims are the openings', and each is well formed and accepted. -/
theorem checkedWith_true {g : KeccakState → KeccakState} {d : Deployment} {r : Reading} {root : Root} {a : Attempt}
    (h : Id.run (checkedWith (m := Id) g d r root a) = true) :
    ∃ claims, Id.run (d.claimsWith r keccakPerm root a.input a.stream) = some claims ∧
      a.openings.toList.map Prod.fst = claims.toList ∧
      ∀ o ∈ a.openings.toList, Frame.wellFormed o.1 = true ∧
        Id.run (Spec.LeanPcs.verifyBytesWith (M := Id) (fun x ↦ pure (g x)) o.1 o.2) = true := by
  unfold checkedWith at h
  rcases hc : Id.run (d.claimsWith r keccakPerm root a.input a.stream) with _ | claims
  · rw [hc] at h
    cases h
  rw [hc] at h
  simp only at h
  split at h
  · cases h
  next hok =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, Decidable.not_not,
      Bool.not_eq_false] at hok
    obtain ⟨hcl, hwf⟩ := hok
    simp only [Id.run_bind, Id.run_pure, List.idRun_mapM, List.all_eq_true, List.mem_map] at h
    refine ⟨claims, rfl, hcl, fun o ho ↦ ⟨?_, ?_⟩⟩
    · rw [List.all_eq_true] at hwf
      exact hwf o.1 (hcl ▸ List.mem_map_of_mem ho)
    · exact h _ ⟨o, ho, rfl⟩

/-! ## The setups -/

section Setup

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The setups' two commitments over `π`. -/
def setupWith (T : Target) : m (Option (Spec.LeanPcs.Commitment × Spec.LeanPcs.Commitment)) := do
  let c1 ← (·.map (·.commitment)) <$> Spec.LeanPcs.Prover.commit π T.shape T.words
  match c1 with
  | none => pure none
  | some c1 => (fun c2 ↦ c2.map (c1, ·)) <$> ((·.map (·.commitment)) <$>
      Spec.LeanPcs.Prover.commit π (T.circuitAt c1).setupShape (setupWords (T.circuitAt c1)))

end Setup

section Morphism

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind in
theorem setupWith_natural (T : Target) : φ (setupWith π T) = setupWith (fun x ↦ φ (π x)) T := by
  unfold setupWith
  simp only [map_eq_bind_pure_comp, bind_assoc, hbind, LeanPcs.Natural.commit_natural φ hpure hbind,
    Function.comp, pure_bind]
  refine bind_congr fun c ↦ ?_
  rcases c with _ | c
  · exact hpure _
  · simp only [Option.map_some, hbind, hpure, LeanPcs.Natural.commit_natural φ hpure hbind]

end Morphism

/-- The setups' commitments, read off the setups. -/
theorem setup_map (T : Target) :
    (·.map fun st ↦ (st.fixed, st.pi2)) <$> T.setup = setupWith Rpm.queryPermutation T := by
  unfold Target.setup Security.Frame.honestCommitment setupWith
  set A : Rpm.Comp (Option Spec.LeanPcs.Commitment) :=
    (fun o : Option (Spec.LeanPcs.Prover.Committed T.shape) ↦ o.map (·.commitment)) <$>
      Spec.LeanPcs.Prover.commit Rpm.queryPermutation T.shape T.words with hA
  rw [map_bind]
  conv_rhs => rw [← PcsUse.fst_recorded A, bind_map_left]
  refine bind_congr fun a ↦ ?_
  obtain ⟨c1, l1⟩ := a
  rcases c1 with _ | c1
  · rfl
  · simp only [map_bind, map_pure, Option.map_map]
    refine (bind_congr fun b ↦ ?_).trans (recorded_pure_fst _ (Option.map fun x ↦ (c1, x)))
    exact congrArg pure (by rcases b.1 <;> rfl)

theorem embed_setupWith (T : Target) : embed (setupWith fwdF T) = setupWith Rpm.queryPermutation T := by
  have h1 : (fun y ↦ embed (fwdF y)) = Rpm.queryPermutation := funext embed_fwdF
  rw [setupWith_natural embed embed_pure embed_bind, h1]

theorem evalAt_setupWith (g : KeccakState → KeccakState) (T : Target) :
    evalAt g (setupWith fwdF T) = pure (Id.run (setupWith (m := Id) g T)) := by
  have h1 : (fun y ↦ evalAt g (fwdF y)) = fun y ↦ pure (g y) := funext (evalAt_fwdF g)
  rw [setupWith_natural (evalAt g) (fun _ ↦ rfl) (evalAt_bind g), h1]
  exact (setupWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g T).symm

/-! ## The event of probability zero -/

/-- Rejected for no reason. The frame fails, π2's proof was made and the frame check's `α` is not degenerate. -/
def Zero (o : TOut) : Prop :=
  o.result = .frameFailure ∧ o.made = true ∧ ∀ h, o.head = some h → h.alpha ∉ Pi2.Complete.alphaBad o.circuit

/-- The honest frame is never rejected for no reason. π1's recorded reading is the graph's
run (`hrec`, `Chain.Graphed.recorded`). -/
theorem zero {T : Target} (hw : WitnessFacts T) (ha : AlgebraClaims T.fold) (hnz : WitnessNonzero T)
    (hd : Deployed T) {d : Deployment} (hm : Pi1Honest d)
    (hrec : ∀ f i stream, (Id.run (d.claimsWith .recorded keccakPerm f i stream)).map Vector.toList =
      (T.graph f).run (T.iv f) i.toList stream)
    (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) (Q : ℕ)
    (hQ : ∀ st, (a st).QueryCostAtMost Rpm.permutationCallCost Q) (hQs : Q < 2 ^ 200) :
    Rpm.Pr (Rpm.run (expT d T base a)) Zero = 0 := by
  refine le_antisymm ?_ (Rpm.Pr_nonneg _ _)
  have h0 := PcsUse.ofReal_Pr_run_eq (expT d T base a) Zero
  suffices hz : Pr{let y ← PcsUse.runFrom (expT d T base a) []}[Zero y] = 0 by
    rw [hz] at h0
    exact_mod_cast ENNReal.ofReal_eq_zero.mp h0
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun o ho hZ ↦ ?_
  obtain ⟨hres, hmade, hhead⟩ := hZ
  obtain ⟨p, hp', ho⟩ := mem_support_runFrom_bind ho
  have hsc := (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 T.setup_cost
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
  obtain ⟨⟨i, e⟩, lq⟩ := q
  obtain ⟨hext1, -⟩ := LeanPcs.Complete.ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1
    (hQ st)) p.2 (by omega) _ hq
  -- π1's honest prover as a computation of coins and forward calls
  choose prove hprove using hm.forward st.fixed i
  have hembed : honestWith Rpm.queryPermutation d T base st (i, e) (d.honest Frame.keccakPermutation st.fixed i) =
      embed (honestWith fwdF d T base st (i, e) prove) := by
    have h1 : (fun y ↦ embed (fwdF y)) = Rpm.queryPermutation := funext embed_fwdF
    rw [honestWith_natural embed embed_pure embed_bind, h1]
    simp only [hprove]
  rw [hembed] at ho
  obtain ⟨r, hr, rfl⟩ := mem_support_runFrom ho
  set g := LeanPcs.Complete.gOf r.2
  have hg : ∀ x y, Common.forwardLookup r.2 x = some y → g x = y := LeanPcs.Complete.gOf_agrees r.2
  obtain ⟨hext2, hev⟩ := bridge g (honestWith fwdF d T base st (i, e) prove) lq r hr
  obtain ⟨t, ht⟩ := hev hg
  -- the setups at `g`
  have hps : ((p.1.map fun st ↦ (st.fixed, st.pi2)), p.2) ∈
      support ((simulateQ Common.lazyRandomPermutationOracles
        (Rpm.toOracleComp (embed (setupWith fwdF T)))).run []) := by
    rw [embed_setupWith, ← setup_map, Rpm.toOracleComp_map, simulateQ_map, StateT.run_map, support_map]
    exact ⟨p, hp', rfl⟩
  obtain ⟨-, hsev⟩ := bridge g (setupWith fwdF T) [] _ hps
  obtain ⟨t', ht'⟩ := hsev fun x y hxy ↦ hg x y (hext2 x y (hext1 x y hxy))
  rw [evalAt_setupWith, hpi, StateT.run_pure] at ht'
  simp only [Option.map_some] at ht'
  obtain ⟨sc, hsc2, hsc2'⟩ : ∃ sc, Id.run (Spec.LeanPcs.Prover.commit (M := Id) g (T.circuitAt st.fixed).setupShape
      (setupWords (T.circuitAt st.fixed))) = some sc ∧ sc.commitment = st.pi2 := by
    unfold setupWith at ht'
    simp only [Id.run_bind, Id.run_map] at ht'
    split at ht'
    · cases ht'
    next c1 hc1 =>
      simp only [Id.run_map, Option.map_map] at ht'
      rcases h2 : Id.run (Spec.LeanPcs.Prover.commit (M := Id) g (T.circuitAt c1).setupShape
        (setupWords (T.circuitAt c1))) with _ | c2
      · rw [h2] at ht'; cases ht'
      · rw [h2] at ht'
        have hh : some (c1, c2.commitment) = some (st.fixed, st.pi2) := ht'
        obtain ⟨h21, h22⟩ := Prod.mk.inj (Option.some.inj hh)
        subst h21
        exact ⟨c2, h2, h22⟩
  -- the honest run at `g`
  rw [← ht] at hres hmade hhead
  unfold honestWith at hres hmade hhead
  dsimp only at hres hmade hhead
  rcases hb : Id.run (base keccakPerm d.program i e d.rate) with _ | u
  · rw [hb] at hmade
    cases hmade
  rw [hb] at hres hmade hhead
  dsimp only at hres hmade hhead
  cases hu : acceptsU d.program i u
  · rw [hu] at hmade
    cases hmade
  rw [hu] at hres hmade hhead
  have hid : ∀ {α β : Type} (x : Id α) (f : α → Id β), x >>= f = f x := fun _ _ ↦ rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAt_bind, StateT.run_bind, hid] at hres hmade hhead
  generalize (evalAt g (prove u)).run t = p at hres hmade hhead
  obtain ⟨_ | proof, t'⟩ := p
  · exact Bool.false_ne_true hmade
  have hpure : ∀ {α : Type} (x : α), (pure x : Id α) = x := fun _ ↦ rfl
  simp only [evalAt_restWith, StateT.run_pure, hpure] at hres hmade hhead
  unfold restWith at hres hmade hhead
  simp only [hid, hpure] at hres hmade hhead
  by_cases hvr : (!checkedWith (m := Id) g d .verifier st.fixed ⟨proof, i⟩ ||
      !checkedWith (m := Id) g d .recorded st.fixed ⟨proof, i⟩) = true
  · simp only [hvr, ↓reduceIte] at hmade
    exact Bool.false_ne_true hmade
  simp only [hvr] at hres hmade hhead
  have hr : Id.run (checkedWith (m := Id) g d .recorded st.fixed ⟨proof, i⟩) = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hvr
    exact hvr.2
  obtain ⟨claims, hcl, hop, hop1⟩ := checkedWith_true hr
  have hgraph : (T.graph st.fixed).run (T.iv st.fixed) (claimOf d i).msg proof.stream =
      some (proof.openings.toList.map Prod.fst) := by
    have h := hrec st.fixed i proof.stream
    simp only [hcl, Option.map_some] at h
    rw [hop]
    exact h.symm
  rcases h2 : proveWith (m := Id) g (T.instanceAt st) (T.planAt st.fixed) (claimOf d i).bytes proof.stream with
    _ | pi2
  · rw [h2] at hmade
    exact Bool.false_ne_true hmade
  rw [h2] at hres hmade hhead
  have hl3 : pi2.openings.length = 3 := by
    unfold proveWith at h2
    rw [(claimOf_facts d i).publicInput] at h2
    exact proveWitness_openings h2
  simp only [hl3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hres hhead
  obtain ⟨head, hh, hacc⟩ := honest_accepts hw ha hnz hd g st hsc2 hsc2' (claimOf_facts d i) hgraph hop1 h2
  dsimp only [Id.run] at hres hhead hh hacc
  rw [hacc (hhead head hh)] at hres
  cases hres

end Chain.Complete

end
