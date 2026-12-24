-- New here: π1-rec4's residual from its deterministic core, after membership's `End.lean` (`zero`).
module

public import Pi1.Complete.NaturalProver
public import Pi1.Complete.Core
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import PcsUse.Chain
public import PcsUse.Honest
public import LeanVM.Pcs.Zk.Step.EverBad
import Base.Facts

/-!
# The residual from the deterministic core

The staged experiment (`expI`) is the setup and the adversary's choice (`stage0`), then the honest tail
(`tailG`: the staged prover and π1's acceptance, over the permutation in any monad). Run against the lazily sampled
permutation, the honest tail is a computation of forward calls (`PcsUse.Honest.FComp`, by
`tailG_natural` at `embed`), so on every outcome it is its own run in `Id` at the function `g` of the run's final
edges (`PcsUse.Honest.bridge`); the setup's commitment is the commitment at `g` too.

**`CoreAccepts Bad`**, the deterministic core in the form the residual needs: at every function `g` and choice in
scope whose challenges at `g` are not degenerate, the honest tail at `g` accepts or refuses an opening.
**`residual_of_core`**: from it and the degenerate challenges' bound (`BadBound Bad ε`), the residual (`Residual ε`).
-/

@[expose] public section

namespace Pi1.Complete

open OracleComp OracleSpec
open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open PcsUse.Honest (FComp embed fwdF evalAt bridge mergeE embed_pure embed_bind embed_fwdF evalAt_bind
  evalAt_fwdF liftId liftId_pure liftId_bind)

/-! ## The honest tail -/

/-- **The honest tail** over a permutation `fs` in any monad: the staged prover, then π1's acceptance of its proof at
the setup commitment `commitment`; its stop's outcome or the verdict's. -/
def tailG {m : Type → Type} [Monad m] (fs : KeccakState → m KeccakState) (deployment : Deployment)
    (commitment : LeanPcs.Commitment) (choice : CompletenessChoice) : m IOut :=
  mergeE <$> (proveAll fs fs (failOut choice) deployment.shape deployment.programIv deployment.program
    choice.publicInput choice.witness >>= fun proof ↦
      ((monadLift (acceptsG fs deployment commitment ⟨choice.publicInput, proof.stream, proof.openings⟩) :
        ExceptT IOut m Bool) >>= fun v ↦ pure (⟨choice, none, v⟩ : IOut))).run

/-- **The honest tail through a monad morphism.** -/
theorem tailG_natural {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
    (fs : KeccakState → m KeccakState) (deployment : Deployment) (commitment : LeanPcs.Commitment)
    (choice : CompletenessChoice) :
    φ (tailG fs deployment commitment choice) = tailG (fun x ↦ φ (fs x)) deployment commitment choice := by
  unfold tailG
  rw [HashSig.OverPermutation.map_natural φ hpure hbind]
  congr 1
  show NatE @φ _ _
  refine natE_bind @φ hpure hbind (proveAll_natural φ hpure hbind fs fs (failOut choice) _ _ _ _ _) fun proof ↦ ?_
  exact natE_bind @φ hpure hbind (natE_lift @φ hpure hbind (acceptsG_natural φ hpure hbind fs _ _ _))
    fun v ↦ natE_pure @φ hpure hbind (⟨choice, none, v⟩ : IOut)

/-- The staged experiment's tail over the random permutation is the honest tail. -/
theorem expS_tail (deployment : Deployment) (commitment : LeanPcs.Commitment) (choice : CompletenessChoice) :
    mergeE <$> (proveOf deployment choice >>= frameS deployment commitment choice).run =
      tailG Rpm.queryPermutation deployment commitment choice := rfl

/-- The honest tail as forward calls: its embedding is the tail over the random permutation. -/
theorem embed_tailG (deployment : Deployment) (commitment : LeanPcs.Commitment) (choice : CompletenessChoice) :
    embed (tailG fwdF deployment commitment choice) = tailG Rpm.queryPermutation deployment commitment choice := by
  rw [tailG_natural (fun {_} x ↦ embed x) (fun a ↦ embed_pure a) (fun x f ↦ embed_bind x f)]
  have h : (fun x ↦ embed (fwdF x)) = Rpm.queryPermutation := funext embed_fwdF
  rw [h]

/-- The honest tail at a function, its coins none: its run in `Id` at the function. -/
theorem evalAt_tailG (g : KeccakState → KeccakState) (deployment : Deployment) (commitment : LeanPcs.Commitment)
    (choice : CompletenessChoice) :
    evalAt g (tailG fwdF deployment commitment choice) =
      pure (Id.run (tailG (m := Id) (fun x ↦ pure (g x)) deployment commitment choice)) := by
  rw [tailG_natural (fun {_} x ↦ evalAt g x) (fun a ↦ PcsUse.Honest.evalAt_morphism_pure g a)
    (fun x f ↦ evalAt_bind g x f)]
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h]
  exact (tailG_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (fun x ↦ pure (g x)) _ _ _).symm

/-! ## The honest tail's stops, at a function -/

/-- Every stop of a staged computation in `Id` satisfies `P`. -/
def ErrIs {ε α : Type} (x : ExceptT ε Id α) (P : ε → Prop) : Prop := ∀ e, x.run = .error e → P e

theorem errIs_bind {ε α β : Type} {x : ExceptT ε Id α} {f : α → ExceptT ε Id β} {P : ε → Prop} (hx : ErrIs x P)
    (hf : ∀ a, ErrIs (f a) P) : ErrIs (x >>= f) P := fun e he ↦ by
  rw [ExceptT.run_bind] at he
  rcases h : x.run with e' | a
  · rw [h] at he
    have he' : (Except.error e' : Except ε β) = Except.error e := he
    cases he'
    exact hx _ h
  · rw [h] at he
    exact hf a e he

theorem errIs_pure {ε α : Type} (a : α) (P : ε → Prop) : ErrIs (pure a : ExceptT ε Id α) P := fun e he ↦ by
  cases he

theorem errIs_throw {ε α : Type} {e : ε} {P : ε → Prop} (h : P e) : ErrIs (throw e : ExceptT ε Id α) P :=
  fun e' he ↦ by cases he; exact h

/-- Three options not all some: one is none. -/
theorem isNone_or {α : Type} (a b c : Option α) (h : ∀ x y z, a = some x → b = some y → c = some z → False) :
    (a.isNone || b.isNone || c.isNone) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

set_option linter.unusedTactic false in
/-- **The staged prover in `Id` stops only at a named stage**, and an opening's stop names a refused opening. -/
theorem errIs_proveAll {ε : Type} (fs pcs : KeccakState → Id KeccakState) (err : Fail → ε) (shape : Shape)
    (programIv : Bytes) (program : Spec.KeccakVm.Program) (publicInput : Bytes) (witness : Spec.KeccakVm.Witness) :
    ErrIs (proveAll fs pcs err shape programIv program publicInput witness)
      fun e ↦ ∃ f, e = err f ∧ ∀ b1 b2 b3, f = .opening b1 b2 b3 → (b1 || b2 || b3) = true := by
  unfold proveAll commitS someOrS
  repeat' (first
    | with_reducible refine errIs_bind ?_ fun _ ↦ ?_
    | with_reducible exact errIs_pure _ _
    | with_reducible refine errIs_throw ⟨_, rfl, fun _ _ _ h ↦ ?_⟩
    | split
    | (intro _ he; cases he; done))
  all_goals (cases h <;> exact isNone_or _ _ _ ‹_›)

/-! ## The deterministic core -/

/-- **The deterministic core, as the residual needs it**: at every function `g` and choice in scope whose challenges
at `g` are not degenerate, with the setup committed at `g`, the honest tail at `g` accepts the honest proof or
refuses an opening. -/
def CoreAccepts (Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (g : KeccakState → KeccakState)
    (choice : CompletenessChoice), choice.Valid deployment → ¬ Bad g deployment choice →
    ∀ setup : LeanPcs.Prover.Committed (setupShape deployment.shape),
      Id.run (LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
        (setupWords deployment.program deployment.shape)) = some setup →
      (Id.run (tailG (m := Id) (fun x ↦ pure (g x)) deployment setup.commitment choice)).verdict = true ∨
        ∃ k, Refused k (Id.run (tailG (m := Id) (fun x ↦ pure (g x)) deployment setup.commitment choice))

/-! ## The experiment, split -/

/-- The setup's commitment over the random permutation. -/
def setupC (deployment : Deployment) : Rpm.Comp (Option LeanPcs.Commitment) :=
  (·.map (·.commitment)) <$> LeanPcs.Prover.commit Rpm.queryPermutation (setupShape deployment.shape)
    (setupWords deployment.program deployment.shape)

/-- What the experiment does after the setup's commitment. -/
def afterSetup (deployment : Deployment) (adversary : CompletenessAdversary) : Option LeanPcs.Commitment →
    Rpm.Comp IOut
  | none => adversary default >>= fun choice ↦ pure (failOut choice .setup)
  | some c => adversary c >>= fun choice ↦ tailG Rpm.queryPermutation deployment c choice

/-- **The staged experiment, split**: the setup's commitment, then the adversary's choice and the honest tail. -/
theorem expI_eq (deployment : Deployment) (adversary : CompletenessAdversary) :
    expI deployment adversary = setupC deployment >>= afterSetup deployment adversary := by
  have h : setupC deployment = Prod.fst <$> setup deployment := by
    unfold setupC setup Security.Frame.honestCommitment
    rw [PcsUse.fst_recorded]
  rw [h, bind_map_left]
  unfold expI expS stage0
  simp only [bind_assoc, Base.run_lift_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨co, l⟩ := p
  rcases co with _ | c
  · simp only [afterSetup, bind_assoc, Base.run_lift_bind, map_bind,
      Base.throw_bind', ExceptT.run_throw, map_pure]
    rfl
  · simp only [afterSetup, bind_assoc, Base.run_lift_bind, map_bind, pure_bind]
    refine bind_congr fun choice ↦ ?_
    rw [← expS_tail]

/-! ## The setup's commitment at a function -/

/-- The setup's commitment as forward calls. -/
def setupF (deployment : Deployment) : FComp (Option LeanPcs.Commitment) :=
  (·.map (·.commitment)) <$> LeanPcs.Prover.commit fwdF (setupShape deployment.shape)
    (setupWords deployment.program deployment.shape)

/-- `embed` of `setupF` is `setupC`. -/
theorem embed_setupF (deployment : Deployment) : embed (setupF deployment) = setupC deployment := by
  unfold setupF setupC
  rw [HashSig.OverPermutation.map_natural (fun {_} x ↦ embed x) (fun a ↦ embed_pure a) (fun x f ↦ embed_bind x f),
    LeanPcs.Natural.commit_natural (fun {_} x ↦ embed x) (fun a ↦ embed_pure a) (fun x f ↦ embed_bind x f)]
  have h : (fun x ↦ embed (fwdF x)) = Rpm.queryPermutation := funext embed_fwdF
  rw [h]

/-- `setupF` evaluates at `g` to the pure setup commitment. -/
theorem evalAt_setupF (g : KeccakState → KeccakState) (deployment : Deployment) :
    evalAt g (setupF deployment) = pure ((Id.run (LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
      (setupWords deployment.program deployment.shape))).map (·.commitment)) := by
  unfold setupF
  rw [HashSig.OverPermutation.map_natural (fun {_} x ↦ evalAt g x) (fun a ↦ PcsUse.Honest.evalAt_morphism_pure g a)
    (fun x f ↦ evalAt_bind g x f), LeanPcs.Natural.commit_natural (fun {_} x ↦ evalAt g x)
    (fun a ↦ PcsUse.Honest.evalAt_morphism_pure g a) (fun x f ↦ evalAt_bind g x f)]
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h, PcsUse.Honest.commit_pure]
  rfl

/-- A commitment of a valid shape is made at every function. -/
theorem commit_some_id {shape : LeanPcs.Shape} (hv : shape.Valid) (g : KeccakState → KeccakState)
    (w : Vector K (2 ^ shape.n)) : ∃ c, Id.run (LeanPcs.Prover.commit (M := Id) g shape w) = some c := by
  obtain ⟨first, rest, hl, -⟩ := LeanPcs.Complete.exists_ladder hv
  unfold LeanPcs.Prover.commit
  rw [hl]
  exact ⟨_, rfl⟩

/-- `setupC` costs at most the setup's `commitCost`. -/
theorem setupC_cost (deployment : Deployment) :
    (setupC deployment).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Zk.Masked.Calls.commitCost (setupShape deployment.shape)) := by
  unfold setupC
  rw [map_eq_bind_pure_comp, ← Nat.add_zero (LeanPcs.Zk.Masked.Calls.commitCost _)]
  exact PcsUse.Chain.cost_bind (PcsUse.commit_cost' _ _) fun _ ↦ trivial

/-! ## The residual -/

/-- **The honest tail's outcome is of its choice.** -/
theorem tailG_choice (fs : KeccakState → Id KeccakState) (deployment : Deployment) (c : LeanPcs.Commitment)
    (choice : CompletenessChoice) : (Id.run (tailG fs deployment c choice)).choice = choice := by
  have h := errIs_proveAll fs fs (failOut choice) deployment.shape deployment.programIv deployment.program
    choice.publicInput choice.witness
  unfold tailG
  rw [ExceptT.run_bind]
  rcases hp : (proveAll fs fs (failOut choice) deployment.shape deployment.programIv deployment.program
    choice.publicInput choice.witness).run with e | proof
  · obtain ⟨f, rfl, -⟩ := h _ hp
    rfl
  · rfl

/-- A simulated bind's outcome comes from an outcome of `c`, then one of `f`. -/
theorem mem_support_sim_bind {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {E : PcsUse.Edges}
    {r : β × PcsUse.Edges}
    (h : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (c >>= f))).run E)) :
    ∃ p ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run E),
      r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (f p.1))).run p.2) := by
  simp only [Rpm.toOracleComp_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
  exact h

/-- **The experiment's outcome is the honest tail's at the setup's commitment**: at `g = gOf r.2` the setup commits to
some `cs`, and the outcome is an outcome of the honest tail (`tailG fwdF`, embedded) with `cs`'s commitment and some
choice, run from some edges. -/
theorem expI_tail (deployment : Deployment) (hd : deployment.shape ∈ shapes) (adversary : CompletenessAdversary)
    (Q : Nat) (hQ : Within adversary Q) (hQs : Q < 2 ^ 200) (r : IOut × PcsUse.Edges)
    (hr : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (expI deployment adversary))).run [])) :
    ∃ (cs : LeanPcs.Prover.Committed (setupShape deployment.shape)) (q : CompletenessChoice × PcsUse.Edges),
      Id.run (LeanPcs.Prover.commit (M := Id) (LeanPcs.Complete.gOf r.2) (setupShape deployment.shape)
        (setupWords deployment.program deployment.shape)) = some cs ∧
      r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
        (Rpm.toOracleComp (embed (tailG fwdF deployment cs.commitment q.1)))).run q.2) := by
  rw [expI_eq] at hr
  obtain ⟨p, hp, hr⟩ := mem_support_sim_bind hr
  obtain ⟨hext1, hlen1⟩ := LeanPcs.Complete.ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1
    (setupC_cost deployment)) [] (by
      have := (shapes_facts _ hd).2.2.1
      simp only [List.length_nil, zero_add]; omega) p hp
  set g := LeanPcs.Complete.gOf r.2
  have hg : ∀ x y, Common.forwardLookup r.2 x = some y → g x = y := LeanPcs.Complete.gOf_agrees r.2
  obtain ⟨cs, hcs⟩ := commit_some_id (shapes_facts _ hd).2.1 g (setupWords deployment.program deployment.shape)
  rw [← embed_setupF] at hp
  obtain ⟨-, hsev⟩ := bridge g (setupF deployment) [] p hp
  have hcost := fun c ↦ (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hQ c)
  have hlen : p.2.length + Q < 2 ^ 255 := by
    have := (shapes_facts _ hd).2.2.1
    simp only [List.length_nil, zero_add] at hlen1
    omega
  -- the setup's commitment at `g`
  have hsetup : ∀ q : CompletenessChoice × PcsUse.Edges, LeanPcs.Complete.Ext p.2 q.2 →
      LeanPcs.Complete.Ext q.2 r.2 → p.1 = some cs.commitment := fun q h1 h2 ↦ by
    obtain ⟨t, ht⟩ := hsev fun x y hxy ↦ hg x y (h2 x y (h1 x y hxy))
    rw [evalAt_setupF, hcs] at ht
    exact ht.symm
  rcases hp1 : p.1 with _ | c
  · rw [hp1] at hr
    obtain ⟨q, hq, hr⟩ := mem_support_sim_bind hr
    simp only [Rpm.toOracleComp_pure, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨hext2, -⟩ := LeanPcs.Complete.ext_of_support (hcost default) p.2 hlen q hq
    have e := hsetup q hext2 (by rw [hr]; exact LeanPcs.Complete.Ext.refl _)
    rw [hp1] at e
    cases e
  · rw [hp1] at hr
    obtain ⟨q, hq, hr⟩ := mem_support_sim_bind hr
    obtain ⟨hext2, -⟩ := LeanPcs.Complete.ext_of_support (hcost c) p.2 hlen q hq
    rw [← embed_tailG] at hr
    obtain ⟨hext3, -⟩ := bridge g (tailG fwdF deployment c q.1) q.2 r hr
    have hc : c = cs.commitment := by
      have := hsetup q hext2 hext3
      rw [hp1] at this
      exact Option.some.inj this
    subst hc
    exact ⟨cs, q, hcs, hr⟩

/-- **On every outcome of the experiment, a choice in scope rejected with no opening refused has degenerate
challenges** at the function of the run's final edges. -/
theorem bad_of_rejected {Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop}
    (hC : CoreAccepts Bad) (deployment : Deployment) (hd : deployment.shape ∈ shapes)
    (adversary : CompletenessAdversary) (Q : Nat) (hQ : Within adversary Q) (hQs : Q < 2 ^ 200)
    (r : IOut × PcsUse.Edges)
    (hr : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (expI deployment adversary))).run []))
    (hv : r.1.choice.Valid deployment) (hf : r.1.verdict = false) (hn : ∀ k, ¬ Refused k r.1) :
    Bad (LeanPcs.Complete.gOf r.2) deployment r.1.choice := by
  obtain ⟨cs, q, hcs, hr⟩ := expI_tail deployment hd adversary Q hQ hQs r hr
  set g := LeanPcs.Complete.gOf r.2
  obtain ⟨-, hev⟩ := bridge g (tailG fwdF deployment cs.commitment q.1) q.2 r hr
  obtain ⟨t, ht⟩ := hev (LeanPcs.Complete.gOf_agrees r.2)
  rw [evalAt_tailG] at ht
  have hr1 : r.1 = Id.run (tailG (m := Id) (fun x ↦ pure (g x)) deployment cs.commitment q.1) := ht.symm
  have hch : r.1.choice = q.1 := by rw [hr1]; exact tailG_choice _ _ _ _
  rw [hch] at hv ⊢
  by_contra hb
  rcases hC deployment hd g q.1 hv hb cs hcs with h | ⟨k, hk⟩
  · rw [hr1] at hf
    rw [hf] at h
    cases h
  · exact hn k (hr1 ▸ hk)

/-- The staged experiment's run against the lazily sampled permutation, its final edges kept. -/
noncomputable def simI (deployment : Deployment) (adversary : CompletenessAdversary) :
    ProbComp (IOut × PcsUse.Edges) :=
  (simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (expI deployment adversary))).run []

/-- **The residual from the deterministic core** and the degenerate challenges' bound. -/
theorem residual_of_core {Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop}
    {ε : Nat → ℚ} (hε : ∀ Q, 0 ≤ ε Q) (hC : CoreAccepts Bad) (hB : BadBound Bad ε) : Residual ε := by
  intro deployment hd adversary Q hQ hQs
  have h1 := PcsUse.ofReal_Pr_run_eq (expI deployment adversary)
    (fun o ↦ o.choice.Valid deployment ∧ o.verdict = false ∧ ∀ k, ¬ Refused k o)
  have h2 : Pr{let a ← PcsUse.runFrom (expI deployment adversary) []}[a.choice.Valid deployment ∧
        a.verdict = false ∧ ∀ k, ¬ Refused k a] ≤
      Pr{let r ← simI deployment adversary}[r.1.choice.Valid deployment ∧
        Bad (LeanPcs.Complete.gOf r.2) deployment r.1.choice] := by
    unfold PcsUse.runFrom simI
    rw [StateT.run'_eq, prEvent_map]
    exact LeanPcs.Zk.prEvent_mono_of_support _ _ _ fun r hr ⟨hv, hf, hn⟩ ↦
      ⟨hv, bad_of_rejected hC deployment hd adversary Q hQ hQs r hr hv hf hn⟩
  have h3 := hB deployment hd adversary Q hQ hQs
  rw [← h1] at h2
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hε Q)).1 (h2.trans h3)
  exact_mod_cast h4

/-- **π1-rec4's completeness from the deterministic core**, the degenerate challenges' bound, the openings' bound
and the bounds' arithmetic. -/
theorem completeness_of_core {Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop}
    {ε : Nat → ℚ} {C : Nat} (hε : ∀ Q, 0 ≤ ε Q) (hC : CoreAccepts Bad) (hB : BadBound Bad ε)
    (hO : OpeningBounds C) (hb : ∀ Q, boundOf ε C Q ≤ completenessBound Q) : Security.Pi1.Completeness :=
  completeness_of_parts C ε hε hO (residual_of_core hε hC hB) hb

/-- **The degenerate challenges' bound** of the fresh challenges: `2^-160` a call of `Q + 2^34`. -/
def badBound (Q : Nat) : ℚ := ((Q : ℚ) + 2 ^ 34) / 2 ^ 160

/-- **The degenerate challenges' bound** `Security.Pi1.completenessBound` charges: `2^-160` a call of `Q + 2^34`, and
`2^-316` a pair of them (the binding's collisions). -/
def badBound2 (Q : Nat) : ℚ := badBound Q + ((Q : ℚ) + 2 ^ 34) ^ 2 / 2 ^ 316

theorem badBound2_nonneg (Q : Nat) : 0 ≤ badBound2 Q := by unfold badBound2 badBound; positivity

/-- **The bounds' arithmetic**: with the honest run's calls before an opening at most `2^33`, the parts' bound is
`Security.Pi1.completenessBound`. -/
theorem boundOf_le {C : Nat} (hC : C ≤ 2 ^ 33) (Q : Nat) : boundOf badBound2 C Q ≤ completenessBound Q := by
  unfold boundOf completenessBound badBound2 badBound
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (PcsUse.completenessBound_mono (show Q + C ≤ Q + 2 ^ 33 by omega))
    (by norm_num : (0 : ℚ) ≤ 3))

/-- **π1-rec4's completeness** from the deterministic core (`CoreAccepts`), the degenerate challenges' bound at
`badBound2` (`BadBound`) and the openings' bound at the honest run's calls (`OpeningBounds`, at most `2^33` calls). -/
theorem completeness_of_core' {Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop}
    {C : Nat} (hC : CoreAccepts Bad) (hB : BadBound Bad badBound2) (hO : OpeningBounds C) (hCle : C ≤ 2 ^ 33) :
    Security.Pi1.Completeness :=
  completeness_of_core badBound2_nonneg hC hB hO (boundOf_le hCle)

end Pi1.Complete

end

/-- info: 'Pi1.Complete.residual_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.residual_of_core

/-- info: 'Pi1.Complete.completeness_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.completeness_of_core

/-- info: 'Pi1.Complete.tailG_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.tailG_natural

/-- info: 'Pi1.Complete.completeness_of_core'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.completeness_of_core'
