module

public import Pi1.Proof.HonestGameNatural
public import PcsUse.Honest
public import LeanPcs.Zk.Step.EverBad
import Base.Facts

/-!
# The residual from the honest run at a function

The staged experiment (`expI`) is the setup's commitment, then the adversary's choice and the honest tail
(`expI_eq`). Run against the lazily sampled permutation, the honest tail is a computation of forward calls
(`PcsUse.Honest.FComp`, by `tailG_natural` at `embed`), so on every outcome it is its own run in `Id` at the function
`g` of the run's final edges (`PcsUse.Honest.bridge`). The setup's commitment is the commitment at `g` too
(`expI_tail`).

**`TailAccepts`** states that the honest tail at `g` accepts or refuses an opening, at every function `g` and choice
in scope whose honest `α` at `g` is not a pole, with `F` committed at `g` to the root. From it and the bound of the
poles (`BadBound`), a choice in scope rejected with no opening refused has probability at most the bound of the poles
(**`residual_le`**).
-/

@[expose] public section

namespace Pi1.Proof.Game

open OracleComp OracleSpec
open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.Honest Security
open Security.Pi1
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit (Circuit)
open PcsUse.Honest (FComp embed fwdF evalAt bridge mergeE embed_pure embed_bind embed_fwdF evalAt_bind
  evalAt_fwdF liftId liftId_pure liftId_bind)

variable {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
  {wit : Input → Bytes → Option (Array UInt64)}

/-! ## The experiment, split -/

/-- The setup's commitment. -/
def setupC (m : Protocol) : Rpm.Comp (Option Root) :=
  (·.map (·.commitment)) <$> Spec.LeanPcs.Prover.commit Rpm.queryPermutation m.fixedShape m.fixedWords

/-- What the experiment does after the setup's commitment. -/
noncomputable def afterSetup (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (wit : Input → Bytes → Option (Array UInt64)) (a : Root → Rpm.Comp Choice) : Option Root → Rpm.Comp IOut
  | none => a default >>= fun choice ↦ pure (stopAt default choice .setup)
  | some root => a root >>= fun choice ↦ tailG Rpm.queryPermutation wit c bytecode shape root choice

/-- **The staged experiment, split** into the setup's commitment, then the adversary's choice and the honest tail. -/
theorem expI_eq (a : Root → Rpm.Comp Choice) :
    expI m c bytecode shape wit a = setupC m >>= afterSetup c bytecode shape wit a := by
  have h : setupC m = Prod.fst <$> m.setup := by
    unfold setupC Protocol.setup Security.Frame.honestCommitment
    rw [PcsUse.fst_recorded]
  rw [h, bind_map_left]
  unfold expI expS stage0
  simp only [liftM, bind_assoc, Base.run_lift_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨co, l⟩ := p
  rcases co with _ | root
  · simp only [afterSetup, bind_assoc, Base.run_lift_bind, map_bind, Base.throw_bind', ExceptT.run_throw, map_pure]
    rfl
  · simp only [afterSetup, bind_assoc, Base.run_lift_bind, map_bind, pure_bind]
    rfl

/-! ## The setup's commitment at a function -/

/-- The setup's commitment as forward calls. -/
def setupF (m : Protocol) : FComp (Option Root) :=
  (·.map (·.commitment)) <$> Spec.LeanPcs.Prover.commit fwdF m.fixedShape m.fixedWords

theorem embed_setupF (m : Protocol) : embed (setupF m) = setupC m := by
  unfold setupF setupC
  rw [HashSig.OverPermutation.map_natural (fun {_} x ↦ embed x) (fun a ↦ embed_pure a)
    (fun x f ↦ embed_bind x f),
    LeanPcs.Natural.commit_natural (fun {_} x ↦ embed x) (fun a ↦ embed_pure a) (fun x f ↦ embed_bind x f)]
  have h : (fun x ↦ embed (fwdF x)) = Rpm.queryPermutation := funext embed_fwdF
  rw [h]

theorem evalAt_setupF (g : KeccakState → KeccakState) (m : Protocol) :
    evalAt g (setupF m) =
      pure ((Id.run (Spec.LeanPcs.Prover.commit (M := Id) g m.fixedShape m.fixedWords)).map (·.commitment)) := by
  unfold setupF
  rw [HashSig.OverPermutation.map_natural (fun {_} x ↦ evalAt g x)
    (fun a ↦ PcsUse.Honest.evalAt_morphism_pure g a) (fun x f ↦ evalAt_bind g x f),
    LeanPcs.Natural.commit_natural (fun {_} x ↦ evalAt g x) (fun a ↦ PcsUse.Honest.evalAt_morphism_pure g a)
      (fun x f ↦ evalAt_bind g x f)]
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h, PcsUse.Honest.commit_pure]
  rfl

/-- A commitment of a valid shape is made at every function. -/
theorem commit_some_id {sh : Nat} (hv : Spec.LeanPcs.ValidSize sh) (g : KeccakState → KeccakState)
    (w : Vector K (2 ^ sh)) : ∃ cs, Id.run (Spec.LeanPcs.Prover.commit (M := Id) g sh w) = some cs := by
  obtain ⟨first, rest, hl, -⟩ := LeanPcs.Complete.exists_ladder hv
  unfold Spec.LeanPcs.Prover.commit
  rw [hl]
  exact ⟨_, rfl⟩

theorem setupC_cost (m : Protocol) :
    (setupC m).QueryCostAtMost Rpm.permutationCallCost (LeanPcs.Zk.Masked.Calls.commitCost m.fixedShape) := by
  unfold setupC
  rw [map_eq_bind_pure_comp, ← Nat.add_zero (LeanPcs.Zk.Masked.Calls.commitCost _)]
  exact PcsUse.Chain.cost_bind (PcsUse.commit_cost' _ _) fun _ ↦ trivial

/-! ## The honest tail at a function -/

theorem embed_tailG (wit : Input → Bytes → Option (Array UInt64)) (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (root : Root) (choice : Choice)
    (hv : ∀ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s) :
    embed (tailG fwdF wit c bytecode shape root choice) =
      tailG Rpm.queryPermutation wit c bytecode shape root choice := by
  rw [tailG_natural (fun {_} x ↦ embed x) (fun a ↦ embed_pure a) (fun x f ↦ embed_bind x f) _ _ _ _ _ _ _ hv]
  have h : (fun x ↦ embed (fwdF x)) = Rpm.queryPermutation := funext embed_fwdF
  rw [h]

theorem evalAt_tailG (g : KeccakState → KeccakState) (wit : Input → Bytes → Option (Array UInt64)) (c : Circuit)
    (bytecode : List UInt64) (shape : Bytes) (root : Root) (choice : Choice)
    (hv : ∀ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s) :
    evalAt g (tailG fwdF wit c bytecode shape root choice) =
      pure (Id.run (tailG (permOf g) wit c bytecode shape root choice)) := by
  rw [tailG_natural (fun {_} x ↦ evalAt g x) (fun a ↦ PcsUse.Honest.evalAt_morphism_pure g a)
    (fun x f ↦ evalAt_bind g x f) _ _ _ _ _ _ _ hv]
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h]
  exact (tailG_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (permOf g) _ _ _ _ _ _ hv).symm

/-! ## The honest tail's outcome, at a function -/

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

theorem errIs_lift {ε α : Type} (x : Id α) (P : ε → Prop) : ErrIs (monadLift x : ExceptT ε Id α) P := fun e he ↦ by
  cases he

theorem errIs_someOr {ε α : Type} (x : Id (Option α)) {e : ε} {P : ε → Prop} (h : P e) :
    ErrIs (PcsUse.Honest.someOr x e) P := by
  unfold PcsUse.Honest.someOr
  refine errIs_bind (errIs_lift _ _) fun o ↦ ?_
  rcases o with _ | a
  · exact errIs_throw h
  · exact errIs_pure _ _

/-- **The honest tail's outcome at a function is of its root and choice.** -/
theorem tailG_root_choice (fs : KeccakState → Id KeccakState) (wit : Input → Bytes → Option (Array UInt64))
    (c : Circuit) (bytecode : List UInt64) (shape : Bytes) (root : Root) (choice : Choice) :
    (Id.run (tailG fs wit c bytecode shape root choice)).root = root ∧
      (Id.run (tailG fs wit c bytecode shape root choice)).choice = choice := by
  have h : ErrIs (proveG fs wit c bytecode shape root choice) fun z ↦ ∃ e, z = stopAt root choice e := by
    unfold proveG
    refine errIs_bind (errIs_lift _ _) fun iv ↦ ?_
    split
    swap
    · exact errIs_throw ⟨_, rfl⟩
    split
    swap
    · exact errIs_throw ⟨_, rfl⟩
    refine errIs_bind (errIs_someOr _ ⟨_, rfl⟩) fun x ↦ ?_
    refine errIs_bind (errIs_someOr _ ⟨_, rfl⟩) fun fixed ↦ ?_
    refine errIs_bind (errIs_someOr _ ⟨_, rfl⟩) fun k ↦ ?_
    refine errIs_bind (errIs_someOr _ ⟨_, rfl⟩) fun o1 ↦ ?_
    refine errIs_bind (errIs_someOr _ ⟨_, rfl⟩) fun o2 ↦ ?_
    exact errIs_bind (errIs_someOr _ ⟨_, rfl⟩) fun o3 ↦ errIs_pure _ _
  unfold tailG
  rw [ExceptT.run_bind]
  rcases hp : (proveG fs wit c bytecode shape root choice).run with e | proof
  · obtain ⟨f, rfl⟩ := h _ hp
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-! ## The residual -/

/-- **The honest tail at a function accepts or refuses an opening**, off the poles. This holds at every function `g`
and choice in scope whose honest `α` at `g` is not a pole, with `F` committed at `g` to the root. -/
def TailAccepts (m : Protocol) (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (wit : Input → Bytes → Option (Array UInt64)) : Prop :=
  ∀ (g : KeccakState → KeccakState) (root : Root) (choice : Choice), InScope m choice →
    ¬ PoleAt wit c bytecode shape g root choice →
    (Id.run (Spec.LeanPcs.Prover.commit (M := Id) g m.fixedShape m.fixedWords)).map (·.commitment) = some root →
    (Id.run (tailG (permOf g) wit c bytecode shape root choice)).verdict = true ∨
      ∃ k, Refused k (Id.run (tailG (permOf g) wit c bytecode shape root choice))

/-- A simulated bind's outcome comes from an outcome of `c`, then one of `f`. -/
theorem mem_support_sim_bind {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {E : PcsUse.Edges}
    {r : β × PcsUse.Edges}
    (h : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (c >>= f))).run E)) :
    ∃ p ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run E),
      r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (f p.1))).run p.2) := by
  simp only [Rpm.toOracleComp_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
  exact h

/-- **The experiment's outcome is the honest tail's at the setup's commitment.** At `g = gOf r.2` the setup commits
to the root, and the outcome is an outcome of the honest tail as forward calls at the root and some choice, run from
some edges. -/
theorem expI_tail (hfv : Spec.LeanPcs.ValidSize m.fixedShape)
    (hfc : LeanPcs.Zk.Masked.Calls.commitCost m.fixedShape ≤ 2 ^ 40)
    (hv : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s)
    (a : Root → Rpm.Comp Choice) (Q : ℕ) (hQ : Budget a Q) (hQs : Q < 2 ^ 200) (r : IOut × PcsUse.Edges)
    (hr : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
        (Rpm.toOracleComp (expI m c bytecode shape wit a))).run [])) :
    ∃ (root : Root) (q : Choice × PcsUse.Edges),
      (Id.run (Spec.LeanPcs.Prover.commit (M := Id) (LeanPcs.Complete.gOf r.2) m.fixedShape m.fixedWords)).map
        (·.commitment) = some root ∧
      r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
        (Rpm.toOracleComp (embed (tailG fwdF wit c bytecode shape root q.1)))).run q.2) := by
  rw [expI_eq] at hr
  obtain ⟨p, hp, hr⟩ := mem_support_sim_bind hr
  obtain ⟨-, hlen1⟩ := LeanPcs.Complete.ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1
    (setupC_cost m)) [] (by simp only [List.length_nil, zero_add]; omega) p hp
  set g := LeanPcs.Complete.gOf r.2
  have hg : ∀ x y, Common.forwardLookup r.2 x = some y → g x = y := LeanPcs.Complete.gOf_agrees r.2
  obtain ⟨cs, hcs⟩ := commit_some_id hfv g m.fixedWords
  rw [← embed_setupF] at hp
  obtain ⟨-, hsev⟩ := bridge g (setupF m) [] p hp
  have hcost := fun c ↦ (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hQ c)
  have hlen : p.2.length + Q < 2 ^ 255 := by
    simp only [List.length_nil, zero_add] at hlen1
    omega
  have hsetup : ∀ q : Choice × PcsUse.Edges, LeanPcs.Complete.Ext p.2 q.2 →
      LeanPcs.Complete.Ext q.2 r.2 → p.1 = some cs.commitment := fun q h1 h2 ↦ by
    obtain ⟨t, ht⟩ := hsev fun x y hxy ↦ hg x y (h2 x y (h1 x y hxy))
    rw [evalAt_setupF, hcs] at ht
    exact ht.symm
  rcases hp1 : p.1 with _ | root
  · rw [hp1] at hr
    obtain ⟨q, hq, hr⟩ := mem_support_sim_bind hr
    simp only [Rpm.toOracleComp_pure, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨hext2, -⟩ := LeanPcs.Complete.ext_of_support (hcost default) p.2 hlen q hq
    have e := hsetup q hext2 (by rw [hr]; exact LeanPcs.Complete.Ext.refl _)
    rw [hp1] at e
    cases e
  · rw [hp1] at hr
    obtain ⟨q, hq, hr⟩ := mem_support_sim_bind hr
    obtain ⟨hext2, -⟩ := LeanPcs.Complete.ext_of_support (hcost root) p.2 hlen q hq
    rw [← embed_tailG _ _ _ _ _ _ (hv root)] at hr
    obtain ⟨hext3, -⟩ := bridge g (tailG fwdF wit c bytecode shape root q.1) q.2 r hr
    have hc : root = cs.commitment := by
      have := hsetup q hext2 hext3
      rw [hp1] at this
      exact Option.some.inj this
    refine ⟨root, q, ?_, hr⟩
    rw [hcs, hc]
    rfl

/-- **On every outcome of the experiment, a choice in scope rejected with no opening refused has a pole** at the
function of the run's final edges. -/
theorem pole_of_rejected (hacc : TailAccepts m c bytecode shape wit) (hfv : Spec.LeanPcs.ValidSize m.fixedShape)
    (hfc : LeanPcs.Zk.Masked.Calls.commitCost m.fixedShape ≤ 2 ^ 40)
    (hv : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s)
    (a : Root → Rpm.Comp Choice) (Q : ℕ) (hQ : Budget a Q) (hQs : Q < 2 ^ 200) (r : IOut × PcsUse.Edges)
    (hr : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
        (Rpm.toOracleComp (expI m c bytecode shape wit a))).run []))
    (hs : InScope m r.1.choice) (hf : r.1.verdict = false) (hn : ∀ k, ¬ Refused k r.1) :
    PoleAt wit c bytecode shape (LeanPcs.Complete.gOf r.2) r.1.root r.1.choice := by
  obtain ⟨root, q, hcs, hr⟩ := expI_tail hfv hfc hv a Q hQ hQs r hr
  set g := LeanPcs.Complete.gOf r.2
  obtain ⟨-, hev⟩ := bridge g (tailG fwdF wit c bytecode shape root q.1) q.2 r hr
  obtain ⟨t, ht⟩ := hev (LeanPcs.Complete.gOf_agrees r.2)
  rw [evalAt_tailG _ _ _ _ _ _ _ (hv root)] at ht
  have hr1 : r.1 = Id.run (tailG (permOf g) wit c bytecode shape root q.1) := ht.symm
  obtain ⟨hroot, hch⟩ := tailG_root_choice (permOf g) wit c bytecode shape root q.1
  rw [← hr1] at hroot hch
  rw [hch] at hs ⊢
  rw [hroot]
  by_contra hb
  rcases hacc g root q.1 hs hb hcs with h | ⟨k, hk⟩
  · rw [← hr1, hf] at h
    cases h
  · exact hn k (hr1 ▸ hk)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 600 in
/-- **The residual.** A choice in scope rejected with no opening refused has probability at most the bound of the
poles. -/
theorem residual_le (hacc : TailAccepts m c bytecode shape wit) (hbad : BadBound m c bytecode shape wit)
    (hfv : Spec.LeanPcs.ValidSize m.fixedShape) (hfc : LeanPcs.Zk.Masked.Calls.commitCost m.fixedShape ≤ 2 ^ 40)
    (hv : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s)
    (a : Root → Rpm.Comp Choice) (Q : ℕ) (hQ : Budget a Q) (hQs : Q < 2 ^ 200) :
    Rpm.Pr (Rpm.run (expI m c bytecode shape wit a))
        (fun o ↦ InScope m o.choice ∧ o.verdict = false ∧ ∀ k, ¬ Refused k o) ≤
      ((Q : ℚ) + 2 ^ 34) / 2 ^ 160 + ((Q : ℚ) + 2 ^ 34) ^ 2 / 2 ^ 316 := by
  have h1 := PcsUse.ofReal_Pr_run_eq (expI m c bytecode shape wit a)
    (fun o ↦ InScope m o.choice ∧ o.verdict = false ∧ ∀ k, ¬ Refused k o)
  have h2 : Pr{let o ← PcsUse.runFrom (expI m c bytecode shape wit a) []}[InScope m o.choice ∧ o.verdict = false ∧
        ∀ k, ¬ Refused k o] ≤
      Pr{let r ← (simulateQ Common.lazyRandomPermutationOracles
        (Rpm.toOracleComp (expI m c bytecode shape wit a))).run []}[InScope m r.1.choice ∧
          PoleAt wit c bytecode shape (LeanPcs.Complete.gOf r.2) r.1.root r.1.choice] := by
    unfold PcsUse.runFrom
    rw [StateT.run'_eq, prEvent_map]
    exact LeanPcs.Zk.prEvent_mono_of_support _ _ _ fun r hr ⟨hs, hf, hn⟩ ↦
      ⟨hs, pole_of_rejected hacc hfv hfc hv a Q hQ hQs r hr hs hf hn⟩
  have h3 := hbad a Q hQ hQs
  rw [← h1] at h2
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans h3)
  exact_mod_cast h4

end Pi1.Proof.Game

end
