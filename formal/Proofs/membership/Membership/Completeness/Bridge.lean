-- New here, after leanVM's `LeanPcs.Complete.fwdOnly_eval` (`LeanVM/Pcs/Complete/ExpReplay.lean`), with coins.
module

public import Membership.Completeness.Accept
public import LeanVM.Pcs.Complete.ExpTools
public import PcsUse.Run

/-!
# A run against the lazy permutation is a run at a function

A computation that asks coins and forward calls of the permutation only (`FComp`, embedded in the model by `embed`),
run against the lazily sampled permutation from edges `E`: every outcome keeps `E`'s answers, and its value is the
computation's value at any function `g` that agrees with the final edges, its coins read off some tape
(`evalAt g`, in `StateT (List ℕ) Id`): **`bridge`**. The model's interpretation at a function is a monad morphism,
so the membership prover's and verifier's specifications evaluate there to themselves over `pure ∘ g`
(`Natural.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Membership.Completeness

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics Spec

/-! ## Coins and forward calls -/

/-- A query of a computation with no inverse call: a coin of `n`, or `π x`. -/
inductive FQuery where
  | coin (n : ℕ)
  | fwd (x : KeccakState)

/-- Its answers. -/
@[reducible] def FQuery.Answer : FQuery → Type
  | .coin n => Fin (n + 1)
  | .fwd _ => KeccakState

/-- **Computations of coins and forward calls.** -/
abbrev FComp := Rpm.Free FQuery FQuery.Answer

/-- The queries as the model's. -/
def FQuery.toRpm : (q : FQuery) → Rpm.Comp q.Answer
  | .coin n => Rpm.Free.ask (Rpm.Query.coin n)
  | .fwd x => Rpm.queryPermutation x

/-- **The embedding into the model.** -/
def embed {α : Type} (c : FComp α) : Rpm.Comp α := c.interp FQuery.toRpm

/-- The answers at a function `g`, the coins read off a tape (`0` past its end). -/
def fixedH (g : KeccakState → KeccakState) : (q : FQuery) → StateT (List ℕ) Id q.Answer
  | .coin n => fun t ↦ (⟨t.headD 0 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, t.tail)
  | .fwd x => pure (g x)

/-- **A computation at a function `g`**, its coins off a tape. -/
def evalAt {α : Type} (g : KeccakState → KeccakState) (c : FComp α) : StateT (List ℕ) Id α := c.interp (fixedH g)

/-! ## The bridge -/

theorem toOracleComp_embed_query {α : Type} (q : FQuery) (k : q.Answer → FComp α) :
    Rpm.toOracleComp (embed (Rpm.Free.query q k)) =
      Rpm.toOracleComp (FQuery.toRpm q) >>= fun r ↦ Rpm.toOracleComp (embed (k r)) := by
  simp only [embed, Rpm.Free.interp_query, Rpm.toOracleComp_bind]

/-- **A run of a computation of coins and forward calls is its value at a function agreeing with the final edges.** -/
theorem bridge {α : Type} (g : KeccakState → KeccakState) :
    ∀ (c : FComp α) (E : PcsUse.Edges) (r : α × PcsUse.Edges),
      r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (embed c))).run E) →
      LeanPcs.Complete.Ext E r.2 ∧
        ((∀ x y, Common.forwardLookup r.2 x = some y → g x = y) → ∃ t : List ℕ, ((evalAt g c).run t).1 = r.1)
  | .pure a, E, r, hr => by
    have h0 : Rpm.toOracleComp (embed (Rpm.Free.pure a : FComp α)) = pure a := rfl
    rw [h0] at hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨LeanPcs.Complete.Ext.refl _, fun _ ↦ ⟨[], rfl⟩⟩
  | .query (.coin n) k, E, r, hr => by
    have e : Rpm.toOracleComp (embed (Rpm.Free.query (FQuery.coin n) k)) =
        liftM (Common.RandomPermutationOracles.query (.inl n)) >>= fun u ↦ Rpm.toOracleComp (embed (k u)) := by
      rw [toOracleComp_embed_query]; rfl
    rw [e] at hr
    simp only [simulateQ_bind, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hr
    obtain ⟨s, hs, hr⟩ := hr
    have hs2 : s.2 = E := by
      simp only [Common.lazyRandomPermutationOracles] at hs
      simp at hs
      obtain ⟨u, rfl⟩ := hs
      rfl
    rw [hs2] at hr
    obtain ⟨hext, heval⟩ := bridge g (k s.1) E r hr
    refine ⟨hext, fun hg ↦ ?_⟩
    obtain ⟨t, ht⟩ := heval hg
    refine ⟨s.1.val :: t, ?_⟩
    have hv : (⟨s.1.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = s.1 :=
      Fin.ext (Nat.mod_eq_of_lt s.1.isLt)
    show ((fixedH g (.coin n) >>= fun r ↦ evalAt g (k r)).run (s.1.val :: t)).1 = r.1
    simp only [fixedH, StateT.run_bind, List.headD_cons, List.tail_cons]
    show ((evalAt g (k ⟨s.1.val % (n + 1), _⟩)).run t).1 = r.1
    rw [hv]
    exact ht
  | .query (.fwd x) k, E, r, hr => by
    have e : Rpm.toOracleComp (embed (Rpm.Free.query (FQuery.fwd x) k)) =
        liftM (Common.RandomPermutationOracles.query (.inr (.forward x))) >>= fun u ↦
          Rpm.toOracleComp (embed (k u)) := by
      rw [toOracleComp_embed_query]; rfl
    rw [e] at hr
    simp only [simulateQ_bind, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hr
    obtain ⟨s, hs, hr⟩ := hr
    obtain ⟨hext1, hlook⟩ := LeanPcs.Complete.forward_step x E s hs
    obtain ⟨hext2, heval⟩ := bridge g (k s.1) s.2 r hr
    refine ⟨hext1.trans hext2, fun hg ↦ ?_⟩
    have hgx : g x = s.1 := hg x s.1 (hext2 x s.1 hlook)
    obtain ⟨t, ht⟩ := heval hg
    refine ⟨t, ?_⟩
    show ((fixedH g (.fwd x) >>= fun r ↦ evalAt g (k r)).run t).1 = r.1
    simp only [fixedH, StateT.run_bind]
    show ((evalAt g (k (g x))).run t).1 = r.1
    rw [hgx]
    exact ht

end Membership.Completeness

/-- info: 'Membership.Completeness.bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.bridge

end
