-- New here: the forward calls a run of coins and forward calls makes are edges of its final edges (after
-- `Membership.Completeness.bridge`).
module

public import Pi1.Complete.Residual

/-!
# The honest run's forward calls are recorded

A computation of coins and forward calls (`Membership.Completeness.FComp`) run against the lazily sampled permutation
is its run at any function `g` agreeing with the final edges (`Membership.Completeness.bridge`). Its **forward inputs
at `g`** (`fwdLog g c t`: the points `π` is called at along that run, its coins off the tape `t`) are moreover all
answered by the final edges with `g`'s values (**`bridge_log`**). They compose along sequencing (`fwdLog_bind`).

For π1's experiment (**`tail_recorded`**): on every outcome of the simulated experiment (`simI`), the honest tail at
the final edges' function `gOf r.2` (its setup commitment the one made there) is the outcome, and every forward input
of it is an edge of the final edges, `(x, gOf r.2 x) ∈ r.2`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM.Semantics
open LeanVM.Parameters Spec Spec.Pi1 Security.Pi1
open Membership.Completeness (FComp FQuery fixedH evalAt embed fwdF evalAt_bind evalAt_fwdF embed_pure embed_bind)

/-! ## Forward inputs -/

/-- **The forward inputs of a computation at `g`**, its coins off the tape `t` (as `evalAt g`): every point `π` is
called at along the run, in order. -/
def fwdLog (g : KeccakState → KeccakState) {α : Type} : FComp α → List ℕ → List KeccakState
  | .pure _, _ => []
  | .query (.coin n) k, t => fwdLog g (k ⟨t.headD 0 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) t.tail
  | .query (.fwd x) k, t => x :: fwdLog g (k (g x)) t

/-- `evalAt` of a pure computation. -/
theorem evalAt_run_pure (g : KeccakState → KeccakState) {α : Type} (a : α) (t : List ℕ) :
    (evalAt g (Rpm.Free.pure a : FComp α)).run t = (a, t) := rfl

/-- **Forward inputs along sequencing**: those of the first computation, then those of the continuation at its value
and tape. -/
theorem fwdLog_bind (g : KeccakState → KeccakState) {α β : Type} :
    ∀ (c : FComp α) (f : α → FComp β) (t : List ℕ),
      fwdLog g (c >>= f) t = fwdLog g c t ++ fwdLog g (f ((evalAt g c).run t).1) ((evalAt g c).run t).2
  | .pure a, f, t => by
    show fwdLog g (f a) t = [] ++ fwdLog g (f a) t
    rw [List.nil_append]
  | .query (.coin n) k, f, t => by
    show fwdLog g (k ⟨t.headD 0 % (n + 1), _⟩ >>= f) t.tail = _
    rw [fwdLog_bind g _ f t.tail]
    rfl
  | .query (.fwd x) k, f, t => by
    show x :: fwdLog g (k (g x) >>= f) t = _
    rw [fwdLog_bind g _ f t]
    rfl

/-- A forward input of the first computation is one of the sequence. -/
theorem mem_fwdLog_bind_left (g : KeccakState → KeccakState) {α β : Type} {c : FComp α} {f : α → FComp β}
    {t : List ℕ} {x : KeccakState} (h : x ∈ fwdLog g c t) : x ∈ fwdLog g (c >>= f) t := by
  rw [fwdLog_bind]
  exact List.mem_append_left _ h

/-- A forward input of the continuation, at the first computation's value and tape, is one of the sequence. -/
theorem mem_fwdLog_bind_right (g : KeccakState → KeccakState) {α β : Type} {c : FComp α} {f : α → FComp β}
    {t t' : List ℕ} {a : α} (hc : (evalAt g c).run t = (a, t')) {x : KeccakState} (h : x ∈ fwdLog g (f a) t') :
    x ∈ fwdLog g (c >>= f) t := by
  rw [fwdLog_bind, hc]
  exact List.mem_append_right _ h

/-- A map has the forward inputs of the mapped computation. -/
theorem fwdLog_map (g : KeccakState → KeccakState) {α β : Type} (f : α → β) (c : FComp α) (t : List ℕ) :
    fwdLog g (f <$> c) t = fwdLog g c t := by
  rw [map_eq_bind_pure_comp, fwdLog_bind]
  show fwdLog g c t ++ [] = fwdLog g c t
  rw [List.append_nil]

/-- One forward call. -/
theorem fwdLog_fwdF (g : KeccakState → KeccakState) (x : KeccakState) (t : List ℕ) :
    fwdLog g (fwdF x) t = [x] := rfl

/-! ## The bridge with its forward inputs -/

/-- **A run of a computation of coins and forward calls is its value at a function agreeing with the final edges, and
its forward inputs there are answered by the final edges.** -/
theorem bridge_log {α : Type} (g : KeccakState → KeccakState) :
    ∀ (c : FComp α) (E : PcsUse.Edges) (r : α × PcsUse.Edges),
      r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp (embed c))).run E) →
      (∀ x y, Common.forwardLookup r.2 x = some y → g x = y) →
      ∃ t : List ℕ, ((evalAt g c).run t).1 = r.1 ∧
        ∀ x ∈ fwdLog g c t, Common.forwardLookup r.2 x = some (g x)
  | .pure a, E, r, hr, _ => by
    have h0 : Rpm.toOracleComp (embed (Rpm.Free.pure a : FComp α)) = pure a := rfl
    rw [h0] at hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨[], rfl, fun x hx ↦ by simp [fwdLog] at hx⟩
  | .query (.coin n) k, E, r, hr, hg => by
    have e : Rpm.toOracleComp (embed (Rpm.Free.query (FQuery.coin n) k)) =
        liftM (Common.RandomPermutationOracles.query (.inl n)) >>= fun u ↦ Rpm.toOracleComp (embed (k u)) := by
      rw [Membership.Completeness.toOracleComp_embed_query]; rfl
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
    obtain ⟨t, ht, hlog⟩ := bridge_log g (k s.1) E r hr hg
    have hv : (⟨s.1.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = s.1 :=
      Fin.ext (Nat.mod_eq_of_lt s.1.isLt)
    refine ⟨s.1.val :: t, ?_, ?_⟩
    · show ((fixedH g (.coin n) >>= fun r ↦ evalAt g (k r)).run (s.1.val :: t)).1 = r.1
      simp only [fixedH, StateT.run_bind, List.headD_cons, List.tail_cons]
      show ((evalAt g (k ⟨s.1.val % (n + 1), _⟩)).run t).1 = r.1
      rw [hv]
      exact ht
    · intro x hx
      have hx' : x ∈ fwdLog g (k ⟨s.1.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) t := hx
      rw [hv] at hx'
      exact hlog x hx'
  | .query (.fwd x) k, E, r, hr, hg => by
    have e : Rpm.toOracleComp (embed (Rpm.Free.query (FQuery.fwd x) k)) =
        liftM (Common.RandomPermutationOracles.query (.inr (.forward x))) >>= fun u ↦
          Rpm.toOracleComp (embed (k u)) := by
      rw [Membership.Completeness.toOracleComp_embed_query]; rfl
    rw [e] at hr
    simp only [simulateQ_bind, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hr
    obtain ⟨s, hs, hr⟩ := hr
    obtain ⟨-, hlook⟩ := LeanPcs.Complete.forward_step x E s hs
    obtain ⟨hext2, -⟩ := Membership.Completeness.bridge g (k s.1) s.2 r hr
    have hx : Common.forwardLookup r.2 x = some s.1 := hext2 x s.1 hlook
    have hgx : g x = s.1 := hg x s.1 hx
    obtain ⟨t, ht, hlog⟩ := bridge_log g (k s.1) s.2 r hr hg
    refine ⟨t, ?_, ?_⟩
    · show ((fixedH g (.fwd x) >>= fun r ↦ evalAt g (k r)).run t).1 = r.1
      simp only [fixedH, StateT.run_bind]
      show ((evalAt g (k (g x))).run t).1 = r.1
      rw [hgx]
      exact ht
    · intro z hz
      have hz' : z ∈ x :: fwdLog g (k (g x)) t := hz
      rw [hgx] at hz'
      rcases List.mem_cons.mp hz' with rfl | hz'
      · rw [hx, hgx]
      · exact hlog z hz'

/-! ## Edges -/

/-- A forward answer of the edges is one of their edges. -/
theorem mem_of_forwardLookup : ∀ (E : PcsUse.Edges) (x y : KeccakState),
    Common.forwardLookup E x = some y → (x, y) ∈ E
  | [], _, _, h => by simp [Common.forwardLookup] at h
  | (a, b) :: E, x, y, h => by
    simp only [Common.forwardLookup] at h
    split_ifs at h with hax
    · cases h
      subst hax
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_forwardLookup E x y h)

/-! ## The experiment's honest tail -/

/-- **On every outcome of the simulated experiment**, at the final edges' function `g = gOf r.2`, the setup committed
at `g` is some commitment `cs`, the outcome is the honest tail at `g` with that setup commitment and the outcome's
choice, and every forward input of the honest tail (as forward calls, `tailG fwdF`) at `g` is an edge of the final
edges. -/
theorem tail_recorded (deployment : Deployment) (hd : deployment.shape ∈ shapes)
    (adversary : CompletenessAdversary) (Q : Nat) (hQ : Within adversary Q) (hQs : Q < 2 ^ 200)
    (r : IOut × PcsUse.Edges) (hr : r ∈ support (simI deployment adversary)) :
    ∃ cs : LeanPcs.Prover.Committed (setupShape deployment.shape),
      Id.run (LeanPcs.Prover.commit (M := Id) (LeanPcs.Complete.gOf r.2) (setupShape deployment.shape)
        (setupWords deployment.program deployment.shape)) = some cs ∧
      r.1 = Id.run (tailG (m := Id) (fun x ↦ pure (LeanPcs.Complete.gOf r.2 x)) deployment cs.commitment r.1.choice) ∧
      ∃ t : List ℕ, ∀ x ∈ fwdLog (LeanPcs.Complete.gOf r.2) (tailG fwdF deployment cs.commitment r.1.choice) t,
        (x, LeanPcs.Complete.gOf r.2 x) ∈ r.2 := by
  unfold simI at hr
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
  obtain ⟨-, hsev⟩ := Membership.Completeness.bridge g (setupF deployment) [] p hp
  have hcost := fun c ↦ (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hQ c)
  have hlen : p.2.length + Q < 2 ^ 255 := by
    have := (shapes_facts _ hd).2.2.1
    simp only [List.length_nil, zero_add] at hlen1
    omega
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
    obtain ⟨hext3, -⟩ := Membership.Completeness.bridge g (tailG fwdF deployment c q.1) q.2 r hr
    have hc : c = cs.commitment := by
      have := hsetup q hext2 hext3
      rw [hp1] at this
      exact Option.some.inj this
    subst hc
    obtain ⟨t, ht, hlog⟩ := bridge_log g (tailG fwdF deployment cs.commitment q.1) q.2 r hr hg
    rw [evalAt_tailG] at ht
    have hr1 : r.1 = Id.run (tailG (m := Id) (fun x ↦ pure (g x)) deployment cs.commitment q.1) := ht.symm
    have hch : r.1.choice = q.1 := by rw [hr1]; exact tailG_choice _ _ _ _
    refine ⟨cs, hcs, ?_, t, ?_⟩
    · rw [hch]; exact hr1
    · intro x hx
      rw [hch] at hx
      exact mem_of_forwardLookup r.2 x (g x) (hlog x hx)

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.fwdLog_bind' does not depend on any axioms -/
#guard_msgs in #print axioms Pi1.Complete.Bad.fwdLog_bind

/-- info: 'Pi1.Complete.Bad.bridge_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.bridge_log

/-- info: 'Pi1.Complete.Bad.tail_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.tail_recorded
