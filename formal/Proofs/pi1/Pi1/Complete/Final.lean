-- New here: π1-rec4's completeness, assembled from the deterministic core and the degenerate challenges' bound.
module

public import Pi1.Complete.Phase.Glue
public import Pi1.Complete.Glue.Placed
public import Pi1.Complete.Bad.Y
public import Pi1.Complete.Bad.Chain.Cost
public import Pi1.Complete.Bad.Bus.Keyed
public import Pi1.Complete.Bad.Bus.First
public import Pi1.Complete.Core.Rel.Assemble.Final

/-!
# π1-rec4's completeness

The deterministic core holds off the glue's degenerate challenges (`Glue.Bad`: a degenerate `β`, `Glue.BadBetaAt`, or a
point `t` at which `y_0(t)` is `t` or Flock's point's first coordinate, `Glue.BadYAt`; `Glue.coreFacts_of_rel`). Their
probability is within `badBound2`, the charge `Security.Pi1.completenessBound` makes (**`badBound2_glue`**): on every
outcome a degenerate choice leaves a bad edge (**`hits_glue`**) among

* the `β` edges (`Bad.BetaEdge`, at most `2^1438` outputs an input): the honest bus draw is bound to the honest trace
  up to a binding collision (`Bad.busBound_of`, from `TreeFirst`), the honest bus draw being the run's
  (`busAt_of_stagesA`);
* the `y` edges (`BadYBound`: their set, at most `2^1437 + L · 2^1281` a call, `L` the older edges, with a degenerate
  `t` leaving one of them or a collision; `badYBound`, `Bad.yEdges_exist`);
* the collisions (`Bad.BindColl`, `Bad.CapChain`),

whose union is sparse with `2^1439 + L · 2^1283`, so that the fresh edges' bound charges at most `badBound2`.
**`completeness_final`**: `Security.Pi1.Completeness` from the relations at `t` (`RelationsAtT`) and the tree's calls
first answered before the bus draw (`TreeFirst`); both are proved (`Core.Assemble.relationsAtT`, `treeFirst`):
**`completeness : Security.Pi1.Completeness`**.
-/

@[expose] public section

set_option exponentiation.threshold 2048

namespace Pi1.Complete

open OracleComp OracleSpec Common LeanVM.Semantics LeanPcs.Complete
open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1 Pi1.Complete.Bad

/-- **The honest bus draw at `g` is the run's**: the stages to the bus draw give `busAt`'s trace and challenges. -/
theorem busAt_of_stagesA {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}
    (a : Glue.StagesA g deployment choice) : busAt g deployment choice = some (a.trace, a.bus) := by
  have h1 : Id.run (LeanPcs.Prover.commit (M := Id) g (c1Shape a.trace.shape) (c1Words a.trace (qflockOf a.trace))) =
      some a.c1 := a.hc1
  have h2 : Id.run (LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
      (setupWords deployment.program deployment.shape)) = some a.f := a.hf
  have h3 : Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) deployment.shape deployment.programIv choice.publicInput
      a.f.commitment) = a.seed := a.hseed
  have h4 : Id.run ((busDrawW (m := Id) (fun x ↦ pure (g x)) a.trace a.c1.commitment).run
      (KeccakChannel.writer a.seed)) = (a.bus, a.cA) := a.hA
  have hs : startAt g deployment choice a.trace = some (a.c1, a.f.commitment, a.seed) := by
    unfold startAt
    rw [h1, h2]
    dsimp only
    rw [h3]
  unfold busAt
  rw [show traceAt deployment choice = some a.trace from a.htrace]
  simp only [Option.bind_eq_bind, Option.bind_some, hs, h4, Option.pure_def]

/-- **The `y` edges**: a set of bad edges for each deployment, sparse with `2^1437 + L · 2^1281`, such that
on every outcome in scope a degenerate point draw for the slots (`Glue.BadYAt`) leaves one of them or a collision
(`BindColl`, `CapChain`). -/
def BadYBound : Prop :=
  ∃ YEdge : Deployment → EdgeBad, (∀ d, SparseLen (YEdge d) fun L ↦ 2 ^ 1437 + L * 2 ^ 1281) ∧
    HitsD Glue.BadYAt fun d E x y ↦ YEdge d E x y ∨ BindColl E x y ∨ CapChain E x y

/-- **The bad edges of a deployment**: `β` edges at the bus draw's binding, the `y` edges, the collisions. -/
def glueEdge (YEdge : Deployment → EdgeBad) (d : Deployment) : EdgeBad := fun E x y ↦
  BetaEdge (bind d) d.program E x y ∨ YEdge d E x y ∨ BindColl E x y ∨ CapChain E x y

/-- **A degenerate choice leaves a bad edge**: a `β` edge or a collision from the bus draw's binding, a `y` edge or a
collision from `BadYBound`'s hits. -/
theorem hits_glue (hfirst : TreeFirst) {YEdge : Deployment → EdgeBad}
    (hY : HitsD Glue.BadYAt fun d E x y ↦ YEdge d E x y ∨ BindColl E x y ∨ CapChain E x y) :
    HitsD Glue.Bad (glueEdge YEdge) := by
  intro deployment hd adversary Q hQ hQs r hr hv hbad
  rcases hbad with ⟨a, hB⟩ | hy
  · have hb := busAt_of_stagesA a
    rcases busBound_of hfirst deployment hd adversary Q hQ hQs r hr hv a.trace a.bus hb with
      hc | ⟨A, x, y, E', hr2, hx, ⟨trace', hbind, hbeq⟩, hy⟩
    · exact SomeBad.mono (fun _ _ _ h ↦ Or.inr (Or.inr (Or.inl h))) hc
    · rw [hr2]
      refine someBad_of_split A (Or.inl ⟨hx, trace', hbind, ?_⟩)
      rw [hy, hbeq]
      exact mem_betaPairs ((pulledSmall deployment hd).2 r.1.choice hv a.trace (busAt_trace hb)) hB
  · exact SomeBad.mono (fun _ _ _ h ↦ Or.inr h)
      (hY deployment hd adversary Q hQ hQs r hr hv hy)

/-- The bad edges are sparse with `2^1439 + L · 2^1283`. -/
theorem sparse_glueEdge {YEdge : Deployment → EdgeBad} (hYs : ∀ d, SparseLen (YEdge d) fun L ↦ 2 ^ 1437 + L * 2 ^ 1281)
    (d : Deployment) : SparseLen (glueEdge YEdge d) fun L ↦ 2 ^ 1439 + L * 2 ^ 1283 := by
  refine ((sparse_betaEdge (bind d) d.program).len.or ((hYs d).or (sparseLen_bindColl.or sparseLen_capChain))).mono
    fun L ↦ ?_
  have h1 : (2 : ℕ) ^ 1438 + 2 ^ 1437 + 2 ^ 1088 ≤ 2 ^ 1439 := by norm_num
  have h2 : (2 : ℕ) ^ 1281 + (2 ^ 1282 + 2 ^ 1089) + 2 ^ 1088 ≤ 2 ^ 1283 := by norm_num
  calc 2 ^ 1438 + (2 ^ 1437 + L * 2 ^ 1281 + (L * (2 ^ 1282 + 2 ^ 1089) + (L + 1) * 2 ^ 1088))
      = (2 ^ 1438 + 2 ^ 1437 + 2 ^ 1088) + L * (2 ^ 1281 + (2 ^ 1282 + 2 ^ 1089) + 2 ^ 1088) := by ring
    _ ≤ 2 ^ 1439 + L * 2 ^ 1283 := add_le_add h1 (Nat.mul_le_mul_left L h2)

/-- **The glue's degenerate challenges are within `badBound2`**, given the tree's calls first answered before the bus
draw and the `y` edges. -/
theorem badBound2_glue (hfirst : TreeFirst) (hy : BadYBound) : BadBound Glue.Bad badBound2 := by
  obtain ⟨YEdge, hYs, hYh⟩ := hy
  refine BadBound.mono (badBoundCol_le_badBound2 (k := 2 ^ 1283) le_rfl) ?_
  intro deployment hd adversary Q hQ hQs
  refine le_trans ?_ (fresh_le_badBoundCol (Q := Q) (C := 2 ^ 34) (k := 2 ^ 1283) le_rfl)
  refine le_trans (LeanPcs.Zk.prEvent_mono_of_support _ _ _ fun r hr h ↦
    hits_glue hfirst hYh deployment hd adversary Q hQ hQs r hr h.1 h.2) ?_
  have hmono : Monotone fun L ↦ 2 ^ 1439 + L * 2 ^ 1283 :=
    fun a b h ↦ Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  refine Pr_someBad_le_len (sparse_glueEdge hYs deployment) hmono _ (expCost deployment hd adversary Q hQ) [] ?_
    (fun h ↦ h)
  have : (2 : ℕ) ^ 200 + 2 ^ 34 < 2 ^ 255 := by norm_num
  simp only [List.length_nil, zero_add]
  omega

/-- **The `y` edges exist** (`Bad.yEdges_exist`). -/
theorem badYBound : BadYBound := yEdges_exist

/-- **π1-rec4's completeness** (`Security.Pi1.Completeness`), from the relations at `t` and the tree's calls first
answered before the bus draw. -/
theorem completeness_final (hrel : Core.RelationsAtT) (hfirst : TreeFirst) : Security.Pi1.Completeness :=
  completeness_of_coreFacts (Glue.coreFacts_of_rel hrel) (badBound2_glue hfirst badYBound)

/-- **π1-rec4's completeness from the relations at `t`** (`TreeFirst` proved: `treeFirst`). -/
theorem completeness_of_rel (hrel : Core.RelationsAtT) : Security.Pi1.Completeness :=
  completeness_final hrel treeFirst

/-- **π1-rec4's completeness** (`Security.Pi1.Completeness`), no hypothesis left: the relations at `t` hold
(`Core.Assemble.relationsAtT`). -/
theorem completeness : Security.Pi1.Completeness := completeness_of_rel Core.Assemble.relationsAtT

end Pi1.Complete

end

/-- info: 'Pi1.Complete.busAt_of_stagesA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.busAt_of_stagesA

/-- info: 'Pi1.Complete.hits_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.hits_glue

/-- info: 'Pi1.Complete.badBound2_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.badBound2_glue

/-- info: 'Pi1.Complete.badYBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.badYBound

/-- info: 'Pi1.Complete.completeness_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.completeness_final

/-- info: 'Pi1.Complete.completeness_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.completeness_of_rel

/-- info: 'Pi1.Complete.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.completeness
