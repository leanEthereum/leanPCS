module

public import PcsUse.Zk.Layouts
public import LeanVM.Pcs.Zk.ExistsData
public import LeanVM.Pcs.Zk.FirstMessage
public import LeanVM.Pcs.Zk.Step.M1Leaf
public import LeanVM.Pcs.Zk.Step.M2Rows
public import LeanVM.Pcs.Zk.Step.LeafEnv
public import LeanVM.Pcs.Zk.Stop.IdealEvent

/-!
# leanPCS's own layout is a masked layout

`leanPcsLayout`: leanPCS's zero-knowledge layout (`LeanPcs.Zk.table`, `LeanPcs.Zk.point`,
`LeanPcs.Zk.hides`, at the shapes of `ZkValid`) as a `ZkLayout`, its `good` challenges and bounds
those of the vendored proof (`LeanVM/Pcs/Zk/AlgFacts.lean`, `Stop/IdealEvent.lean`). Its facts
(`leanPcs_facts`, `leanPcs_m2`, `leanPcs_rare`) are the vendored proof's lemmas, so the
hypotheses of `zeroKnowledge_holds` hold of at least one layout, and the generalized proof
specializes to leanPCS's (`leanPcs_zeroKnowledge`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

open LeanVM LeanVM.Parameters LeanVM.Protocol
open OracleComp OracleSpec
open scoped ENNReal

/-- Challenges as the vendored proof's. -/
def Level0Coins.toZk (c : Level0Coins) : LeanPcs.Zk.Level0Coins := ⟨c.epsilon, c.alphas, c.queries⟩

/-- The vendored proof's challenges as ours. -/
def Level0Coins.ofZk (c : LeanPcs.Zk.Level0Coins) : Level0Coins := ⟨c.epsilon, c.alphas, c.queries⟩

/-- **leanPCS's zero-knowledge layout** as a masked layout. -/
@[instance_reducible]
noncomputable def leanPcsLayout : ZkLayout where
  Valid := ZkValid
  decValid _ _ := inferInstance
  valid_zk h := h
  dataLen n := 2 ^ n
  table := LeanPcs.Zk.table
  table_add := LeanPcs.Zk.table_add
  point := LeanPcs.Zk.point
  hides := LeanPcs.Zk.hides
  value data p := evalWords data p.toList
  rowBlock := List.take 17
  oodOk _ := True
  good n logInvRate p z c := LeanPcs.Zk.good n logInvRate p z c.toZk
  goodError := 69 / 2 ^ 192 + 1024 / 2 ^ 256
  leafError := 2 ^ 36 / 2 ^ 192
  goodError_nonneg := by positivity
  leafError_nonneg := by positivity

section Facts

attribute [local instance] leanPcsLayout

/-- The vendored proof's invisible tables are invisible. -/
theorem invisible_of_zk {m logInvRate : Nat} {point oodPoint : List E} {coins : Level0Coins}
    {table : Vector K (2 ^ m)}
    (h : LeanPcs.Zk.Invisible m logInvRate point oodPoint coins.toZk table) :
    Invisible m logInvRate point oodPoint coins table :=
  ⟨h.rounds, h.folded, h.rows, h.ood⟩

/-- **The algebra of leanPCS's layout**, from the vendored proof's `algFacts'`, `free_family`,
`exists_masks_firstMessage` and `hides_hidingPoint`. -/
theorem leanPcs_facts : ZkLayoutFacts where
  layoutEval hv data masks p := LeanPcs.Zk.algFacts'.layoutEval _ _ hv data masks p
  hides_of_good h := h.1
  existsHiding {n _} hv := ⟨LeanPcs.Zk.hidingPoint n, LeanPcs.Zk.hides_hidingPoint (by
    have := hv.2; simp only [Zk.minVariables] at this; omega)⟩
  existsData _ p hp value := LeanPcs.Zk.algFacts'.existsData _ p hp value
  existsOodMask hv z hlen hall data := LeanPcs.Zk.algFacts'.existsOodMask _ _ hv z hlen hall data
  cancel hv p z coins hgood data hdata := by
    obtain ⟨masks, h⟩ := LeanPcs.Zk.algFacts'.cancel _ _ hv p z coins.toZk hgood data hdata
    exact ⟨masks, invisible_of_zk h⟩
  moveBlock hv p z coins leaf hgood hleaf hq block hblock := by
    obtain ⟨masks, h, hb⟩ :=
      LeanPcs.Zk.algFacts'.moveBlock _ _ hv p z coins.toZk leaf hgood hleaf hq block hblock
    exact ⟨masks, invisible_of_zk h, hb⟩
  freeRows hv x hx := LeanPcs.Zk.free_family hv x hx
  oodOk_of_good _ := trivial
  firstMessage hv p z hlen hood _ ε hε c := LeanPcs.Zk.exists_masks_firstMessage hv p z hlen hood ε hε c

/-- **Two planted leaves of leanPCS's layout are equal rarely**, the vendored `plantedCollide_le`. -/
theorem leanPcs_m2 : ZkLayoutM2 where
  plantedCollide hv data := LeanPcs.Zk.plantedCollide_le hv data

/-! ## The ideal opening, as the vendored proof's -/

theorem idealPoint_eq (m : Nat) : ∀ k, idealPoint m k = LeanPcs.Zk.idealPoint m k
  | 0 => rfl
  | k + 1 => by simp only [idealPoint, LeanPcs.Zk.idealPoint, idealPoint_eq m k]

/-- The ideal opening is the vendored proof's, its challenges read as ours. -/
theorem idealOpening_eq_zk {n : Nat} (B : Vector E n → List E → Level0Coins → Prop)
    (choose : List E → Vector E n × E) (queries : ProbComp (List Nat)) :
    idealOpening B choose queries =
      LeanPcs.Zk.idealOpening (fun p z c ↦ B p z (Level0Coins.ofZk c)) choose queries := by
  simp only [idealOpening, LeanPcs.Zk.idealOpening, idealDraws, LeanPcs.Zk.idealDraws,
    idealPoint_eq, map_bind, map_pure]
  rfl

theorem stopView_iff {coins c : Level0Coins} :
    StopView coins c ↔ LeanPcs.Zk.StopView coins.toZk c.toZk := by
  unfold StopView LeanPcs.Zk.StopView
  rcases coins with ⟨e, a, q⟩
  rcases c with ⟨e', a', q'⟩
  simp only [Level0Coins.toZk, Level0Coins.mk.injEq, LeanPcs.Zk.Level0Coins.mk.injEq]
  exact Iff.rfl

theorem goodStop_iff {n logInvRate : Nat} {p : Vector E n} {z : List E} {c : Level0Coins} :
    goodStop n logInvRate p z c ↔ LeanPcs.Zk.goodStop n logInvRate p z c.toZk := by
  constructor
  · rintro ⟨coins, hc, hg⟩
    exact ⟨coins.toZk, hc, hg⟩
  · rintro ⟨coins, hc, hg⟩
    exact ⟨Level0Coins.ofZk coins, hc, hg⟩

theorem toZk_ofZk (c : LeanPcs.Zk.Level0Coins) : (Level0Coins.ofZk c).toZk = c := rfl

/-- **A view in `LeafOpen` is in the vendored proof's `LeafOpen`**: a challenge made not good by a
leaf makes the out-of-domain point a zero of that leaf's lane (`good_queries`). -/
theorem leafOpen_zk {n logInvRate : Nat} {p : Vector E n} {z : List E} {c : Level0Coins}
    (h : LeafOpen n logInvRate p z c) : LeanPcs.Zk.LeafOpen n logInvRate p z c.toZk := by
  rcases h with h | ⟨coins, hcomp, hgood, leaf, hleaf, h⟩
  · exact .inl (fun h' ↦ h (goodStop_iff.mpr h'))
  · refine .inr ?_
    have hq : coins.queries = c.queries := hcomp.2.1
    by_cases hlen : c.queries.length + 3 ≤ 2 ^ LeanPcs.Zk.lowBits
    · refine .inr ⟨leaf, hleaf, ?_⟩
      rcases h with h | h
      · refine .inl (Classical.byContradiction fun hz ↦ h ?_)
        exact LeanPcs.Zk.good_queries (coins := coins.toZk) hgood [leaf]
          (by simp [LeanPcs.Zk.lowBits]) hz
      · refine .inr (Classical.byContradiction fun hz ↦ h ?_)
        have hl : (otherRows (n - 4 + logInvRate) leaf coins.queries).length ≤
            coins.queries.length := List.length_filter_le _ _
        exact LeanPcs.Zk.good_queries (coins := coins.toZk) hgood
          (leaf :: otherRows (n - 4 + logInvRate) leaf coins.queries)
          (by simp only [List.length_cons]; rw [← hq] at hlen; omega)
          (by rw [hq]; exact hz)
    · exact .inl hlen

theorem goodError_eq : goodError = LeanPcs.Zk.goodError := by
  show (((69 / 2 ^ 192 + 1024 / 2 ^ 256 : ℚ)) : ℝ) = _
  unfold LeanPcs.Zk.goodError
  push_cast
  rfl

theorem leafError_eq : leafError = LeanPcs.Zk.leafError := by
  show (((2 ^ 36 / 2 ^ 192 : ℚ)) : ℝ) = _
  unfold LeanPcs.Zk.leafError
  push_cast
  rfl

attribute [local instance] leanPcs_facts

/-- **The challenges of leanPCS's layout are good but rarely**, the vendored proof's
`idealOpening_not_goodStop_le` and `idealOpening_leafOpen_le`. -/
theorem leanPcs_rare : ZkLayoutRare where
  notGoodStop_le hv choose hchoose queries hqueries := by
    rw [idealOpening_eq_zk, goodError_eq]
    refine (prEvent_mono (LeanPcs.Zk.idealDraws choose queries) _ _ fun y h ↦ ?_).trans
      (LeanPcs.Zk.idealOpening_not_goodStop_le hv choose hchoose queries hqueries)
    obtain ⟨c, hs, hg⟩ := h
    exact ⟨c.toZk, stopView_iff.mp hs, fun h' ↦ hg (goodStop_iff.mpr h')⟩
  leafOpen_le hv choose hchoose queries hqueries := by
    rw [idealOpening_eq_zk, goodError_eq, leafError_eq]
    refine (prEvent_mono (LeanPcs.Zk.idealDraws choose queries) _ _ fun y h ↦ ?_).trans
      (LeanPcs.Zk.idealOpening_leafOpen_le hv choose hchoose queries hqueries)
    obtain ⟨c, hs, hl⟩ := h
    exact ⟨c.toZk, stopView_iff.mp hs, leafOpen_zk hl⟩

/-- **leanPCS's layout is zero knowledge** by the generalized proof. -/
theorem leanPcs_zeroKnowledge :
    @ZeroKnowledge leanPcsLayout (@zkSimulator leanPcsLayout) (@zkBound leanPcsLayout) :=
  @zeroKnowledge_holds leanPcsLayout leanPcs_facts leanPcs_m2 leanPcs_rare

end Facts

/-- info: 'LeanPcs.Zk.Masked.leanPcs_zeroKnowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leanPcs_zeroKnowledge

end LeanPcs.Zk.Masked

end
