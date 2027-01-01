module

public import LeanPcs.Zk.Masked.Main
public import LeanPcs.Zk.ExistsData
public import LeanPcs.Zk.FirstMessage
public import LeanPcs.Zk.Step.M1Leaf
public import LeanPcs.Zk.Step.M2Rows
public import LeanPcs.Zk.Step.LeafEnv
public import LeanPcs.Zk.Stop.IdealEvent
public import LeanPcs.Zk.Step.MerkleLog
public import LeanPcs.Zk.Step.MerkleCoupled

/-!
# leanPCS's own layout is a masked layout

`leanPcsLayout`: leanPCS's zero-knowledge layout (`Spec.LeanPcs.Zk.table`, `Spec.LeanPcs.Zk.point`,
`Spec.LeanPcs.Zk.hides`, at the shapes of `ZkValid`) as a `ZkLayout`, its `good` challenges and bounds
those of `LeanPcs/Zk/Alg/` and `LeanPcs.Zk.Stop.IdealEvent`. Its facts are proved from them:
`leanPcs_facts` (the algebra), `leanPcs_m2` (`LeanPcs.Zk.Step.M2Rows`), `leanPcs_rare` (the ideal
opening's bad challenges).

A distinguisher of the statement is an environment (`envOf`, `envOf_callsAtMost`), and its hybrid
`H1` is the environment's (`romWorld_eq_romWorldE`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

open Spec.LeanPcs Security.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
open OracleComp OracleSpec
open scoped ENNReal

/-- **leanPCS's zero-knowledge layout** as a masked layout. -/
@[instance_reducible]
noncomputable def leanPcsLayout : ZkLayout where
  Valid := ZkValid
  decValid _ _ := inferInstance
  valid_zk h := h
  dataLen n := 2 ^ n
  table := Spec.LeanPcs.Zk.table
  table_add := LeanPcs.Zk.table_add
  point := Spec.LeanPcs.Zk.point
  hides := Spec.LeanPcs.Zk.hides
  value data p := evalWords data p.toList
  rowBlock := List.drop 47
  good n logInvRate p c := LeanPcs.Zk.good n logInvRate p c
  goodError := 15 / 2 ^ 192
  goodError_nonneg := by positivity

section Facts

attribute [local irreducible] LeanVM.Prover.stackWordFast

/-- **The algebra of leanPCS's layout**, from `LeanPcs.Zk`'s `algFacts'`, `free_family`,
`exists_masks_firstMessage` and `hides_hidingPoint`. -/
instance leanPcs_facts : ZkLayoutFacts leanPcsLayout where
  layoutEval hv data masks p := LeanPcs.Zk.algFacts'.layoutEval _ _ hv data masks p
  hides_of_good h := h.1
  existsHiding {n _} hv := ⟨LeanPcs.Zk.hidingPoint n, LeanPcs.Zk.hides_hidingPoint (by
    have := hv.2; simp only [Zk.minVariables] at this; omega)⟩
  existsData _ p hp value := LeanPcs.Zk.algFacts'.existsData _ p hp value
  cancel hv p coins hgood data hdata := by
    obtain ⟨masks, h⟩ := LeanPcs.Zk.algFacts'.cancel _ _ hv p coins hgood data hdata
    exact ⟨masks, h⟩
  moveBlock hv p coins leaf hgood hleaf hq block hblock := by
    obtain ⟨masks, h, hb⟩ :=
      LeanPcs.Zk.algFacts'.moveBlock _ _ hv p coins leaf hgood hleaf hq block hblock
    exact ⟨masks, h, hb⟩
  freeRows hv x hx := LeanPcs.Zk.free_family hv x hx
  firstMessage hv p hp c := LeanPcs.Zk.exists_masks_firstMessage hv p hp c

/-- **Two planted leaves of leanPCS's layout are equal rarely** (`LeanPcs.Zk.plantedCollide_le`). -/
instance leanPcs_m2 : ZkLayoutM2 leanPcsLayout where
  plantedCollide hv data := LeanPcs.Zk.plantedCollide_le hv data

/-- **A view in the layout's `LeafOpen` is in leanPCS's**: good challenges that are no more good
with a leaf among their positions have too many positions (`LeanPcs.Zk.good_queries`). -/
theorem leafOpen_leanPcs {n logInvRate : Nat} {p : Vector E n} {c : Level0Coins}
    (h : LeafOpen leanPcsLayout n logInvRate p c) : LeanPcs.Zk.LeafOpen n logInvRate p c := by
  rcases h with h | ⟨coins, hcomp, hgood, leaf, -, h⟩
  · exact .inl h
  · refine .inr fun hlen ↦ h ?_
    have hq : coins.queries = c.queries := hcomp.1
    have hl : (LeanPcs.Zk.otherRows (n - 4 + logInvRate) leaf coins.queries).length ≤
        coins.queries.length := List.length_filter_le _ _
    exact LeanPcs.Zk.good_queries (logInvRate := logInvRate) (coins := coins) hgood
      (leaf :: LeanPcs.Zk.otherRows (n - 4 + logInvRate) leaf coins.queries)
      (by simp only [List.length_cons]; rw [← hq] at hlen; omega)

/-- The layout's `goodError` is leanPCS's. -/
theorem goodError_eq : goodError leanPcsLayout = LeanPcs.Zk.goodError := by
  show (((15 / 2 ^ 192 : ℚ)) : ℝ) = _
  unfold LeanPcs.Zk.goodError
  push_cast
  rfl

/-- **The challenges of leanPCS's layout are good but rarely**: `LeanPcs.Zk`'s
`idealOpening_not_goodStop_le` and `idealOpening_leafOpen_le`. -/
instance leanPcs_rare : ZkLayoutRare leanPcsLayout where
  notGoodStop_le hv p hp queries hqueries := by
    rw [goodError_eq]
    exact LeanPcs.Zk.idealOpening_not_goodStop_le hv p hp queries hqueries
  leafOpen_le hv p hp queries hqueries := by
    rw [goodError_eq]
    refine (prEvent_mono_of_support (LeanPcs.Zk.idealDraws queries) _ _
      fun y _ h ↦ ?_).trans
      (LeanPcs.Zk.idealOpening_leafOpen_le hv p hp queries hqueries)
    obtain ⟨c, hs, hl⟩ := h
    exact ⟨c, hs, leafOpen_leanPcs hl⟩

end Facts

section Distinguisher

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.KeccakHash
  LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier

/-! ## A distinguisher as an environment -/

/-- **A distinguisher of leanPCS's zero knowledge as an environment**: its three phases, each a
computation of the statement's model (`liftE`). -/
def envOf (distinguisher : ZeroKnowledgeDistinguisher) : Environment leanPcsLayout :=
  (fun choice ↦ ⟨choice.n, choice.logInvRate, choice.data, fun commitment ↦
    (fun pd ↦ (pd.1, fun proof ↦ liftE (pd.2 proof))) <$> liftE (choice.choosePoint commitment)⟩) <$>
    liftE distinguisher

/-- **A distinguisher's environment makes its calls**: at most `Q` if the distinguisher makes at
most `Q` calls of `π` and `π⁻¹`. -/
theorem envOf_callsAtMost {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (h : distinguisher.CallsAtMost Q) : (envOf distinguisher).CallsAtMost Q := by
  intro commitment proof
  simp only [envOf, bind_map_left]
  refine liftE_bind_cost distinguisher Q _ h _ fun choice r hc ↦ ?_
  exact liftE_bind_cost _ r _ (hc commitment) _ fun pd r' hpd ↦ liftE_cost _ r' (hpd proof)

/-- The honest commitment in leanPCS's layout is the statement's (`Prover.Zk.commitH`). -/
theorem maskedCommitH_eq {M : Type → Type} [Monad M] (H : Bytes → M Digest320)
    {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (masks : Vector K (2 ^ (n + 2))) :
    maskedCommitH leanPcsLayout H logInvRate data masks = Prover.Zk.commitH H logInvRate data masks :=
  rfl

/-- **Hybrid `H1` of a distinguisher is that of its environment** (`romWorld_eq`). -/
theorem romWorld_eq_romWorldE (distinguisher : ZeroKnowledgeDistinguisher) :
    romWorld distinguisher = romWorldE (envOf distinguisher) := by
  rw [romWorld_eq, romWorldE]
  congr 2
  have hh : ∀ data, embedZ (callH data) = lazyOps.hash data := fun data ↦
    (congrFun lazyOps_hash data).symm
  have hp : ∀ x, embedZ (callPi x) = lazyOps.perm x := fun x ↦ (congrFun lazyOps_perm x).symm
  have hl : ∀ {α : Type} (c : Rpm.Comp α), embedZ (liftZ c) = lazyOps.lift c := fun c ↦
    (lazyOps_lift c).symm
  rw [zkGame, realWorldStopWith_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind]
  simp only [hh, hp, hl, realWorldStopWith, realGameE, envOf, lazyOps_env, embedE_map, embedE_liftE,
    bind_map_left, maskedCommitH_eq]
  refine bind_congr fun choice ↦ ?_
  by_cases hv : ZkValid choice.n choice.logInvRate
  · have hv' : leanPcsLayout.Valid choice.n choice.logInvRate := hv
    simp only [hv, hv', ↓reduceIte]
    refine bind_congr fun masks ↦ bind_congr fun c ↦ ?_
    rcases c with _ | committed
    · rfl
    · exact bind_congr fun pd ↦ rfl
  · have hv' : ¬leanPcsLayout.Valid choice.n choice.logInvRate := hv
    simp only [hv, hv', ↓reduceIte]

end Distinguisher

end LeanPcs.Zk.Masked

end
