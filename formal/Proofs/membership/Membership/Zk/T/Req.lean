module

public import Membership.Zk.T.M2

/-!
# `tZkLayout` is `T`'s deployed layout, with leanPCS's facts (Lemma 6′)

* `t_facts`: the algebra of `T`'s pruned layout (`ZkLayoutFacts`), from `Facts.lean`. The first
  round message is set by masks at the out-of-domain points that read the `κ`-masks
  (`ZkLayout.oodOk`: `eKap(z₂₀, z₂₁) ≠ 0`), which good challenges have.
* `t_rare`: `T`'s good challenges are leanPCS's at the shuffled point (`tShuffleN`), at an
  out-of-domain point with `eKap(z₂₀, z₂₁) ≠ 0`. The ideal opening misses the first with the
  vendored proof's bounds, and the second with probability at most `2 / 2^192`: of the two uniform
  points the ideal commitment tries, each has `eKap(z₂₀, z₂₁) = 0` for at most one value of `z₂₀`.
* `t_isTLayout`: `tZkLayout` is `IsTLayout` (`PcsUse.Zk.Layouts`): its table is
  `Spec.Membership.tTable` of the data (`tDataOf`) and of masks read at their positions
  (`tMaskWords`), its point `tEmbedPoint`.
* `t_layoutReq : TLayoutReq` and `t_zeroKnowledge`: one opening of `T` is zero knowledge.
-/

@[expose] public section

namespace Membership.Zk.T

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanPcs LeanPcs.Zk.Masked Membership.Zk.W Spec.Membership
open OracleComp OracleSpec
open scoped ENNReal

section Req

attribute [local instance] tZkLayout

/-! ## The algebra -/

/-- **The algebra of `T`'s pruned layout** (Lemma 6′). -/
theorem t_facts : ZkLayoutFacts where
  layoutEval {n logInvRate} hv data masks p := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_layoutEval data masks p
  hides_of_good h := h.2.1
  oodOk_of_good h := h.2.2
  existsHiding {n _} hv := ⟨LeanPcs.Zk.hidingPoint n,
    wHides_hidingPoint (by rw [(valid_eq hv).1]; omega)⟩
  existsData {n logInvRate} hv p hp value := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_existsData p hp value
  existsOodMask {n logInvRate} hv z hlen hall data := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_existsOodMask z hlen hall data
  cancel {n logInvRate} hv p z coins hgood data hdata := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_cancel p z coins hgood data hdata
  moveBlock {n logInvRate} hv p z coins leaf hgood hleaf hq block hblock := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_moveBlock p z coins leaf hgood hleaf hq block hblock
  freeRows {n logInvRate} hv x hx := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_freeRows x hx
  firstMessage {n logInvRate} hv p z hlen hood hok ε hε c := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_firstMessage p z hlen hood hok ε hε c

attribute [local instance] t_facts

/-! ## The ideal opening at the shuffled point -/

/-- The shuffle keeps the first six coordinates. -/
theorem take_tShuffleN (p : Vector E (20 + 6)) :
    (tShuffleN p).toList.take 6 = p.toList.take 6 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < 6 := by simpa using h1
  simp only [List.getElem_take, tShuffleN, Vector.toList_ofFn, List.getElem_ofFn]
  rw [ite_eq_left (by omega), List.getD_eq_getElem _ _ (by simp; omega)]

/-- **A point that hides the data in `W`'s sense hides it in leanPCS's once shuffled.** -/
theorem hides_tShuffleN {p : Vector E (20 + 6)} (h : wHides p = true) :
    LeanPcs.Zk.hides (tShuffleN p) = true := by
  have h1 : 2 ≤ ((p.toList.take 6).filter fun x ↦ !inK x).length := by
    simp only [wHides, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  rw [← take_tShuffleN] at h1
  simp only [LeanPcs.Zk.hides, decide_eq_true_eq]
  refine le_trans h1 (List.Sublist.length_le (List.Sublist.filter _ ?_))
  exact List.take_sublist_take_left (by omega)

/-- The ideal draws at the shuffled points are those at the points, shuffled, as the vendored
proof's challenges. -/
theorem idealDraws_shuffle {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) :
    LeanPcs.Zk.idealDraws (fun z ↦ (tShuffleN (choose z).1, (choose z).2)) queries =
      (fun y ↦ (tShuffleN y.1, y.2.1, y.2.2.toZk)) <$> idealDraws choose queries := by
  simp only [LeanPcs.Zk.idealDraws, idealDraws, idealPoint_eq, map_bind, map_pure]
  rfl

/-- `eKap(w₀, w₁) = 0` for at most one `w₀`. -/
theorem card_eKap_zero (w₁ : E) :
    (Finset.univ.filter fun x : E ↦ eKap x w₁ = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eKap_eq] at ha hb
  have h1 : a * (1 - w₁) = 1 := by linear_combination -ha
  have h2 : b * (1 - w₁) = 1 := by linear_combination -hb
  have hw : 1 - w₁ ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hw (h1.trans h2.symm)

/-- **The ideal commitment's out-of-domain point reads no `κ`-mask** (`eKap(z₂₀, z₂₁) = 0`) with
probability at most `2 / 2^192`: each of the two uniform points tried has it with probability at
most `1 / 2^192`, by `z₂₀`. -/
theorem idealDraws_eKap_le (choose : List E → Vector E (20 + 6) × E)
    (queries : ProbComp (List Nat)) :
    Pr{let y ← idealDraws choose queries}[eKap (y.2.1.getD 20 0) (y.2.1.getD 21 0) = 0] ≤
      ENNReal.ofReal (2 / 2 ^ 192) := by
  classical
  have hdraw : Pr{let y ← idealDraws choose queries}[
        eKap (y.2.1.getD 20 0) (y.2.1.getD 21 0) = 0] ≤
      prEvent (idealPoint (20 + 6 + 2) (zkAttempts - 1) >>= fun w ↦
        (pure (eKap ((List.ofFn w).getD 20 0) ((List.ofFn w).getD 21 0) = 0) :
          ProbComp Prop)) := by
    rw [idealDraws, map_bind]
    refine prEvent_bind_mono _ _ _ fun w ↦ le_of_eq ?_
    simp only [map_bind, map_pure]
    rw [OracleComp.prEvent_bind_const, OracleComp.prEvent_bind_const]
  refine hdraw.trans ((prEvent_idealPoint_le _ _ _).trans ?_)
  have hu : Pr{let w ← $ᵗ (Fin (20 + 6 + 2) → E)}[
      eKap ((List.ofFn w).getD 20 0) ((List.ofFn w).getD 21 0) = 0] ≤
        ENNReal.ofReal (((1 : ℕ) : ℝ) / 2 ^ 192) := by
    refine prEvent_uniform_coord_le ⟨20, by omega⟩ _ 1 fun f ↦ ?_
    refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (card_eKap_zero (f ⟨21, by omega⟩))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have h20 : (List.ofFn (Function.update f ⟨20, by omega⟩ x)).getD 20 0 = x := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      exact Function.update_self _ _ _
    have h21 : (List.ofFn (Function.update f ⟨20, by omega⟩ x)).getD 21 0 = f ⟨21, by omega⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      exact Function.update_of_ne (by simp) _ _
    rwa [h20, h21] at hx
  simp only [bind_pure_comp]
  refine (mul_le_mul_right hu _).trans (le_of_eq ?_)
  have h2 : ((zkAttempts - 1 + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 := by
    rw [show zkAttempts - 1 + 1 = 2 from rfl]
    simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  push_cast
  ring

/-! ## The bad challenges -/

/-- The points the ideal opening reads are `choose`'s. -/
theorem idealDraws_pointT {n : Nat} {choose : List E → Vector E n × E}
    {queries : ProbComp (List Nat)} {y : Vector E n × List E × Level0Coins}
    (hy : y ∈ support (idealDraws choose queries)) : ∃ w, y.1 = (choose w).1 := by
  simp only [idealDraws, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hy
  obtain ⟨w, -, a, -, pos, -, rfl⟩ := hy
  exact ⟨_, rfl⟩

/-- **At a point that hides the data in `W`'s sense and an out-of-domain point that reads the
`κ`-masks, `T`'s challenges complete to good ones exactly when leanPCS's do at the shuffled
point.** -/
theorem goodStop_iffT {n logInvRate : Nat} {p : Vector E n} {z : List E} {c : Level0Coins}
    (hp : wHides p = true) (hk : eKap (z.getD 20 0) (z.getD 21 0) ≠ 0) :
    goodStop n logInvRate p z c ↔ LeanPcs.Zk.goodStop n logInvRate (tShuffleN p) z c.toZk := by
  constructor
  · rintro ⟨coins, hc, hg⟩
    exact ⟨coins.toZk, hc, hg.1⟩
  · rintro ⟨coins, hc, hg⟩
    exact ⟨Level0Coins.ofZk coins, hc, hg, hp, hk⟩

/-- **A view in `T`'s `LeafOpen`**, at such points, is in the vendored proof's `LeafOpen` at the
shuffled point. -/
theorem leafOpen_zkT {n logInvRate : Nat} {p : Vector E n} {z : List E} {c : Level0Coins}
    (hp : wHides p = true) (hk : eKap (z.getD 20 0) (z.getD 21 0) ≠ 0)
    (h : LeafOpen n logInvRate p z c) :
    LeanPcs.Zk.LeafOpen n logInvRate (tShuffleN p) z c.toZk := by
  rcases h with h | ⟨coins, hcomp, hgood, leaf, hleaf, h⟩
  · exact .inl (fun h' ↦ h ((goodStop_iffT hp hk).mpr h'))
  · refine .inr ?_
    have hq : coins.queries = c.queries := hcomp.2.1
    by_cases hlen : c.queries.length + 3 ≤ 2 ^ LeanPcs.Zk.lowBits
    · refine .inr ⟨leaf, hleaf, ?_⟩
      rcases h with h | h
      · refine .inl (Classical.byContradiction fun hz ↦ h ?_)
        exact ⟨LeanPcs.Zk.good_queries (coins := coins.toZk) hgood.1 [leaf]
          (by simp [LeanPcs.Zk.lowBits]) hz, hp, hk⟩
      · refine .inr (Classical.byContradiction fun hz ↦ h ?_)
        have hl : (otherRows (n - 4 + logInvRate) leaf coins.queries).length ≤
            coins.queries.length := List.length_filter_le _ _
        exact ⟨LeanPcs.Zk.good_queries (coins := coins.toZk) hgood.1
          (leaf :: otherRows (n - 4 + logInvRate) leaf coins.queries)
          (by simp only [List.length_cons]; rw [← hq] at hlen; omega)
          (by rw [hq]; exact hz), hp, hk⟩
    · exact .inl hlen

/-- **The challenges of `T`'s layout are good but rarely**: the vendored proof's
`idealOpening_not_goodStop_le` and `idealOpening_leafOpen_le` at the shuffled points (which hide
the data in leanPCS's sense, `hides_tShuffleN`), and the out-of-domain point reads the `κ`-masks
but with probability `2 / 2^192` (`idealDraws_eKap_le`). -/
theorem t_rare : ZkLayoutRare where
  notGoodStop_le {n logInvRate} hv choose hchoose queries hqueries := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    have hchoose' : ∀ z, LeanPcs.Zk.hides
        ((fun z ↦ (tShuffleN (choose z).1, (choose z).2)) z).1 = true :=
      fun z ↦ hides_tShuffleN (hchoose z)
    have h1 := LeanPcs.Zk.idealOpening_not_goodStop_le (ZkLayout.valid_zk hv) _ hchoose' queries
      hqueries
    rw [LeanPcs.Zk.idealOpening, idealDraws_shuffle, Functor.map_map] at h1
    refine (prEvent_mono_of_support (idealDraws choose queries) _
      (fun y ↦ (∃ c, LeanPcs.Zk.StopView y.2.2.toZk c ∧
          ¬LeanPcs.Zk.goodStop (20 + 6) 1 (tShuffleN y.1) y.2.1 c) ∨
        eKap (y.2.1.getD 20 0) (y.2.1.getD 21 0) = 0) fun y hy h ↦ ?_).trans
      ((prEvent_or_le _ _ _).trans ((add_le_add h1 (idealDraws_eKap_le choose queries)).trans ?_))
    · by_cases hk : eKap (y.2.1.getD 20 0) (y.2.1.getD 21 0) = 0
      · exact .inr hk
      obtain ⟨w, hw⟩ := idealDraws_pointT hy
      have hp : wHides y.1 = true := by rw [hw]; exact hchoose w
      obtain ⟨c, hs, hg⟩ := h
      exact .inl ⟨c.toZk, stopView_iff.mp hs, fun h' ↦ hg ((goodStop_iffT hp hk).mpr h')⟩
    · rw [← ENNReal.ofReal_add (by unfold LeanPcs.Zk.goodError; positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      show _ = (((69 / 2 ^ 192 + 1024 / 2 ^ 256 + 2 / 2 ^ 192 : ℚ)) : ℝ)
      unfold LeanPcs.Zk.goodError
      push_cast
      ring
  leafOpen_le {n logInvRate} hv choose hchoose queries hqueries := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    have hchoose' : ∀ z, LeanPcs.Zk.hides
        ((fun z ↦ (tShuffleN (choose z).1, (choose z).2)) z).1 = true :=
      fun z ↦ hides_tShuffleN (hchoose z)
    have h1 := LeanPcs.Zk.idealOpening_leafOpen_le (ZkLayout.valid_zk hv) _ hchoose' queries
      hqueries
    rw [LeanPcs.Zk.idealOpening, idealDraws_shuffle, Functor.map_map] at h1
    refine (prEvent_mono_of_support (idealDraws choose queries) _
      (fun y ↦ (∃ c, LeanPcs.Zk.StopView y.2.2.toZk c ∧
          LeanPcs.Zk.LeafOpen (20 + 6) 1 (tShuffleN y.1) y.2.1 c) ∨
        eKap (y.2.1.getD 20 0) (y.2.1.getD 21 0) = 0) fun y hy h ↦ ?_).trans
      ((prEvent_or_le _ _ _).trans ((add_le_add h1 (idealDraws_eKap_le choose queries)).trans ?_))
    · by_cases hk : eKap (y.2.1.getD 20 0) (y.2.1.getD 21 0) = 0
      · exact .inr hk
      obtain ⟨w, hw⟩ := idealDraws_pointT hy
      have hp : wHides y.1 = true := by rw [hw]; exact hchoose w
      obtain ⟨c, hs, hl⟩ := h
      exact .inl ⟨c.toZk, stopView_iff.mp hs, leafOpen_zkT hp hk hl⟩
    · rw [← ENNReal.ofReal_add (by unfold LeanPcs.Zk.goodError LeanPcs.Zk.leafError; positivity)
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      show _ = (((69 / 2 ^ 192 + 1024 / 2 ^ 256 + 2 / 2 ^ 192 : ℚ)) : ℝ) +
        (((2 ^ 36 / 2 ^ 192 : ℚ)) : ℝ)
      unfold LeanPcs.Zk.goodError LeanPcs.Zk.leafError
      push_cast
      ring

/-! ## `T`'s deployed layout -/

/-- **`T`'s table is `tTable`** of the data and of the masks read at their positions. -/
theorem t_table (data : Vector K tDataLen) (masks : Vector K (2 ^ (tDataVars + 2))) :
    (tTab (n := tDataVars) data masks).toArray =
      tTable tKernel (tDataOf data.toArray) (tMaskWords tKernel masks.toArray) := by
  have hs : (tTable tKernel (tDataOf data.toArray) (tMaskWords tKernel masks.toArray)).size =
      2 ^ (tDataVars + 2) := by simp [tTable]; rfl
  apply Array.ext (by rw [hs]; simp)
  intro i h1 h2
  simp only [tTab, Vector.toArray_ofFn, Array.getElem_ofFn]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]

/-- **`T`'s point is `tEmbedPoint`**, which has `28` coordinates at `T`'s size. -/
theorem t_point (p : Vector E tDataVars) : (tPt p).toList = tEmbedPoint p.toList := by
  have hl : p.toList.length = 26 := by rw [Vector.length_toList]; rfl
  have hlen : (tEmbedPoint p.toList).length = 28 := by
    simp [tEmbedPoint, kernelBits_t, hl]
  apply List.ext_getElem (by rw [hlen]; simp; rfl)
  intro i h1 h2
  simp only [tPt, Vector.toList_ofFn, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ h2]

/-- **`tZkLayout` is `T`'s deployed layout.** -/
theorem t_isTLayout : IsTLayout where
  valid _ _ := Iff.rfl
  dataLen := rfl
  table data masks := t_table data masks
  point p := t_point p

/-- **`T`'s bad challenges' bounds**: leanPCS's and the `κ`-masks' `2 / 2^192`, below `2^-120`, and
`2^-156`, below `2^-150`. -/
theorem t_errors : MembershipErrors := by
  show (69 / 2 ^ 192 + 1024 / 2 ^ 256 + 2 / 2 ^ 192 : ℚ) ≤ 1 / 2 ^ 120 ∧
    (2 ^ 36 / 2 ^ 192 : ℚ) ≤ 1 / 2 ^ 150
  constructor <;> norm_num

/-- **What `T`'s layout must satisfy holds** (Lemma 6′): `tZkLayout` is `T`'s deployed layout,
with the facts of leanPCS's zero-knowledge proof and the bounds. -/
theorem t_layoutReq : TLayoutReq :=
  ⟨t_isTLayout, t_facts, t_m2, t_rare, t_errors⟩

/-- **One opening of `T` in its pruned layout is zero knowledge**: leanPCS's simulator, from the
claim's value, within `zkBound` (at most `3 · 2^-120 + (Q + 2^35)/2^189 + (Q + 2^82)²/2^508`). -/
theorem t_zeroKnowledge :
    ZeroKnowledge zkSimulator zkBound :=
  zeroKnowledge_of_req (.inr t_layoutReq)

/-- info: 'Membership.Zk.T.t_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t_facts

/-- info: 'Membership.Zk.T.t_rare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t_rare

/-- info: 'Membership.Zk.T.t_layoutReq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t_layoutReq

/-- info: 'Membership.Zk.T.t_zeroKnowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t_zeroKnowledge

end Req

end Membership.Zk.T

end
