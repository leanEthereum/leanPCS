-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3): `adaptHyb`'s mask `fixMask … r` of the commitment's own mask
-- against `simOpen`'s fresh mask `fixMask … r'`, equal in distribution given the committed answer.
import ZK5End.Explicit

/-!
# The commitment's mask moved onto the fibre against a fresh one

C2 (`adaptHyb L true`) opens the fake data's table with the mask `fixMask L D' z o r`, `r` the commitment's own mask
(the prefix reads it only through the committed answer `o = tableEval (L.table D r) z`); C3 (`simOpen`) with
`fixMask L D' z o r'`, `r'` fresh. Where the mask's answer map `ρ ↦ tableEval (L.maskOf ρ) z` is onto `E` (at the
out-of-domain points of `GW`, `GT`: `ansW_surjective`, `ansT_surjective`) the two are equal in distribution, jointly
with everything computed from the answer (`fixMask_swap`).

* **Generic** (`mask_swap`): `V`, `T` finite groups, `mE : V →+ T` with a section `sh : T →+ V` (`mE (sh t) = t`).
  For `r` uniform, `(mE r, Π r)` (`Π r = r − sh (mE r)`, onto `ker mE`) has the law of `(mE r, Π r')`, `r'` an
  independent uniform draw (`pair_law`: both put `1/|V|` on each `(t, k)`, `k ∈ ker mE`); so for any computation `G`
  of the answer `mE r` and any `c`, `r + sh (c g)` (`= Π r + sh (mE r + c g)`) may be replaced by
  `r' + sh (c g + mE r − mE r')` (`= Π r' + sh (mE r + c g)`).
* **At a layout** (`fixMask_good`, `fixMask_fresh`): at the committed answer, `fixMask L D' z o r = r + sh (dE D − dE D')`;
  at a fresh mask, `fixMask L D' z o r' = r' + sh (o − dE D' − mE r')` (`dE`, `mE` the data's and the mask's answers
  at `z`, `sh = maskShift L z`, additive where `mE` is onto: `maskShiftHom`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover
open PcsQuotient V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.MaskSwap

noncomputable section

/-! ### Generic -/

section Generic

variable {V T : Type} [AddCommGroup V] [AddCommGroup T] [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
  [SampleableType V]

theorem prEvent_unif (P : V → Prop) [DecidablePred P] :
    Pr{let r ← ($ᵗ V : ProbComp V)}[P r] = (Finset.univ.filter P).card * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  rw [prEvent_eq_tsum_ite, tsum_eq_sum (s := Finset.univ) fun r hr ↦ absurd (Finset.mem_univ r) hr]
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

theorem prEvent_unif_map {β : Type} [DecidableEq β] (f : V → β) (x : β) :
    Pr{let a ← (do let r ← ($ᵗ V : ProbComp V); pure (f r))}[a = x] =
      (Finset.univ.filter fun r ↦ f r = x).card * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  rw [show (do let r ← ($ᵗ V : ProbComp V); pure (f r)) = f <$> ($ᵗ V : ProbComp V) by
    rw [map_eq_bind_pure_comp]; rfl, prEvent_map]
  exact prEvent_unif _

variable (mE : V →+ T) (sh : T →+ V) (hsh : ∀ t, mE (sh t) = t)

/-- The projection onto `ker mE` along `sh`. -/
def proj (r : V) : V := r - sh (mE r)

include hsh in
theorem mE_proj (r : V) : mE (proj mE sh r) = 0 := by
  simp [proj, hsh]

include hsh in
/-- Every fibre of `mE` has the kernel's size. -/
theorem card_fibre (t : T) :
    (Finset.univ.filter fun r ↦ mE r = t).card = (Finset.univ.filter fun r ↦ mE r = 0).card := by
  refine Finset.card_bij (fun r _ ↦ r - sh t) (fun r hr ↦ ?_) (fun r _ r' _ h ↦ sub_left_inj.1 h) fun k hk ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [map_sub, hr, hsh, sub_self]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨k + sh t, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_add, hk, hsh, zero_add]

include hsh in
/-- `|V| = |T| · |ker mE|`. -/
theorem card_V : Fintype.card V = Fintype.card T * (Finset.univ.filter fun r ↦ mE r = 0).card := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := mE) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  rw [Finset.sum_congr rfl fun t _ ↦ card_fibre mE sh hsh t, Finset.sum_const, Finset.card_univ, smul_eq_mul]

include hsh in
/-- The masks with a given projection `k ∈ ker mE`: one for each `t`. -/
theorem card_proj (k : V) (hk : mE k = 0) :
    (Finset.univ.filter fun r ↦ proj mE sh r = k).card = Fintype.card T := by
  rw [← Finset.card_univ (α := T)]
  symm
  refine Finset.card_bij (fun t _ ↦ k + sh t) (fun t _ ↦ ?_) (fun t _ t' _ h ↦ ?_) fun r hr ↦ ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    show k + sh t - sh (mE (k + sh t)) = k
    rw [map_add, hk, hsh, zero_add, add_sub_cancel_right]
  · have := congrArg mE h
    rwa [map_add, map_add, hsh, hsh, add_right_inj] at this
  · have hr' : r - sh (mE r) = k := (Finset.mem_filter.1 hr).2
    refine ⟨mE r, Finset.mem_univ _, ?_⟩
    show k + sh (mE r) = r
    rw [← hr', sub_add_cancel]

include hsh in
/-- **The answer and the projection**: `(mE r, Π r)` for one uniform `r` has the law of `(mE r, Π r')` for two
independent ones. -/
theorem pair_law :
    (do let r ← ($ᵗ V : ProbComp V); pure (mE r, proj mE sh r)) =ᵈ
      (do let r ← ($ᵗ V : ProbComp V); let r' ← ($ᵗ V : ProbComp V); pure (mE r, proj mE sh r')) := by
  classical
  rw [evalDistEq_iff_forall_prEvent_eq_output]
  rintro ⟨t, k⟩
  rw [prEvent_unif_map, prEvent_bind_eq_tsum, tsum_eq_sum (s := Finset.univ) fun r hr ↦ absurd (Finset.mem_univ r) hr]
  simp_rw [prEvent_unif_map, SampleableType.prEvent_uniformSample_eq_singleton]
  by_cases hk : mE k = 0
  · -- one mask on the left; `|ker| · |T|` pairs on the right
    have hL : (Finset.univ.filter fun r ↦ (mE r, proj mE sh r) = (t, k)) = {k + sh t} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq, proj]
      constructor
      · rintro ⟨rfl, h⟩
        rw [← h, sub_add_cancel]
      · rintro rfl
        rw [map_add, hk, hsh, zero_add, add_sub_cancel_right]
        exact ⟨rfl, rfl⟩
    have hR : ∀ r, (Finset.univ.filter fun r' ↦ (mE r, proj mE sh r') = (t, k)).card =
        if mE r = t then Fintype.card T else 0 := by
      intro r
      by_cases hr : mE r = t
      · simp only [hr, Prod.mk.injEq, true_and, ite_true]
        exact card_proj mE sh hsh k hk
      · simp only [hr, Prod.mk.injEq, false_and, ite_false]
        simp
    rw [hL, Finset.card_singleton]
    simp_rw [hR]
    have hite : ∀ x, (Fintype.card V : ℝ≥0∞)⁻¹ * (((if mE x = t then Fintype.card T else 0 : ℕ) : ℝ≥0∞) *
        (Fintype.card V : ℝ≥0∞)⁻¹) = if mE x = t then
          (Fintype.card V : ℝ≥0∞)⁻¹ * ((Fintype.card T : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹) else 0 := by
      intro x
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun x _ ↦ hite x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_fibre mE sh hsh t]
    have hV : (Fintype.card V : ℝ≥0∞) = Fintype.card T * (Finset.univ.filter fun r ↦ mE r = 0).card := by
      exact_mod_cast card_V mE sh hsh
    have hV0 : (Fintype.card V : ℝ≥0∞) ≠ 0 := by
      have : 0 < Fintype.card V := Fintype.card_pos
      exact_mod_cast this.ne'
    have hVt : (Fintype.card V : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc ((1 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹
        = ((Fintype.card V : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hV0 hVt, Nat.cast_one]
      _ = _ := by rw [hV]; ring
  · -- no mask on either side: the projection lies in the kernel
    have hL : (Finset.univ.filter fun r ↦ (mE r, proj mE sh r) = (t, k)) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Prod.mk.injEq,
        not_and]
      intro _ h
      exact hk (h ▸ mE_proj mE sh hsh r)
    have hR : ∀ r, (Finset.univ.filter fun r' ↦ (mE r, proj mE sh r') = (t, k)) = ∅ := by
      intro r
      ext r'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Prod.mk.injEq,
        not_and]
      intro _ h
      exact hk (h ▸ mE_proj mE sh hsh r')
    simp_rw [hL, hR]
    simp

include hsh in
/-- **The mask swap**: for any computation `G` of the answer and any shift `c`, the mask `r + sh (c g)` (the
commitment's own) has the law of `r' + sh (c g + mE r − mE r')` (a fresh one moved onto the same fibre). -/
theorem mask_swap {γ β : Type} (G : T → ProbComp γ) (c : γ → T) (F : γ → V → ProbComp β) :
    (do let r ← ($ᵗ V : ProbComp V); let g ← G (mE r); F g (r + sh (c g))) =ᵈ
      (do
        let r ← ($ᵗ V : ProbComp V)
        let g ← G (mE r)
        let r' ← ($ᵗ V : ProbComp V)
        F g (r' + sh (c g + mE r - mE r'))) := by
  have e1 : ∀ r g, r + sh (c g) = proj mE sh r + sh (mE r + c g) := fun r g ↦ by
    simp only [proj, map_add]; abel
  have e2 : ∀ r r' g, r' + sh (c g + mE r - mE r') = proj mE sh r' + sh (mE r + c g) := fun r r' g ↦ by
    simp only [proj, map_add, map_sub]; abel
  let K : T × V → ProbComp β := fun p ↦ G p.1 >>= fun g ↦ F g (p.2 + sh (p.1 + c g))
  have hL : (do let r ← ($ᵗ V : ProbComp V); let g ← G (mE r); F g (r + sh (c g))) =
      (do let r ← ($ᵗ V : ProbComp V); pure (mE r, proj mE sh r)) >>= K := by
    simp only [bind_assoc, pure_bind, K]
    refine bind_congr fun r ↦ bind_congr fun g ↦ ?_
    rw [e1]
  have hR : (do
        let r ← ($ᵗ V : ProbComp V)
        let g ← G (mE r)
        let r' ← ($ᵗ V : ProbComp V)
        F g (r' + sh (c g + mE r - mE r'))) =ᵈ
      (do let r ← ($ᵗ V : ProbComp V); let r' ← ($ᵗ V : ProbComp V); pure (mE r, proj mE sh r')) >>= K := by
    simp only [bind_assoc, pure_bind, K]
    refine EvalDistEq.bind_right _ fun r ↦ ?_
    simp_rw [e2 r]
    let : MeasurableSpace β := ⊤
    exact _root_.EvalDistEq.of_evalDist_eq
      (OracleComp.evalDist_bind_bind_swap (G (mE r)) ($ᵗ V : ProbComp V) fun g r' ↦
        F g (proj mE sh r' + sh (mE r + c g)))
  rw [hL]
  exact ((pair_law mE sh hsh).bind_left K).trans hR.symm

end Generic

/-! ### At a layout -/

section Layout

variable (L : V5zCore.Layout) (z : List E)

/-- The mask's answer map at `z`. -/
abbrev mEval : (Fin L.maskDim → K) →ₗ[K] E := (Solve.tabEvalLin L.n z).comp L.maskOf

/-- The data's answer map at `z`. -/
abbrev dEval : (Fin L.dataDim → K) →ₗ[K] E := (Solve.tabEvalLin L.n z).comp L.dataOf

/-- **The table's answer** is the data's plus the mask's. -/
theorem tableEval_table (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) :
    tableEval (L.table D r).toArray z = dEval L z D + mEval L z r := by
  rw [Layout.table, Solve.tableEval_add]
  rfl

/-- **`maskShift` is additive** where the mask's answer map is onto. -/
theorem maskShift_add (hs : Function.Surjective (mEval L z)) (a b : E) :
    maskShift L z (a + b) = maskShift L z a + maskShift L z b := by
  rw [maskShift_eq, maskShift_eq, maskShift_eq]
  set f := mEval L z
  have hx : ∀ i ∉ Solve.greedy (Solve.weights f), (Solve.solveLin f a + Solve.solveLin f b) i = 0 := by
    intro i hi
    simp only [Pi.add_apply, Solve.solveLin, Solve.solveK_support _ _ i hi, add_zero]
  have hfx : f (Solve.solveLin f a + Solve.solveLin f b) = a + b := by
    rw [map_add, Solve.solveLin_spec f (hs a), Solve.solveLin_spec f (hs b)]
  rw [← hfx]
  exact Solve.solveLin_unique f _ hx

/-- `maskShift` as an additive map (where the mask's answer map is onto). -/
def maskShiftHom (hs : Function.Surjective (mEval L z)) : E →+ (Fin L.maskDim → K) where
  toFun := maskShift L z
  map_zero' := by
    have h := maskShift_add L z hs 0 0
    rw [add_zero] at h
    simpa using h
  map_add' := maskShift_add L z hs

theorem maskShift_spec' (hs : Function.Surjective (mEval L z)) (t : E) : mEval L z (maskShift L z t) = t := by
  rw [maskShift_eq]
  exact Solve.solveLin_spec _ (hs t)

/-- **The commitment's own mask moved**: at the committed answer `o`, a translation of `r`. -/
theorem fixMask_good (hs : Function.Surjective (mEval L z)) (D D' : Fin L.dataDim → K) (r : Fin L.maskDim → K) :
    fixMask L D' z (tableEval (L.table D r).toArray z) r = r + maskShift L z (dEval L z D - dEval L z D') := by
  rw [fixMask, tableEval_table, tableEval_table]
  congr 2
  abel

/-- **A fresh mask moved.** -/
theorem fixMask_fresh (D' : Fin L.dataDim → K) (o : E) (r' : Fin L.maskDim → K) :
    fixMask L D' z o r' = r' + maskShift L z (o - dEval L z D' - mEval L z r') := by
  rw [fixMask, tableEval_table, sub_add_eq_sub_sub]

/-- **The mask swap at a layout**: where the mask's answer map at `z` is onto, the commitment's own mask moved onto
the fibre (`fixMask … r`) and a fresh one moved onto it (`fixMask … r'`) are equal in distribution, jointly with any
computation `G` of the committed answer (the fake data `D' g` chosen from its output). -/
theorem fixMask_swap [Fintype (Fin L.maskDim → K)] [Fintype E] [SampleableType (Fin L.maskDim → K)]
    (hs : Function.Surjective (mEval L z)) (D : Fin L.dataDim → K) {γ β : Type} (G : E → ProbComp γ)
    (D' : γ → Fin L.dataDim → K) (F : γ → (Fin L.maskDim → K) → ProbComp β) :
    (do
        let r ← ($ᵗ (Fin L.maskDim → K) : ProbComp (Fin L.maskDim → K))
        let g ← G (tableEval (L.table D r).toArray z)
        F g (fixMask L (D' g) z (tableEval (L.table D r).toArray z) r)) =ᵈ
      (do
        let r ← ($ᵗ (Fin L.maskDim → K) : ProbComp (Fin L.maskDim → K))
        let g ← G (tableEval (L.table D r).toArray z)
        let r' ← ($ᵗ (Fin L.maskDim → K) : ProbComp (Fin L.maskDim → K))
        F g (fixMask L (D' g) z (tableEval (L.table D r).toArray z) r')) := by
  classical
  -- the committed answer is the data's plus the mask's
  let G' : E → ProbComp γ := fun t ↦ G (dEval L z D + t)
  have hG : ∀ r, G (tableEval (L.table D r).toArray z) = G' (mEval L z r) := fun r ↦ by
    rw [tableEval_table]
  have h := mask_swap (mEval L z).toAddMonoidHom (maskShiftHom L z hs) (maskShift_spec' L z hs) G'
    (fun g ↦ dEval L z D - dEval L z (D' g)) F
  refine EvalDistEq.trans ?_ (EvalDistEq.trans h ?_)
  · refine EvalDistEq.bind_right _ fun r ↦ ?_
    rw [hG]
    refine EvalDistEq.bind_right _ fun g ↦ ?_
    rw [fixMask_good L z hs]
    rfl
  · refine EvalDistEq.bind_right _ fun r ↦ ?_
    rw [hG]
    refine EvalDistEq.bind_right _ fun g ↦ EvalDistEq.bind_right _ fun r' ↦ ?_
    rw [fixMask_fresh, tableEval_table]
    have : dEval L z D - dEval L z (D' g) + mEval L z r - mEval L z r' =
        dEval L z D + mEval L z r - dEval L z (D' g) - mEval L z r' := by abel
    simp only [LinearMap.toAddMonoidHom_coe, this]
    rfl

end Layout

end

end V5z.MaskSwap

/-- info: 'V5z.MaskSwap.fixMask_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskSwap.fixMask_swap
