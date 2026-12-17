-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-F), on `V5zCore.Hiding`'s statements.
import Coupling.Block
import PlainView.Linear
import V5zCore.Hiding

/-!
# Lemma 2 on a layout: `Cancels → ViewIndist`, and the first block given the view

For any layout `L` at fixed coins `c` and data point `p`:

* **`Layout.viewIndist_of_cancels`**: if every data difference the claim reads as zero is cancelled in the view by a
  mask (`L.Cancels c p`, Lemmas 3 and 6), data with equal claims give equally distributed views over a uniform mask
  (`L.ViewIndist c p`). The shift `r ↦ r + ρ` cancels `D' − D`; the view is linear (`PlainView.viewLin`).
  Since the view holds the out-of-domain answers, this is also the statement conditioned on the answers.
* **`Layout.card_firstBlock`**, **`Layout.prEvent_firstBlock`** (`block_uniform`): if every shift of leaf `π`'s first
  block is made by a mask the view does not see (`L.BlockFree c p π`), then given the view the block is uniform on
  `K^17`.
-/

namespace V5zCore

open LeanVM.Parameters LeanVM.Protocol OracleComp V5z.Coupling
open scoped ENNReal

noncomputable section

namespace Layout

variable (L : Layout)

theorem eval_sub {n : ℕ} (t t' : Table n) (q : Fin n → E) : (t - t').eval q = t.eval q - t'.eval q := by
  have h := PlainView.eval_axpy t t' (-1) q
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  rw [h, ofK_eq_algebraMap, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]

theorem dataValue_sub (D D' : Fin L.dataDim → K) (p : Fin L.dv → E) :
    L.dataValue (D' - D) p = L.dataValue D' p - L.dataValue D p := by
  simp only [dataValue, map_sub, eval_sub]

/-- **Lemma 2 on a layout**: the construction gives equally distributed views. -/
theorem viewIndist_of_cancels {m nq : ℕ} (c : OpenCoins L.n m nq) (p : Fin L.dv → E) (h : L.Cancels c p) :
    L.ViewIndist c p := by
  classical
  intro D D' hD x
  obtain ⟨ρ, hρ⟩ := h (D' - D) (by rw [dataValue_sub, hD, sub_self])
  have hfwd : ∀ r : Fin L.maskDim → K, True →
      view c (L.point p) (L.table D' (r + ρ)) = view c (L.point p) (L.table D r) := by
    intro r _
    have e : L.table D' (r + ρ) = L.table D r + (L.dataOf (D' - D) + L.maskOf ρ) := by
      simp only [table, map_add, map_sub]
      abel
    rw [e, PlainView.view_add, hρ, add_zero]
  have hbwd : ∀ r : Fin L.maskDim → K, True →
      view c (L.point p) (L.table D (r - ρ)) = view c (L.point p) (L.table D' r) := by
    intro r _
    have e : L.table D' r = L.table D (r - ρ) + (L.dataOf (D' - D) + L.maskOf ρ) := by
      simp only [table, map_sub]
      abel
    rw [e, PlainView.view_add, hρ, add_zero]
  have := card_eq (fun r ↦ view c (L.point p) (L.table D r)) (fun r ↦ view c (L.point p) (L.table D' r))
    (fun _ ↦ ρ) (fun _ ↦ True) (fun r hr ↦ hfwd r hr) (fun r hr ↦ hbwd r hr) (· = x)
  simpa using this

theorem leaf_add {n : ℕ} (t t' : Table n) (π : ℕ) : leaf (t + t') π = leaf t π + leaf t' π := by
  funext j
  simpa using PlainView.leaf_axpy t t' 1 π j

theorem firstBlock_add {n : ℕ} (t t' : Table n) (π : ℕ) :
    firstBlock (t + t') π = firstBlock t π + firstBlock t' π := by
  funext j
  simp [firstBlock, leaf_add]

open Classical in
/-- **The first block is uniform given the view**, counting: at coins where `L.BlockFree c p π` holds, for data
`D`, every view `x` and every block value `β`, `1/|K|^17` of the masks giving `x` give `β`. -/
theorem card_firstBlock {m nq : ℕ} (c : OpenCoins L.n m nq) (p : Fin L.dv → E) (π : ℕ)
    (h : L.BlockFree c p π) (D : Fin L.dataDim → K) (x : View L.n m nq) (β : Fin 17 → K) :
    (fiber (fun r ↦ view c (L.point p) (L.table D r)) (fun r ↦ firstBlock (L.table D r) π) x β).card *
        Fintype.card (Fin 17 → K) =
      (Finset.univ.filter fun r ↦ view c (L.point p) (L.table D r) = x).card := by
  classical
  refine card_block _ _ x (fun τ ↦ ?_) β
  obtain ⟨ρ, hv, hb⟩ := h τ
  refine ⟨ρ, fun r hr ↦ ?_⟩
  have e : L.table D (r + ρ) = L.table D r + L.maskOf ρ := by
    simp only [table, map_add]
    abel
  rw [e, PlainView.view_add, hv, add_zero, firstBlock_add, hb]
  exact ⟨hr, rfl⟩

/-- **`block_uniform`**: under uniform mask coordinates, given the view the first block of an unopened leaf is
uniform on `K^17`. -/
theorem prEvent_firstBlock [SampleableType (Fin L.maskDim → K)] {m nq : ℕ} (c : OpenCoins L.n m nq)
    (p : Fin L.dv → E) (π : ℕ) (h : L.BlockFree c p π) (D : Fin L.dataDim → K) (x : View L.n m nq)
    (β : Fin 17 → K) :
    Pr{let r ← $ᵗ (Fin L.maskDim → K)}[view c (L.point p) (L.table D r) = x ∧
        firstBlock (L.table D r) π = β] =
      Pr{let r ← $ᵗ (Fin L.maskDim → K)}[view c (L.point p) (L.table D r) = x] *
        (Fintype.card (Fin 17 → K) : ℝ≥0∞)⁻¹ := by
  classical
  refine prEvent_block _ _ x (fun τ ↦ ?_) β
  obtain ⟨ρ, hv, hb⟩ := h τ
  refine ⟨ρ, fun r hr ↦ ?_⟩
  have e : L.table D (r + ρ) = L.table D r + L.maskOf ρ := by
    simp only [table, map_add]
    abel
  rw [e, PlainView.view_add, hv, add_zero, firstBlock_add, hb]
  exact ⟨hr, rfl⟩

/-- **Lemma 2 on a layout, as probabilities**: under uniform mask coordinates, at coins where the construction
holds, every view is as likely with `D` as with `D'`. -/
theorem prEvent_view_eq [SampleableType (Fin L.maskDim → K)] {m nq : ℕ} (c : OpenCoins L.n m nq)
    (p : Fin L.dv → E) (h : L.Cancels c p) (D D' : Fin L.dataDim → K)
    (hD : L.dataValue D p = L.dataValue D' p) (x : View L.n m nq) :
    Pr{let r ← $ᵗ (Fin L.maskDim → K)}[view c (L.point p) (L.table D r) = x] =
      Pr{let r ← $ᵗ (Fin L.maskDim → K)}[view c (L.point p) (L.table D' r) = x] := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    L.viewIndist_of_cancels c p h D D' hD x]

end Layout

end

end V5zCore
