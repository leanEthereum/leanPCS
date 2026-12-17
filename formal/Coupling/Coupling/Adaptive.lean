-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-F). The probability laws are VCVio's (pinned by leanerVM `mumbai`
-- 6175f1a0, Apache-2.0).
import Coupling.Block

/-!
# Lemma 2, adaptive: coins read off the view

Under Fiat–Shamir the opening's coins (and the claim point) are functions of the transcript, which the view holds,
and of side randomness `ω` (the root: random in the hybrid of `MerkleHide`). An **adaptive view** is:

* `lin c : Col →+ V`: the view at fixed coins `c`, additive in the table (`PlainView.viewLin`);
* `coins ω x`: the coins read off a view `x` (Fiat–Shamir on its prefix);
* `run ω t`: the view of table `t`, a fixed point, `lin (coins ω (run ω t)) t = run ω t`, and the only one
  (`run_unique`: a view consistent with its own coins is the run's; by induction along the transcript, each coin
  read off the part before it).

**`Adaptive.prEvent_eq`**, **`Adaptive.close`**: if at every good view `x` a mask `ρ ∈ M` cancels `t' − t` at the
coins `coins ω x` (the construction at the view's own coins; the good set may depend on `ω` and on the view, e.g.
`Cancels` at its coins), then `run ω (t + R)` and `run ω (t' + R)`, `R` uniform on `M`, give every event of a good
view the same probability, and are within the bad views' probability. The shift is read off the view, which the
coupled run reproduces (`run_unique`), hence injective on the good masks: the adaptive claim point is harmless.

**`Adaptive.prEvent_block`**: the same for a block the view does not see.
-/

open OracleComp
open scoped ENNReal

namespace V5z.Coupling

/-- **An adaptive view**: coins read off the view, the view additive in the table at fixed coins, the run its
unique fixed point. -/
structure Adaptive (Ω Col V C : Type) [AddCommGroup Col] [AddCommGroup V] where
  coins : Ω → V → C
  lin : C → Col →+ V
  run : Ω → Col → V
  run_fix : ∀ ω t, lin (coins ω (run ω t)) t = run ω t
  run_unique : ∀ ω t x, lin (coins ω x) t = x → run ω t = x

namespace Adaptive

variable {Ω Col V C : Type} [AddCommGroup Col] [AddCommGroup V] (A : Adaptive Ω Col V C)

/-- A table shifted by an invisible difference has the same view. -/
theorem run_add_of_lin (ω : Ω) (t δ : Col) (h : A.lin (A.coins ω (A.run ω t)) δ = 0) :
    A.run ω (t + δ) = A.run ω t :=
  A.run_unique ω _ _ (by rw [map_add, A.run_fix, h, add_zero])

section Coupling

variable (M : AddSubgroup Col) (t t' : Col) (good : Ω → V → Prop)
  (hρ : ∀ ω x, good ω x → ∃ ρ ∈ M, A.lin (A.coins ω x) (t' - t + ρ) = 0)

theorem run_sub_of_lin (ω : Ω) (t δ : Col) (h : A.lin (A.coins ω (A.run ω t)) δ = 0) :
    A.run ω (t - δ) = A.run ω t :=
  A.run_unique ω _ _ (by rw [map_sub, A.run_fix, h, sub_zero])

open Classical in
/-- The shift read off a view: a mask of `M` cancelling `t' − t` at the view's coins, if the view is good. -/
noncomputable def shift (ω : Ω) (x : V) : M :=
  if hx : good ω x then ⟨(hρ ω x hx).choose, (hρ ω x hx).choose_spec.1⟩ else 0

theorem shift_spec (ω : Ω) (x : V) (hx : good ω x) :
    A.lin (A.coins ω x) (t' - t + (A.shift M t t' good hρ ω x : Col)) = 0 := by
  have := (hρ ω x hx).choose_spec.2
  simpa [shift, hx] using this

/-- The two worlds' views and the shift satisfy Lemma 2's hypotheses. -/
theorem coupling_hyp (ω : Ω) :
    (∀ r : M, good ω (A.run ω (t + r)) →
      A.run ω (t' + ↑(r + A.shift M t t' good hρ ω (A.run ω (t + r)))) = A.run ω (t + r)) ∧
    (∀ r : M, good ω (A.run ω (t' + r)) →
      A.run ω (t + ↑(r - A.shift M t t' good hρ ω (A.run ω (t' + r)))) = A.run ω (t' + r)) := by
  constructor
  · intro r hr
    have e : t' + ↑(r + A.shift M t t' good hρ ω (A.run ω (t + r))) =
        (t + r) + (t' - t + (A.shift M t t' good hρ ω (A.run ω (t + r)) : Col)) := by
      rw [AddSubgroup.coe_add]
      abel
    rw [e]
    exact A.run_add_of_lin ω _ _ (A.shift_spec M t t' good hρ ω _ hr)
  · intro r hr
    have e : t + ↑(r - A.shift M t t' good hρ ω (A.run ω (t' + r))) =
        (t' + r) - (t' - t + (A.shift M t t' good hρ ω (A.run ω (t' + r)) : Col)) := by
      rw [AddSubgroup.coe_sub]
      abel
    rw [e]
    exact A.run_sub_of_lin ω _ _ (A.shift_spec M t t' good hρ ω _ hr)

variable [Fintype M] [SampleableType M]

include hρ in
/-- **Lemma 2, adaptive**: every event of a good view has the same probability in both worlds. -/
theorem prEvent_eq (ω : Ω) (S : V → Prop) :
    Pr{let r ← $ᵗ M}[S (A.run ω (t + r)) ∧ good ω (A.run ω (t + r))] =
      Pr{let r ← $ᵗ M}[S (A.run ω (t' + r)) ∧ good ω (A.run ω (t' + r))] := by
  obtain ⟨h, h'⟩ := A.coupling_hyp M t t' good hρ ω
  exact V5z.Coupling.prEvent_eq (fun r : M ↦ A.run ω (t + r)) (fun r : M ↦ A.run ω (t' + r))
    (A.shift M t t' good hρ ω) (good ω) h h' S

include hρ in
/-- **Lemma 2, adaptive, as closeness**, after side randomness `ω ← X`. -/
theorem close (X : ProbComp Ω) :
    Close (X >>= fun ω ↦ (fun r : M ↦ A.run ω (t + r)) <$> ($ᵗ M))
      (X >>= fun ω ↦ (fun r : M ↦ A.run ω (t' + r)) <$> ($ᵗ M))
      (Pr{let ω ← X; let r ← $ᵗ M}[¬ good ω (A.run ω (t + r))]) := by
  refine close_bind X (fun ω (r : M) ↦ A.run ω (t + r)) (fun ω (r : M) ↦ A.run ω (t' + r))
    (A.shift M t t' good hρ) good
    (fun ω ↦ (A.coupling_hyp M t t' good hρ ω).1) (fun ω ↦ (A.coupling_hyp M t t' good hρ ω).2)

end Coupling

/-- **The block given an adaptive view**: if at the view `x`'s coins every shift `τ` of the block is made by a mask
in `M` the view does not see, the block is uniform given `x`. -/
theorem prEvent_block {B : Type} [Fintype B] [AddCommGroup B] (M : AddSubgroup Col) [Fintype M]
    [SampleableType M] (t : Col) (blk : Col →+ B) (ω : Ω) (x : V)
    (h : ∀ τ, ∃ ρ ∈ M, A.lin (A.coins ω x) ρ = 0 ∧ blk ρ = τ) (β : B) :
    Pr{let r ← $ᵗ M}[A.run ω (t + r) = x ∧ blk (t + r) = β] =
      Pr{let r ← $ᵗ M}[A.run ω (t + r) = x] * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  refine V5z.Coupling.prEvent_block (fun r : M ↦ A.run ω (t + r)) (fun r : M ↦ blk (t + r)) x
    (fun τ ↦ ?_) β
  obtain ⟨ρ, hM, hv, hb⟩ := h τ
  refine ⟨⟨ρ, hM⟩, fun r hr ↦ ?_⟩
  have e : t + ↑(r + ⟨ρ, hM⟩ : M) = (t + r) + ρ := by
    simp only [AddSubgroup.coe_add]
    abel
  show A.run ω (t + ↑(r + ⟨ρ, hM⟩ : M)) = x ∧ blk (t + ↑(r + ⟨ρ, hM⟩ : M)) = blk (t + r) + τ
  rw [e]
  refine ⟨?_, by rw [map_add, hb]⟩
  rw [A.run_add_of_lin ω _ _ (by rw [hr, hv])]
  exact hr

end Adaptive

end V5z.Coupling
