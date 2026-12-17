-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-F).
import Coupling.Adaptive
import ZK.PcsFresh

/-!
# `Close` is `ZK.PcsFresh`'s `CloseF`

`Coupling.Close` restates `PcsQuotient.EndToEnd.CloseF` so that `Coupling.Basic` needs only VCVio; the two are the
same proposition, so the coupling's closeness statements feed `CloseF`'s calculus (`trans`, `bind_right`, `close`).
-/

namespace V5z.Coupling

theorem close_iff_closeF {γ : Type} (X Y : ProbComp γ) (ε : ENNReal) :
    Close X Y ε ↔ PcsQuotient.EndToEnd.CloseF X Y ε := Iff.rfl

/-- **Lemma 2, adaptive, as `CloseF`.** -/
theorem Adaptive.closeF {Ω Col V C : Type} [AddCommGroup Col] [AddCommGroup V] (A : Adaptive Ω Col V C)
    (M : AddSubgroup Col) [Fintype M] [SampleableType M] (t t' : Col) (good : Ω → V → Prop)
    (hρ : ∀ ω x, good ω x → ∃ ρ ∈ M, A.lin (A.coins ω x) (t' - t + ρ) = 0) (X : ProbComp Ω) :
    PcsQuotient.EndToEnd.CloseF (X >>= fun ω ↦ (fun r : M ↦ A.run ω (t + r)) <$> ($ᵗ M))
      (X >>= fun ω ↦ (fun r : M ↦ A.run ω (t' + r)) <$> ($ᵗ M))
      (Pr{let ω ← X; let r ← $ᵗ M}[¬ good ω (A.run ω (t + r))]) :=
  A.close M t t' good hρ X

end V5z.Coupling
