-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E; `docs/membership/V5Z.md` §2 "Claims", `docs/ZK_PLAIN_WHIR.md` §3).
import MaskBad.Coins

/-!
# (N2) at v5z's claim points

(N2) asks the claim point's in-lane part `P^in` to have two coordinates outside `K` (then `H ↦ H(P^in)` maps onto
`E`, `ZkAlg.mleK_surjective_of_two`). v5z's `W` and `T` claims take their in-lane coordinates from the point `s` in
the novel basis: coordinate `b` is `Ŵ_b(s)`, `Ŵ_b` the normalized subspace polynomial of `span(1, Y, …, Y^{b−1})`
in `K`. Such a polynomial is additive, has its coefficients in `K` (so it commutes with the Frobenius,
`commute_frob_of_aeval`) and its roots in `K`. **Then `Ŵ_b(s) ∈ K` only when `s ∈ K`** (`inK_of_linearized`):
`φ(Ŵ(s)) = Ŵ(s)` gives `Ŵ(φ s + s) = 0`, so `c = φ s + s ∈ K`, so `φ² s = s + 2c = s` and `s = φ³ s = φ s`.

So (N2) holds at both claim points unless `s ∈ K` (`n2_of_linearized`), for at most `|K|` of the `|E|` values of
`s` (`card_claimPoints_bad`: `2^64 / 2^192 = 2^-128` for both tables together; the verifier does not reject `s ∈ K`: v5z counts it in `ε_rev`).
-/

set_option linter.unusedSectionVars false

namespace MaskBad

open Finset V5zCore ZkAlg

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E] [CubicOver K E] [CharP E 2]

/-- **A linearized polynomial with coefficients in `K` and roots in `K` keeps `s` out of `K`**: `W(s) ∈ K` only for
`s ∈ K`. -/
theorem inK_of_linearized {W : E → E} (hadd : ∀ x y, W (x + y) = W x + W y)
    (hfrob : ∀ x, W (frob K E x) = frob K E (W x)) (hker : ∀ x, W x = 0 → InK K x) {s : E}
    (hs : InK K (W s)) : InK K s := by
  have hW : frob K E (W s) = W s := (frob_eq_self_iff _).2 hs
  -- `c = φ s + s` is a root, so in `K`
  have hc : InK K (frob K E s + s) := hker _ (by
    rw [hadd, hfrob, hW, CharTwo.add_self_eq_zero])
  have hc' : frob K E (frob K E s + s) = frob K E s + s := (frob_eq_self_iff _).2 hc
  rw [map_add] at hc'
  -- `φ² s = s`
  have h2 : frob K E (frob K E s) = s := add_right_cancel (hc'.trans (add_comm _ _))
  -- `s = φ³ s = φ s`
  have h3 : frob K E s = s := by
    have := frob_frob_frob (K := K) s
    rw [h2] at this
    exact this
  exact (frob_eq_self_iff _).1 h3

/-- A polynomial with coefficients in `K` commutes with the Frobenius. -/
theorem commute_frob_of_aeval (f : Polynomial K) (x : E) :
    Polynomial.aeval (frob K E x) f = frob K E (Polynomial.aeval x f) :=
  Polynomial.aeval_algHom_apply (frob K E) x f

/-- **(N2) at a structured point**: if two in-lane coordinates are `W₁(s)`, `W₂(s)` for linearized `W₁`, `W₂`
(coefficients and roots in `K`) and `s ∉ K`, then `V ↦ V(P^in)` maps onto `E`. -/
theorem n2_of_linearized {d : ℕ} (pin : Fin d → E) {b₁ b₂ : Fin d} (hb : b₁ ≠ b₂) (W₁ W₂ : E → E) {s : E}
    (h₁ : pin b₁ = W₁ s) (h₂ : pin b₂ = W₂ s)
    (hadd₁ : ∀ x y, W₁ (x + y) = W₁ x + W₁ y) (hfrob₁ : ∀ x, W₁ (frob K E x) = frob K E (W₁ x))
    (hker₁ : ∀ x, W₁ x = 0 → InK K x)
    (hadd₂ : ∀ x y, W₂ (x + y) = W₂ x + W₂ y) (hfrob₂ : ∀ x, W₂ (frob K E x) = frob K E (W₂ x))
    (hker₂ : ∀ x, W₂ x = 0 → InK K x) (hs : ¬ InK K s) :
    Function.Surjective (fun V : (Fin d → Bool) → K ↦ mleK V pin) :=
  mleK_surjective_of_two pin hb
    (by rw [h₁]; exact fun h ↦ hs (inK_of_linearized hadd₁ hfrob₁ hker₁ h))
    (by rw [h₂]; exact fun h ↦ hs (inK_of_linearized hadd₂ hfrob₂ hker₂ h))

open scoped Classical in
/-- **The claim points' bad share**: the `s` at which some structured coordinate `W_b(s)` lies in `K` are at most
`|K|` (those in `K`), for any family of linearized `W_b` (both tables' coordinates together). -/
theorem card_claimPoints_bad {ι : Type*} (W : ι → E → E) (B : Finset ι)
    (hadd : ∀ b ∈ B, ∀ x y, W b (x + y) = W b x + W b y)
    (hfrob : ∀ b ∈ B, ∀ x, W b (frob K E x) = frob K E (W b x))
    (hker : ∀ b ∈ B, ∀ x, W b x = 0 → InK K x) :
    (univ.filter fun s : E ↦ ∃ b ∈ B, InK K (W b s)).card ≤ Fintype.card K := by
  have hK : (univ.filter fun s : E ↦ InK K s).card = Fintype.card K := by
    have : (univ.filter fun x : E ↦ InK K x) = univ.image (algebraMap K E) := by
      ext x; simp [InK, eq_comm]
    rw [this, card_image_of_injective _ (algebraMap K E).injective, card_univ]
  rw [← hK]
  exact card_le_card fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    obtain ⟨b, hb, h⟩ := hs
    exact inK_of_linearized (hadd b hb) (hfrob b hb) (hker b hb) h

end MaskBad
