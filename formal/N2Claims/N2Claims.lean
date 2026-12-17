-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E).
import N2Claims.Digits
import N2Claims.Deployed
import N2Claims.Axioms

/-!
# `N2Claims`: (N2) at v5z's deployed claim points

| File | What |
|---|---|
| `Digits.lean` | `w_k = (X² + X)^{∘k}`: additive, commutes with the Frobenius, roots in `K`; `w/(1 + w) ∉ K`, `≠ 1` |
| `Deployed.lean` | the verifier's digits are `w_k`; `W`'s and `T`'s claim points; (N2) for `s ∉ K`; `BadBound` there |
| `Axioms.lean` | the axiom checks |
-/
