-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP0). The finrank proof is `formal/EndToEnd/ZK/PcsGroup1Alg.lean`'s
-- `finrank_KE`, restated on mumbai's fields alone.
import LeanVM.Protocol.Field

/-!
# `K ⊂ E`: the fields of v5z

v5z's algebra (`Kc5`, `ZkAlg`: Frobenius, trace, Lemma 4) is stated over **abstract** fields `K ⊂ E` with

  `[Field K] [Field E] [Algebra K E] [Fintype K] [Fintype E] [CharP E 2] [CubicOver K E]`,

`CubicOver K E` saying `finrank K E = 3`; everything that runs mumbai's WHIR (`View`, `Layout`, the openings) is
stated over **mumbai's concrete fields** `LeanVM.Parameters.K = BF64` and `LeanVM.Parameters.E = BF64.Ext3`
(CompPoly), whose embedding `ofK` is `algebraMap K E` by `rfl`. The instance below is the bridge: the abstract
lemmas apply to the concrete fields.

**The answer to the plan's check (R6).** `BF64.Ext3` carries `Algebra BF64 BF64.Ext3` (CompPoly; mumbai's `ofK a`
is `algebraMap K E a` by `rfl`), `CharP BF64.Ext3 2` and `CharP BF64 2` (CompPoly), and `finrank BF64 BF64.Ext3 = 3`
(`finrank_KE`, by counting: `|E| = 2^192 = |K|^3`).
-/

namespace V5zCore

/-- **`E` is a cubic extension of `K`**: `[E : K] = 3`. -/
class CubicOver (K E : Type*) [Field K] [Field E] [Algebra K E] : Prop where
  finrank_eq : Module.finrank K E = 3

open LeanVM.Parameters LeanVM.Protocol

/-- mumbai's embedding is the algebra map. -/
theorem ofK_eq_algebraMap (a : K) : ofK a = algebraMap K E a := rfl

/-- **`[E : K] = 3`** for mumbai's `K = BF64`, `E = BF64.Ext3`. -/
theorem finrank_KE : Module.finrank K E = 3 := by
  have : Module.Finite K E := Module.Finite.of_finite
  have h := Module.card_eq_pow_finrank (K := K) (V := E)
  rw [card_E, BF64.card_bf64, ← pow_mul] at h
  have := Nat.pow_right_injective (le_refl 2) h
  omega

instance : CubicOver K E := ⟨finrank_KE⟩

/-- The concrete fields meet every hypothesis of the abstract algebra. -/
example : CharP E 2 := inferInstance
example : CharP K 2 := inferInstance

end V5zCore
