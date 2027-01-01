/-
  LeanPcs.Protocol.FieldOracle

  Uniform sampling of `K` and of the challenge field `E`, as ArkLib's framework requires of a
  challenge type.
-/

module

public import LeanPcs.Protocol.Field
public import ArkLib.OracleReduction.OracleInterface
public import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Uniform sampling of the fields

`SampleableType E` (`instSampleableTypeE`): the uniform sampler ArkLib requires of every challenge
type. `E` is sampled as three independent limbs through `E.ofLimbs` (`limbsEquiv`); the `K`
sampler it is built from (`instSampleableTypeK`) reads a uniform `Fin (2^64)` as a bit pattern
through `BitVec.ofFin` and `K.ofBitVec` (`finEquivK`). Neither enumerates its field: `Fintype K`
is proof-only, and a sampler built from it would enumerate `2^64` elements at initialization. The
`K` sampler is only the building block of the `E` sampler; no challenge is drawn in `K`.
-/

open LeanPCS

namespace LeanPcs.Protocol

open Spec.Field CompPoly OracleComp

@[expose] public section

/-! ## Sampling -/

/-- `K` as the `2^64` bit patterns, the `BitVec` view of `Fin (2^64)`. -/
def finEquivK : Fin (2 ^ 64) ≃ K where
  toFun := fun i ↦ K.ofBitVec (BitVec.ofFin i)
  invFun := fun x ↦ x.toBitVec.toFin
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uniform sampling of `K`: a uniform `Fin (2^64)` read as a bit pattern. It is only the
building block of the `E` sampler; no challenge of the protocol is drawn in `K`. -/
instance instSampleableTypeK : SampleableType K :=
  haveI : NeZero (2 ^ 64) := ⟨by norm_num⟩
  SampleableType.ofEquiv finEquivK

/-- `E` as its three limbs. -/
def limbsEquiv : Vector K 3 ≃ E where
  toFun := fun v ↦ E.ofLimbs v[0] v[1] v[2]
  invFun := fun x ↦ #v[x.c0, x.c1, x.c2]
  left_inv v := Vector.ext fun i hi ↦ by
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  right_inv _ := rfl

/-- Uniform sampling of `E`: three independent uniform limbs. -/
instance instSampleableTypeE : SampleableType E := SampleableType.ofEquiv limbsEquiv

end
end LeanPcs.Protocol
