module

public import Base.Field.F192
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import Common.FieldBridge
public import LeanVM.Protocol.FieldOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section

/-!
# The statement's fields are `Primitives.F64` and `Primitives.F192`

`Spec.Field`'s `K` and `E` (machine words, the Rust's `F64` and `F192`) are CompPoly's `BF64` and
`BF64.Ext3` as fields (`common`'s `K.ringEquivBF`, `E.ringEquivExt`), which are `Primitives.F64`
and `Primitives.F192`. Here, in the words of `Base.Field.F192`:

* `F64.ringEquivK : F64 ≃+* K` and `F192.ringEquivE : F192 ≃+* E`, the words unchanged
  (`F64.toU64_toBF`, `F192.c0_toExt`, …): a `K` word is the `F64` of its lane, an `E` word the
  `F192` of its three limbs (`F192.toExt_eq_new`);
* the embedding of `K` in `E` is `F192.ofF64` (`F192.toExt_ofK`), `F192.Y` is `E`'s `y`;
* the uniform samplers agree: `K`'s and `E`'s, read through the isomorphisms, are `F64`'s and
  `F192`'s (`F64.map_uniform_toBF`, `F192.map_uniform_toExt`), as are the reverse readings.
-/

open OracleComp CompPoly.Extension LeanVM.Parameters

namespace Primitives

namespace F64

/-- **`F64` is the statement's `K`**, as fields: the word unchanged. -/
def ringEquivK : F64 ≃+* K := K.ringEquivBF.symm

@[simp] theorem ringEquivK_apply (a : F64) : ringEquivK a = K.ofBF a := rfl

@[simp] theorem ringEquivK_symm_apply (a : K) : ringEquivK.symm a = a.toBF := rfl

@[simp] theorem toU64_toBF (a : K) : toU64 a.toBF = a.lane := rfl

@[simp] theorem lane_ofBF (a : F64) : (K.ofBF a).lane = a.toU64 := rfl

@[simp] theorem toBF_ofLane (w : UInt64) : (K.ofLane w).toBF = ofU64 w := rfl

end F64

namespace F192

/-- **`F192` is the statement's `E`**, as fields: the limbs unchanged. -/
def ringEquivE : F192 ≃+* E := E.ringEquivExt.symm

@[simp] theorem ringEquivE_apply (a : F192) : ringEquivE a = E.ofExt a := rfl

@[simp] theorem ringEquivE_symm_apply (a : E) : ringEquivE.symm a = a.toExt := rfl

@[simp] theorem c0_toExt (x : E) : c0 x.toExt = x.c0.lane := rfl

@[simp] theorem c1_toExt (x : E) : c1 x.toExt = x.c1.lane := rfl

@[simp] theorem c2_toExt (x : E) : c2 x.toExt = x.c2.lane := rfl

@[simp] theorem limb_toExt (x : E) (i : Fin 3) : limb x.toExt i = (x.limb i).toBF :=
  (E.toBF_limb x i).symm

/-- `K ⊂ E` is `F64 ⊂ F192`. -/
@[simp] theorem toExt_ofK (a : K) : (ofK a).toExt = ofF64 a.toBF := E.toExt_ofK a

end F192

end Primitives

/-- info: 'Primitives.F192.toExt_ofK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Primitives.F192.toExt_ofK
