-- New here: SHAKE256-320 at a function as the kit's sponge, its calls logged.
module

public import Pi1.Complete.Bad.Bus.Main
public import Pi1.Complete.Bad.Chain.Sponge

/-!
# SHAKE256-320 at a function

SHAKE256-320 over the permutation `g` (in `Id`) is the kit's sponge over the blocks of its input with the suffix byte
(`shakeBlocks`): its digest is the digest part of the sponge's end (`shake_eq`). Over the logging permutation
(`logPerm g`, `Bus.Main`) it logs exactly the sponge's inputs, newest first (`shake_log`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs Pi1.Sound.Rate

/-- **The blocks SHAKE256-320 absorbs** for `x`: its padding with the suffix byte. -/
def shakeBlocks (x : Spec.Bytes) : List (Common.DigestBytes320 × Common.KRest320) :=
  pcsKit.pad.pad (x ++ [shakeTag])

/-- The kit's sponge in `Id` at `g` is the sponge's end. -/
theorem absorbAll_id (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List (Common.DigestBytes320 × Common.KRest320)),
      Id.run (Common.absorbAll (fun y ↦ pcsKit.state <$> (pure (g (pcsKit.state.symm y)) : Id KeccakState)) s bs) =
        spongeEnd g s bs
  | _, [] => rfl
  | s, B :: bs => by
    rw [absorbAll_cons, spongeEnd_cons, ← absorbAll_id g _ bs, kitAt_eq]
    rfl

/-- **The kit's sponge over the logging permutation** logs the sponge's inputs, newest first. -/
theorem absorbAll_log (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List (Common.DigestBytes320 × Common.KRest320)) (L : List KeccakState),
      (Common.absorbAll (fun y ↦ pcsKit.state <$> logPerm g (pcsKit.state.symm y)) s bs).run L =
        (spongeEnd g s bs, (spongeInputs g s bs).reverse ++ L)
  | _, [], _ => rfl
  | s, B :: bs, L => by
    rw [absorbAll_cons, StateT.run_bind]
    have h1 : (pcsKit.state <$> logPerm g (pcsKit.state.symm (Common.absorb s B))).run L =
        (kitAt g (Common.absorb s B), pcsKit.state.symm (Common.absorb s B) :: L) := by
      rw [kitAt_eq]; rfl
    rw [h1]
    show StateT.run (Common.absorbAll (fun y ↦ pcsKit.state <$> logPerm g (pcsKit.state.symm y))
      (kitAt g (Common.absorb s B)) bs) (pcsKit.state.symm (Common.absorb s B) :: L) = _
    rw [absorbAll_log g _ bs, spongeEnd_cons, spongeInputs_cons, List.reverse_cons, List.append_assoc]
    rfl

/-- **SHAKE256-320 at `g`** is the digest of the sponge's end over its blocks. -/
theorem shake_eq (g : KeccakState → KeccakState) (x : Spec.Bytes) :
    Id.run (shake256_320With (fun z ↦ (pure (g z) : Id KeccakState)) x) =
      pcsKit.digest.symm (spongeEnd g pcsKit.iv (shakeBlocks x)).1.1 := by
  rw [← pcsHashWith_shake, pcsHashWith_eq_kit]
  unfold LeanVM.RpmVcv.SpongeKit.hashWith Common.spongeWith
  show pcsKit.digest.symm (Id.run (Common.absorbAll _ pcsKit.iv (shakeBlocks x))).1.1 = _
  rw [absorbAll_id]

/-- **The kit's hash over the logging permutation**: its value at `g`, the sponge's inputs logged. -/
theorem hashWith_log (g : KeccakState → KeccakState) (m : Spec.Bytes) (L : List KeccakState) :
    (pcsKit.hashWith (logPerm g) m).run L =
      (pcsKit.digest.symm (spongeEnd g pcsKit.iv (pcsKit.pad.pad m)).1.1,
        (spongeInputs g pcsKit.iv (pcsKit.pad.pad m)).reverse ++ L) := by
  unfold LeanVM.RpmVcv.SpongeKit.hashWith Common.spongeWith
  rw [StateT.run_map, StateT.run_map, absorbAll_log]
  rfl

/-- **SHAKE256-320 over the logging permutation**: its value at `g`, the sponge's inputs logged. -/
theorem shake_log (g : KeccakState → KeccakState) (x : Spec.Bytes) (L : List KeccakState) :
    (shake256_320With (logPerm g) x).run L =
      (Id.run (shake256_320With (fun z ↦ (pure (g z) : Id KeccakState)) x),
        (spongeInputs g pcsKit.iv (shakeBlocks x)).reverse ++ L) := by
  rw [shake_eq, ← pcsHashWith_shake, pcsHashWith_eq_kit, hashWith_log]
  rfl

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.shake_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.shake_log
