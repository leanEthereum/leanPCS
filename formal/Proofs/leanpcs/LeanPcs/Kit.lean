/-
  LeanPcs.Kit

  leanPCS's hash kit: SHAKE256-320, a root as two scalars.
-/

module

public import LeanPcs.RomCalls
public import LeanPcs.Protocol.OpenWithHash
public import Spec.Prover.Run
public import LeanVM.Protocol.KeccakHash
public import LeanPcs.Field
public import LeanVM.Facts.Lanes
public import LeanVM.Semantics.Lemmas
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import LeanVM.Protocol.OpenPruned
public import LeanVM.Facts.LanesOf
public import LeanVM.Protocol.LeanPcs.OpenPruned

/-!
# leanPCS's hash kit

leanPCS's Merkle trees and seed are of SHAKE256-320, digests of five words, whose messages carry
the suffix byte `shakeTag` in the hash oracle; a commitment's root travels in the proof and in the
sponge as two scalars (`rootScalars`, read by `takeRoot`). This is the hash kit `kit` at which the
random-oracle theorem of the compiled verifier (`LeanPcs.Protocol.Compile.Rom`) reads leanPCS's
verifier (`LeanPcs.run_eq`, in `LeanPcs.WithHash`).
-/

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanPcs.Protocol.Compile LeanVM.Protocol
  LeanVM.Protocol.Compile

/-- The 48 bytes a root takes in a proof: its two scalars. -/
def rootBytes (root : Digest320) : Bytes :=
  (Spec.LeanPcs.rootScalars root).1.toBytes ++ (Spec.LeanPcs.rootScalars root).2.toBytes

theorem length_rootBytes (root : Digest320) : (rootBytes root).length = 48 := by
  rw [rootBytes, List.length_append, length_toBytes, length_toBytes]

/-- A root's bytes are read back, with its scalars. -/
theorem takeRoot_rootBytes (root : Digest320) (rest : Bytes) :
    takeRoot (rootBytes root ++ rest) =
      some (root, (Spec.LeanPcs.rootScalars root).1, (Spec.LeanPcs.rootScalars root).2, rest) := by
  have hg : guard ((Spec.LeanPcs.rootScalars root).2.c2 = 0) = some () := by simp [guard, Spec.LeanPcs.rootScalars]
  simp only [takeRoot, rootBytes, List.append_assoc, takeScalar_toBytes_append, bind,
    Option.bind_some, hg, pure]
  exact congrArg (fun r ↦ some (r, _)) (rootOfScalars_rootScalars root)

/-- **leanPCS's hash kit**: SHAKE256-320, whose messages carry the suffix byte `shakeTag` in the
hash oracle; a root is the 48 bytes of its two scalars in the proof, and those scalars in the
sponge. -/
def kit : HashKit 5 where
  tag := [shakeTag]
  takeRoot bytes := (takeRoot bytes).map fun r ↦ (r.1, r.2.2.2)
  rootBytes := rootBytes
  rootLength := 48
  scalars := Spec.LeanPcs.rootScalars
  ofScalars := rootOfScalars
  ofScalars_scalars := rootOfScalars_rootScalars
  takeRoot_eq_some h := by
    obtain ⟨⟨root, low, high, rest⟩, ht, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact (takeRoot_eq_some ht).2.2.2
  takeRoot_rootBytes root rest := by rw [takeRoot_rootBytes]; rfl
  length_rootBytes := length_rootBytes
  rootLength_pos := by norm_num
  width_le := by norm_num

@[simp] theorem kit_tag : kit.tag = [shakeTag] := rfl

@[simp] theorem kit_scalars : kit.scalars = Spec.LeanPcs.rootScalars := rfl

@[simp] theorem kit_ofScalars : kit.ofScalars = rootOfScalars := rfl

/-- The kit reads a root as `takeRoot` does, the scalars dropped. -/
theorem kit_takeRoot (bytes : Bytes) :
    kit.takeRoot bytes = (takeRoot bytes).map fun r ↦ (r.1, r.2.2.2) := rfl

end LeanPcs
end

@[expose] public section
namespace LeanPcs

open LeanPcs.Protocol.Compile

/-- The state of a run of leanPCS's verifier as the state of a run at the kit, what it read
dropped. -/
def LeanPcsState.toRun (s : LeanPcsState) : RunState 5 := ⟨s.sponge, s.proof, s.roots⟩

end LeanPcs

end
