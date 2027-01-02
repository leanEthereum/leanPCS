module

public import VerifierCircuit.Proof.ComposePinsStep
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Protocol.KeccakHash Pins
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private theorem guardedVector {α β : Type} {n} (v : Vector α n) (f : α → Build β)
    (h : ∀ x, Guarded [] (f x)) : Guarded [] (v.mapM f) := by
  intro s a t run st
  have eq : Array.toList <$> (Vector.toArray <$> v.mapM f) = v.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  exact Guarded.list _ (fun x _ => h x) (x := a.toList) (by rw [← eq]; simp only [StateT.run_map,run]; rfl) st

private theorem withFreeWord {α : Type} (v : UInt64) (f : Word → Build α)
    (h : ∀ w, Guarded [w] (f w)) : Guarded [] (Word.free v >>= f) := by
  intro s a t run st
  change ((Word.free v).run s).bind (fun (w,b) => (f w).run b) = some (a,t) at run
  obtain ⟨⟨w,b⟩,hw,rest⟩ := Option.bind_eq_some_iff.mp run
  have reach : Reach [] s b := Reach.of_quiet (Word.free_quiet v hw st.size) st
  have fresh : s.parent.size ≤ w := by
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj hw)
    exact Nat.le_of_eq st.size
  exact reach.extend (news := [w]) (h w rest reach.state) (by simpa using fresh)

/-- Reading the four public words preserves pin separation and every earlier isolated word. -/
theorem publicWords_pins (i : Vector UInt8 32) : Guarded [] (publicWords i) := by
  unfold publicWords
  apply guardedVector
  intro k
  apply withFreeWord
  intro w
  apply Guarded.bind (Quietly.guarded (Word.expose_quiet w))
  intro _
  apply Guarded.bind (bits_guarded w 0 (by simp))
  intro bs
  apply Quietly.guarded
  exact Quietly.bind (pack_quiet _ _) fun v =>
    Quietly.bind (Val.limbs_quiet v) fun _ => Quietly.pure _

end VerifierCircuit.Proof
