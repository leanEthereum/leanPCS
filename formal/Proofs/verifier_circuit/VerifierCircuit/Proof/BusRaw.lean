module

public import VerifierCircuit.Proof.BusSide

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

abbrev RawAction {α : Type} (w : Word → UInt64) (f : Build α) := Reads w f (fun _ => True)

theorem Reads.raw {α : Type} {w : Word → UInt64} {f : Build α} {P : α → Prop} (h : Reads w f P) : RawAction w f :=
  h.imp (fun _ _ => trivial)

theorem RawAction.bind {α β : Type} {w : Word → UInt64} {f : Build α} {g : α → Build β}
    (hf : RawAction w f) (hg : ∀ a, RawAction w (g a)) : RawAction w (f >>= g) :=
  Reads.bind hf hg (fun _ _ _ _ => trivial)

theorem RawAction.fold {α β : Type} {w : Word → UInt64} (f : β → α → Build β)
    (hf : ∀ b a, RawAction w (f b a)) (xs : List α) (b : β) : RawAction w (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact Reads.pure w _ trivial
  | cons x xs ih => exact (hf b x).bind (fun a => ih a)

theorem RawAction.mapList {α β : Type} {w : Word → UInt64} (f : α → Build β)
    (hf : ∀ x, RawAction w (f x)) (xs : List α) : RawAction w (xs.mapM f) := by
  induction xs with
  | nil => exact Reads.pure w _ trivial
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (hf x).bind (fun _ => ih.bind (fun _ => Reads.pure w _ trivial))

theorem sideBlock_raw (w : Word → UInt64) (h : BaseWords w) (ws pads : List Val) (shift : Val) (side : Nat)
    (p : FormGrid × Val) (z : Val × LeanVM.Protocol.Verifier.BusBlock) :
    RawAction w (sideBlock ws pads shift side p z) := by
  rcases z with ⟨sel,b⟩
  unfold sideBlock
  apply (blockForm_stock w h b ws shift).raw.bind
  intro f
  apply (addForm_values w h _ f sel (fun _ => 0)).raw.bind
  intro g
  repeat with_reducible first
    | exact Reads.pure w _ trivial
    | apply (mul_reads w h.oneExt h.zeroExt _ _).raw.bind
    | apply (Emits.reads (add_emits w h.oneExt _ _)).raw.bind
    | apply (form_evaluate_stock w h _ _).raw.bind
    | intro x

end VerifierCircuit.Proof
