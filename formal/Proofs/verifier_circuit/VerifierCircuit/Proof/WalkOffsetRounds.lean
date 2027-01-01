module

public import VerifierCircuit.Proof.WalkOffsets

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def ZeroOffsets (xs : List Val) := ∀ x ∈ xs, x.offset=0

theorem BuildReturns.fold {α β : Type} {f : β → α → Build β} {P : β → Prop} {xs : List α} {a : β}
    (ha : P a) (step : ∀ x ∈ xs, ∀ v, P v → BuildReturns (f v x) P) : BuildReturns (xs.foldlM f a) P := by
  induction xs generalizing a with
  | nil => exact BuildReturns.pure ha
  | cons x xs ih =>
    exact (step x (by simp) a ha).bind fun _ h => ih h fun y hy => step y (by simp [hy])

theorem BuildReturns.mapList {α β : Type} {f : α → Build β} {P : β → Prop} (xs : List α)
    (each : ∀ x ∈ xs, BuildReturns (f x) P) : BuildReturns (xs.mapM f) (fun ys => ∀ y ∈ ys, P y) := by
  induction xs with
  | nil => exact BuildReturns.pure (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (each x (by simp)).bind
    intro b hb
    apply (ih (fun z hz => each z (by simp [hz]))).bind
    intro bs hs
    exact BuildReturns.pure (by simpa using And.intro hb hs)

theorem WalkReturns.mapList {α β : Type} {f : α → Walk β} {P : β → Prop} (xs : List α)
    (each : ∀ x ∈ xs, WalkReturns (f x) P) : WalkReturns (xs.mapM f) (fun ys => ∀ y ∈ ys, P y) := by
  induction xs with
  | nil => exact WalkReturns.pure (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (each x (by simp)).bind
    intro b hb
    apply (ih (fun z hz => each z (by simp [hz]))).bind
    intro bs hs
    exact WalkReturns.pure (by simpa using And.intro hb hs)

theorem WalkReturns.imp {α : Type} {f : Walk α} {P Q : α → Prop} (h : WalkReturns f P)
    (law : ∀ a, P a → Q a) : WalkReturns f Q := ⟨fun re => law _ (h.run re)⟩

theorem BuildReturns.imp {α : Type} {f : Build α} {P Q : α → Prop} (h : BuildReturns f P)
    (law : ∀ a, P a → Q a) : BuildReturns f Q := ⟨fun re => law _ (h.run re)⟩

theorem nextScalar_wire : WalkReturns Transcript.nextScalar (fun v => v.cells.isSome ∧ v.offset=0) := by
  unfold Transcript.nextScalar Transcript.next
  simp only [bind_assoc,pure_bind]
  iterate 4 (apply WalkReturns.skip; intro z)
  exact WalkReturns.pure ⟨rfl,rfl⟩

theorem scalars_offsets (n : Nat) : WalkReturns (Transcript.nextScalars n) ZeroOffsets :=
  WalkReturns.mapList _ (fun _ _ => nextScalar_wire.imp (fun _ h => h.2))

theorem add_zero_offsets (a b : Val) (ha : a.offset=0) (hb : b.offset=0) :
    BuildReturns (a.add b) (fun v => v.offset=0) :=
  (add_offset a b).imp (fun _ h => by simpa [ha,hb] using h)

theorem polyEval_zero_offsets (xs : List Val) (r : Val) (hx : ZeroOffsets xs) :
    BuildReturns (polyEval xs r) (fun v => v.offset=0) := by
  unfold polyEval
  apply BuildReturns.fold (P := fun v : Val => v.offset=0) (a := .constant 0) rfl
  intro x hx' a ha
  apply (mul_offset_zero a r (.inl ha)).bind
  exact fun ar har => add_zero_offsets ar x har (hx x (List.mem_reverse.mp hx'))

theorem roundOffsets (n : Nat) (claim : Val) (hc : claim.offset=0) (eq : Option Val) :
    WalkReturns (Transcript.sumcheckRoundPoly n claim eq) ZeroOffsets := by
  have sum (xs : List Val) (h : ZeroOffsets xs) : BuildReturns (xs.foldlM Val.add (.constant 0)) (fun v =>
      v.offset=0) :=
    BuildReturns.fold rfl (fun x hx a ha => add_zero_offsets a x ha (h x hx))
  cases eq with
  | none =>
    apply nextScalar_wire.bind
    intro c hv
    apply (scalars_offsets _).bind
    intro tail ht
    apply (sum tail ht).liftWalk.bind
    intro v h
    apply (add_zero_offsets claim v hc h).liftWalk.bind
    intro d hd
    exact WalkReturns.pure (by simpa [ZeroOffsets,hv.2,hd] using ht)
  | some r =>
    apply (scalars_offsets _).bind
    intro tail ht
    apply (sum tail ht).liftWalk.bind
    intro v h
    apply (mul_offset_zero r v (.inr h)).liftWalk.bind
    intro z hz
    apply (add_zero_offsets claim z hc hz).liftWalk.bind
    intro d hd
    exact WalkReturns.pure (by simpa [ZeroOffsets,hd] using ht)

theorem sumcheck_zero_offsets (n : Nat) (cs : List (Option Val)) (c : Val) (hc : c.offset=0) :
    WalkReturns (sumcheck c n cs) (fun p => p.2.offset=0) := by
  induction cs generalizing c with
  | nil => exact WalkReturns.pure hc
  | cons eq eqs ih =>
    rw [sumcheck_cons]
    apply (roundOffsets n c hc eq).bind
    intro xs hxs
    apply WalkReturns.skip; intro r
    apply (polyEval_zero_offsets xs r hxs).liftWalk.bind
    intro d hd
    apply (ih d hd).bind
    rintro ⟨pt,y⟩ hy
    exact WalkReturns.pure hy

end VerifierCircuit.Proof
