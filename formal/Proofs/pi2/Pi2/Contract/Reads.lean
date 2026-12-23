module

public import Pi2.Contract.Arith

/-!
# The replay's reads are the verifier's

The stream's reads, step by step: a scalar (`Sim.nextScalar`), scalars, a root (`Sim.nextRoot`: its 40 bytes the
stream's at the replay's position), a claim hash (`Sim.hashWords`: its 40 bytes, its five words the nodes of its
8-byte reads), the public data when it is claim hashes only (`Sim.readPublic`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

namespace Ctx

variable (C : Ctx)

/-! ## More composition -/

/-- A replay step that reads no channel and has no verifier counterpart. -/
theorem Sim.liftL {α α' β : Type} {p : Option α} {f : α → RecM α'} {s : ChanM Id β} {Q : α → Prop}
    {P : α' → β → Prop} (hp : Holds p Q) (hm : ∀ a, RMono (f a)) (hf : ∀ a, Q a → C.Sim (f a) s P) :
    C.Sim (Pi2.Contract.lift p >>= f) s P := by
  refine ⟨RMono.bind (RMono.lift p) hm, fun rs c a' rs' hR hr ↦ ?_⟩
  rw [rec_bind] at hr
  unfold Pi2.Contract.lift at hr
  rcases hpa : p with _ | a <;> rw [hpa] at hr
  · cases hr
  exact (hf a (hp a hpa)).2 rs c a' rs' hR hr

/-- A verifier step whose result is mapped. -/
theorem Sim.mapRight {α β β' : Type} {r : RecM α} {s : ChanM Id β} {P : α → β → Prop} {f : β → β'}
    {Q : α → β' → Prop} (h : C.Sim r s P) (hPQ : ∀ a b, P a b → Q a (f b)) :
    C.Sim r (s >>= fun b ↦ Pure.pure (f b)) Q := by
  refine ⟨h.1, fun rs c a rs' hR hr ↦ ?_⟩
  obtain ⟨ok, bad⟩ := h.2 rs c a rs' hR hr
  rw [runS_bind]
  refine ⟨fun g ↦ ?_, fun g ↦ by rw [bad g]⟩
  obtain ⟨b, c', hs, hP, hR'⟩ := ok g
  rw [hs]
  exact ⟨f b, c', rfl, hPQ a b hP, hR'⟩

/-! ## Reads -/

/-- **A scalar**: the value node of the element its 24 bytes encode. -/
theorem Sim.nextScalar : C.Sim (inputR C.ix 24) (Spec.Pi2.nextScalar (m := Id)) fun i e ↦ C.Is i e := by
  refine Sim.mapRight C (Sim.input C 24 (le_refl _)) fun i b ⟨hl, hw, hi⟩ ↦ ⟨?_, hi⟩
  rw [Ctx.V, Base.Evm.V, ← Ctx.W, hw, scalarOfBytes_eq hl]

/-- **Scalars.** -/
theorem Sim.nextScalars (count : Nat) :
    C.Sim (nextScalarsR C.ix count) (Spec.Pi2.nextScalars (m := Id) count) fun is es ↦ C.IsL is es :=
  Sim.mapM C _ (fun _ ↦ (Sim.input C 24 (by omega)).1) fun _ _ ↦ Sim.nextScalar C

/-- The 40 bytes at the replay's position. -/
def At (p : Nat) (b : Bytes) : Prop := b = (C.d.drop (base + p)).take 40 ∧ base + p + 40 ≤ C.d.length

omit C in
/-- `next_root`'s two reads are one of 40 bytes. -/
theorem runS_nextRoot (c : Chan) : runS (Spec.Pi2.nextRoot (m := Id)) c =
    runS (Spec.Pi2.take 40 >>= fun b ↦ Pure.pure ((Pi1.rootHeadOfBytes (b.take 16),
      Pi1.scalarOfBytes (b.drop 16)), b)) c := by
  unfold Spec.Pi2.nextRoot
  rw [runS_bind, runS_bind, runS_take, runS_take]
  by_cases h40 : c.cursor + 40 ≤ c.data.length
  · simp only [show c.cursor + 16 ≤ c.data.length by omega, h40, ↓reduceIte]
    rw [runS_bind, runS_take]
    simp only [show c.cursor + 16 + 24 ≤ c.data.length by omega, ↓reduceIte]
    have e : slice c.data c.cursor (c.cursor + 16) ++ slice c.data (c.cursor + 16) (c.cursor + 16 + 24) =
        slice c.data c.cursor (c.cursor + 40) := by
      simp only [slice, Nat.add_sub_cancel_left]
      rw [show (40 : Nat) = 16 + 24 from rfl, List.take_add, List.drop_drop]
    have l16 : (slice c.data c.cursor (c.cursor + 16)).length = 16 := by simp [slice]; omega
    rw [runS_pure, runS_pure, ← e, List.take_left' l16, List.drop_left' l16]
  · simp only [h40, ↓reduceIte]
    by_cases h16 : c.cursor + 16 ≤ c.data.length
    · simp only [h16, ↓reduceIte]
      rw [runS_bind, runS_take]
      simp only [show ¬ (c.cursor + 16 + 24 ≤ c.data.length) by omega, ↓reduceIte]
    · simp only [h16, ↓reduceIte]

/-- A verifier step may be replaced by one that runs the same. -/
theorem Sim.congr_right {α β : Type} {r : RecM α} {s s' : ChanM Id β} {P : α → β → Prop}
    (e : ∀ c, runS s c = runS s' c) (h : C.Sim r s' P) : C.Sim r s P := by
  refine ⟨h.1, fun rs c a rs' hR hr ↦ ?_⟩
  rw [e c]
  exact h.2 rs c a rs' hR hr

/-- **A root**: its 40 bytes the stream's at its position. -/
theorem Sim.nextRoot :
    C.Sim (nextRootR C.ix) (Spec.Pi2.nextRoot (m := Id)) fun r b ↦ C.At r.2 b.2 := by
  refine Sim.congr_right C runS_nextRoot ?_
  unfold nextRootR
  refine Sim.bind C (Sim.take C 40) (fun _ ↦ RMono.lift _) fun p b hb ↦ Sim.lift C ?_
  apply Holds.bind
  intro x _
  apply Holds.bind
  intro y _
  exact Holds.pure hb

end Ctx

end Pi2.Contract

end
