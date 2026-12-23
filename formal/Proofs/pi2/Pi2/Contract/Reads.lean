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

omit C in
theorem toE_beNat8 {b : Bytes} (h : b.length = 8) : toE (beNat b) = ofK (Pi2.beK b) := by
  have hb := beNat_lt8 h
  have := toE_calldata8 h
  rwa [wordModulus, Nat.mod_eq_of_lt (by omega)] at this

/-- The eight bytes at offset `o` of the calldata: an 8-byte word node, its element. -/
theorem word8_is {i o : Nat} (h : C.L[i]? = some (.calldata (base + o) 8)) (ho : base + o + 8 ≤ C.d.length) :
    C.Is i (ofK (Pi2.beK ((C.d.drop (base + o)).take 8))) := by
  refine ⟨?_, by simp [isWord, h]⟩
  rw [Ctx.V, Base.Evm.V, ← Ctx.W, C.W_input h (by omega) ho, toE_beNat8 (by simp; omega)]

/-- A claim hash's five words. -/
def hashLimbs (b : Bytes) : List E := (List.range 5).map fun k ↦ ofK (Pi2.beK (slice b (8 * k) (8 * k + 8)))

theorem hashLimbs_is {p : Nat} {b : Bytes} (hb : C.At p b) :
    Holds ((List.range 5).mapM fun k ↦ look C.ix (.calldata (base + p + 8 * k) 8)) fun ws ↦ C.IsL ws (hashLimbs b) := by
  refine holds_mapM _ fun k hk i hi ↦ ?_
  have hk5 : k < 5 := List.mem_range.mp hk
  have hl := look_spec C.hix hi
  rw [show base + p + 8 * k = base + (p + 8 * k) by omega] at hl
  have e : slice b (8 * k) (8 * k + 8) = (C.d.drop (base + (p + 8 * k))).take 8 := by
    rw [hb.1]
    simp only [slice, Nat.add_sub_cancel_left, List.drop_take, List.take_take, List.drop_drop]
    rw [show min 8 (40 - 8 * k) = 8 by omega, Nat.add_assoc]
  rw [e]
  exact C.word8_is hl (by have := hb.2; omega)

/-- **A claim hash**: its 40 bytes at its position, its five words the nodes of its 8-byte reads. -/
theorem Sim.hashWords :
    C.Sim (hashWordsR C.ix) (Spec.Pi2.take (m := Id) 40) fun r b ↦ C.At r.2 b ∧ C.IsL r.1 (hashLimbs b) := by
  refine Sim.congr_right C (s' := Spec.Pi2.take 40 >>= Pure.pure) (fun c ↦ by rw [bind_pure]) ?_
  unfold hashWordsR
  refine Sim.bind C (Sim.take C 40) (fun _ ↦ RMono.bind (RMono.lift _) fun _ ↦ RMono.pure _)
    fun p b hb ↦ Sim.liftL C (C.hashLimbs_is hb) (fun _ ↦ RMono.pure _) fun ws hws ↦ Sim.pure C ⟨hb, hws⟩

/-- The accumulators of the public data's reads, claim hashes only. -/
def PubRel (acc : List Nat × List Nat × List Nat) (accE : List E × List Bytes × List Bytes) : Prop :=
  C.IsL acc.1 accE.1 ∧ List.Forall₂ C.At acc.2.1 accE.2.1 ∧ acc.2.2 = [] ∧ accE.2.2 = []

/-- **The public data**, when it is claim hashes only. -/
theorem Sim.readPublic {reads : List Read} (hreads : ∀ r ∈ reads, r = .hash) {st : List Nat} {ste : List E}
    (hst : C.IsL st ste) :
    C.Sim (readPublicR C.ix reads st) (Spec.Pi2.readPublic (m := Id) reads ste) C.PubRel := by
  unfold readPublicR Spec.Pi2.readPublic
  refine Sim.foldlM C _ (fun acc r ↦ ?_) (fun r hr acc accE h ↦ ?_) _ _ ⟨hst, List.Forall₂.nil, rfl, rfl⟩
  · rcases r with _ | _ | _ | _ | _
    · exact RMono.bind (RMono.bind (Sim.take C _).1 fun _ ↦ RMono.lift _) fun _ ↦ RMono.pure _
    · exact RMono.bind (Sim.nextRoot C).1 fun _ ↦ RMono.pure _
    · exact RMono.bind (Sim.input C 24 (le_refl _)).1 fun _ ↦ RMono.pure _
    · exact RMono.bind (Sim.input C 20 (by omega)).1 fun _ ↦ RMono.pure _
    · exact RMono.bind (Sim.hashWords C).1 fun _ ↦ RMono.pure _
  · obtain rfl := hreads r hr
    obtain ⟨s, hs, rs⟩ := accE
    obtain ⟨hR1, hR2, hR3, hR4⟩ := h
    simp only at hR1 hR2 hR3 hR4 ⊢
    refine Sim.bind C (Sim.hashWords C) (fun _ ↦ RMono.pure _) fun r b hrb ↦ Sim.pure C ?_
    exact ⟨List.rel_append hR1 hrb.2, List.rel_append hR2 (List.Forall₂.cons hrb.1 List.Forall₂.nil), hR3, hR4⟩

end Ctx

/-! ## Monotonicity of the replay's channel steps -/

theorem RMono.takeR (n : Nat) : RMono (Pi2.Contract.takeR n) := fun _ _ _ h ↦ by
  cases h; exact ⟨Nat.le_add_right _ _, List.prefix_refl _⟩

theorem RMono.requireNonzeroR (i : Nat) : RMono (Pi2.Contract.requireNonzeroR i) := fun _ _ _ h ↦ by
  cases h; exact ⟨le_refl _, List.prefix_append _ _⟩

theorem RMono.finishR : RMono Pi2.Contract.finishR := fun _ _ _ h ↦ by
  cases h; exact ⟨le_refl _, List.prefix_refl _⟩

theorem RMono.inputR (ix : Index) (n : Nat) : RMono (Pi2.Contract.inputR ix n) :=
  RMono.bind (RMono.takeR n) fun _ ↦ RMono.lift _

theorem RMono.sampleR (ix : Index) : RMono (Pi2.Contract.sampleR ix) := fun rs a rs' h ↦ by
  unfold Pi2.Contract.sampleR at h
  rcases hh : look ix (.hash rs.state (base + rs.absorbed) (base + rs.cursor)) with _ | h'
  · simp [hh] at h
  rcases hl : look ix (.low h') with _ | l
  · simp [hh, hl] at h
  simp only [hh, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨le_refl _, List.prefix_refl _⟩

theorem RMono.nextScalarsR (ix : Index) (n : Nat) : RMono (Pi2.Contract.nextScalarsR ix n) :=
  RMono.mapM _ fun _ ↦ RMono.inputR ix 24

theorem RMono.nextRootR (ix : Index) : RMono (Pi2.Contract.nextRootR ix) :=
  RMono.bind (RMono.takeR 40) fun _ ↦ RMono.lift _

theorem RMono.hashWordsR (ix : Index) : RMono (Pi2.Contract.hashWordsR ix) :=
  RMono.bind (RMono.takeR 40) fun _ ↦ RMono.bind (RMono.lift _) fun _ ↦ RMono.pure _

theorem RMono.failure {α : Type} : RMono (Alternative.failure : RecM α) := fun rs _ _ h ↦ by
  have e : (Alternative.failure : RecM α) rs = none := by
    show (StateT.run (Alternative.failure : RecM α) rs) = none
    rw [StateT.run_failure]
    rfl
  rw [e] at h
  cases h

/-- Monotonicity of a replay step, by its parts. -/
syntax "rmono" : tactic

macro_rules
  | `(tactic| rmono) => `(tactic| first
    | exact RMono.pure _
    | exact RMono.lift _
    | exact RMono.failure
    | exact RMono.takeR _
    | exact RMono.requireNonzeroR _
    | exact RMono.finishR
    | exact RMono.inputR _ _
    | exact RMono.sampleR _
    | exact RMono.nextScalarsR _ _
    | exact RMono.nextRootR _
    | exact RMono.hashWordsR _
    | exact RMono.bind (by rmono) (fun _ ↦ by rmono)
    | exact RMono.foldlM _ (fun _ _ ↦ by rmono) _
    | exact RMono.mapM _ (fun _ ↦ by rmono)
    | (split <;> rmono))

end Pi2.Contract

end
