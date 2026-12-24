-- New here: the honest writer after C2's commitment: its claims' order and its calls.
module

public import Pi1.Complete.Phase.Order
public import Pi1.Complete.Phase.Writer
public import Pi1.Complete.Phase.Count
public import Pi1.Complete.Games
public import Pi1.Complete.Core.Batch.Split
public import Pi1.Sound.Inst.Cost
public import Pi1.Complete.Core.Batch.Rounds

/-!
# The writer after `C2`'s commitment

* **`combinedOn_out`**: the prover's combined claims, as the verifier's prefix returns them (`reduceCombined_out`),
  are on `C1`, `C2` and the setup in this order, at the shape's layouts; so **`back_order`** (`PhaseFacts.order`).
* **The calls**: the verifier's prefix makes at most `2^8` calls from a seed of 32 bytes (`combinedOn_calls`: it is
  `reduce`'s prefix, `reduce_eq`, and `reduce` is the chain program of the soundness side, `reduce_obsEq`); the
  batching sumcheck draws one challenge a round and writes at most `192` bytes a round (`wcost_batchRounds`); so the
  writer after `C2`'s commitment draws at most `batchVars + 2` challenges, writes at most `192 · batchVars + 2968`
  bytes, and makes `2^8` other calls (`wcost_back`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code Security.Pi1
open PcsUse (Always always_bind always_pure)
open Pi1.Sound.Link (Calls calls_mono calls_bind calls_bind_always calls_of_obsEq calls_runW)

/-! ## What the prefix returns -/

/-- **The prefix's structure**: its claims on `C1`, `C2`, the setup, in order; the shape's layouts. -/
def OutShape (shape : Shape) (out : CombinedOut E) : Prop :=
  out.combined.map (·.1) = [.c1, .c2, .setup] ∧ out.layouts = stackLayouts shape (c2ColumnsOf shape)

/-- The check that the whole stream is read keeps the values. -/
theorem alwC_check {α : Type} {p : ChannelM Rpm.Comp α} {P : α → Prop} (h : AlwC p P) :
    AlwC (do
        let out ← p
        if (← get).cursor ≠ (← get).stream.size then throw Error.streamNotConsumed
        pure out) P := by
  refine alwC_bind h fun out hout ↦ ?_
  repeat' alwc_step
  exact hout

/-- **The prover's combined claims**, structurally. -/
theorem combinedOn_out (shape : Shape) (seed publicInput stream : Bytes) :
    Always (combinedOn Rpm.queryPermutation shape seed publicInput stream) fun o ↦
      ∀ out, o = some out → OutShape shape out := by
  unfold combinedOn
  refine always_bind (alwC_check (reduceCombined_out shape (publicWords publicInput))
    (KeccakChannel.start seed stream)) fun r hr ↦ ?_
  obtain ⟨_ | out, c'⟩ := r
  · intro out h
    cases h
  · intro o h
    cases h
    exact hr out rfl

/-! ## A writer's values -/

/-- **Every run's value satisfies `P`**, from every channel. -/
def WAlw {α : Type} (p : WriterM Rpm.Comp α) (P : α → Prop) : Prop := ∀ c, Always (p.run c) fun r ↦ P r.1

theorem walw_bind {α β : Type} {p : WriterM Rpm.Comp α} {f : α → WriterM Rpm.Comp β} {Q : α → Prop} {P : β → Prop}
    (hp : WAlw p Q) (hf : ∀ a, Q a → WAlw (f a) P) : WAlw (p >>= f) P := fun c ↦ by
  rw [StateT.run_bind]
  exact always_bind (hp c) fun r hr ↦ hf r.1 hr r.2

theorem walw_true {α : Type} (p : WriterM Rpm.Comp α) : WAlw p fun _ ↦ True := fun _ ↦
  PcsUse.Always.mono (fun _ _ ↦ trivial) (Pi1.Sound.always_true _)

/-- A bind's values satisfy `P` if each continuation's do. -/
theorem walw_bind_true {α β : Type} {p : WriterM Rpm.Comp α} {f : α → WriterM Rpm.Comp β} {P : β → Prop}
    (hf : ∀ a, WAlw (f a) P) : WAlw (p >>= f) P :=
  walw_bind (walw_true p) fun a _ ↦ hf a

/-- `pure a` satisfies `P` if `a` does. -/
theorem walw_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : WAlw (pure a : WriterM Rpm.Comp α) P := fun _ ↦ h

theorem walw_bind_lift {α β : Type} {x : Rpm.Comp α} {f : α → WriterM Rpm.Comp β} {Q : α → Prop} {P : β → Prop}
    (h : Always x Q) (hf : ∀ a, Q a → WAlw (f a) P) : WAlw (StateT.lift x >>= f) P :=
  walw_bind (fun c ↦ by rw [StateT.run_lift]; exact always_bind h fun a ha ↦ ha) hf

/-- **The claims' order after `C2`'s commitment** (`PhaseFacts.order`). -/
theorem back_order (shape : Shape) (seed publicInput : Bytes) (trace : Trace) (c1w fw : Array K) (c2 : C2Data)
    (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) :
    WAlw (back Rpm.queryPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com)
      fun o ↦ ∀ order point, o = some (order, point) → order = [.c1, .c2, .setup] := by
  unfold back
  repeat' (first
    | with_reducible refine walw_bind_lift (combinedOn_out _ _ _ _) fun _ _ ↦ ?_
    | with_reducible refine walw_bind_true fun _ ↦ ?_
    | with_reducible refine walw_pure ?_
    | split)
  all_goals first
    | (intro order point h; cases h; exact (‹∀ out, some _ = some out → OutShape _ out› _ rfl).1)
    | (intro order point h; cases h)

/-! ## The prefix's calls -/

/-- **A computation's prefix makes no more calls than the whole.** -/
theorem calls_prefix {α β : Type} : ∀ {x : Rpm.Comp α} {f : α → Rpm.Comp β} {n : Nat}, Calls (x >>= f) n → Calls x n
  | .pure _, _, _, _ => trivial
  | .query _ k, f, _, h => ⟨h.1, fun r ↦ calls_prefix (x := k r) (f := f) (h.2 r)⟩

/-- **The verifier's prefix makes at most `2^8` calls** from a channel at a digest, nothing absorbed. -/
theorem reduceCombined_calls (shape : Shape) (hs : shape ∈ shapes) (pw : List E) (c : KeccakChannel)
    (ha : c.absorbed = c.cursor) (hst : c.state.length = 32) :
    Calls (runC (reduceCombined (S := E) (M := ChannelM Rpm.Comp) shape pw) Rpm.queryPermutation c) (2 ^ 8) := by
  have h := calls_of_obsEq (reduce_obsEq shape hs pw) c
    (calls_runW (prog shape pw) (layout shape) c ha hst (by rw [prog_rounds]; exact layout_fits shape))
  rw [reduce_eq, runC_bind] at h
  exact calls_mono (calls_prefix h) (Pi1.Sound.Inst.roundsCost_le shape hs pw)

/-- **The prover's combined claims make at most `2^8` calls.** -/
theorem combinedOn_calls (shape : Shape) (hs : shape ∈ shapes) (seed publicInput stream : Bytes)
    (hseed : seed.length = 32) :
    Calls (combinedOn Rpm.queryPermutation shape seed publicInput stream) (2 ^ 8) := by
  unfold combinedOn
  rw [← Nat.add_zero (2 ^ 8)]
  refine calls_bind ?_ fun _ ↦ trivial
  rw [← Nat.add_zero (2 ^ 8)]
  show Calls (runC (_ >>= _) Rpm.queryPermutation _) _
  rw [runC_bind]
  refine calls_bind (reduceCombined_calls shape hs _ _ rfl hseed) fun r ↦ ?_
  obtain ⟨_ | out, c'⟩ := r
  · exact trivial
  · exact Pi1.Sound.Link.free0_check out c'

/-! ## The batching sumcheck's calls -/

theorem size_fold_values (t : BatchTables) (r : E) (round : Nat) : (t.fold r round).values.size = t.values.size := by
  simp [BatchTables.fold]

/-- **The batching sumcheck's rounds**: a challenge and at most `192` bytes a round. -/
theorem wcost_batchRounds (scales : List E) (vars : Nat) :
    ∀ (fuel : Nat) (st : BatchTables × List E × E),
      WCost (batchRounds Rpm.queryPermutation scales vars fuel st) fuel (192 * fuel) 0
  | 0, st => (wcost_pure _).mono (le_refl _) (Nat.zero_le _) (le_refl _)
  | fuel + 1, (t, point, claim) => by
    rw [Spec.Pi1.Prover.batchRounds]
    split
    · dsimp only
      split
      · exact (wcost_pure _).mono (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
      · refine wcost_bind' (wcost_sendAll _) (fun _ ↦ wcost_bind' wcost_sampleNarrowW
          (fun _ ↦ wcost_batchRounds scales vars fuel _) (le_refl _) (le_refl _) (le_refl _)) ?_ ?_ ?_
        · omega
        · simp only [List.length_append, List.length_take, List.length_drop, Pi1.Complete.length_pairPolynomial]
          omega
        · omega
    · split
      · refine wcost_bind' (wcost_send _) (fun _ ↦ wcost_bind' (wcost_send _) (fun _ ↦ wcost_bind'
          wcost_sampleNarrowW (fun _ ↦ wcost_batchRounds scales vars fuel _) (le_refl _) (le_refl _) (le_refl _))
          (le_refl _) (le_refl _) (le_refl _)) ?_ ?_ ?_ <;> omega
      · exact (wcost_pure _).mono (Nat.zero_le _) (Nat.zero_le _) (le_refl _)

/-- **The rounds keep the values' count.** -/
theorem walw_batchRounds (scales : List E) (vars : Nat) :
    ∀ (fuel : Nat) (st : BatchTables × List E × E),
      WAlw (batchRounds Rpm.queryPermutation scales vars fuel st)
        fun o ↦ ∀ t p c, o = some (t, p, c) → t.values.size = st.1.values.size
  | 0, st => walw_pure fun t p c h ↦ by cases h; rfl
  | fuel + 1, (t, point, claim) => by
    rw [Spec.Pi1.Prover.batchRounds]
    split
    · dsimp only
      split
      · exact walw_pure fun _ _ _ h ↦ by cases h
      · refine walw_bind_true fun _ ↦ walw_bind_true fun z ↦ ?_
        refine fun c ↦ PcsUse.Always.mono (fun r hr t' p' c' h ↦ ?_) (walw_batchRounds scales vars fuel _ c)
        rw [hr t' p' c' h]
        simp only [size_fold_values]
    · split
      · refine walw_bind_true fun _ ↦ walw_bind_true fun _ ↦ walw_bind_true fun r ↦ ?_
        refine fun c ↦ PcsUse.Always.mono (fun x hx t' p' c' h ↦ ?_) (walw_batchRounds scales vars fuel _ c)
        rw [hx t' p' c' h]
        simp only [size_fold_values]
      · exact walw_pure fun _ _ _ h ↦ by cases h; rfl

/-- A lifted computation's values. -/
theorem always_lift_run {α : Type} {x : Rpm.Comp α} {Q : α → Prop} (h : Always x Q) (c : KeccakChannel) :
    Always ((StateT.lift x : WriterM Rpm.Comp α).run c) fun r ↦ Q r.1 := by
  rw [StateT.run_lift]
  exact always_bind h fun a ha ↦ ha

/-- **The batching sumcheck's calls**: a challenge a round of the batch's variables, at most `192` bytes a round and
the stacks' values. -/
theorem wcost_batchProve (combined : List (Commitment × Combined E)) (layouts : List (Commitment × StackLayout))
    (ringMap : List E) (lambda : E) (stk : Commitment → Array K) :
    WCost (batchProve Rpm.queryPermutation combined layouts ringMap lambda stk) (batchVarsOf layouts)
      (192 * batchVarsOf layouts + 24 * combined.length) 0 := by
  unfold batchProve
  dsimp only
  refine wcost_bind_always (wcost_batchRounds _ _ _ _)
    (Q := fun o ↦ ∀ t p c, o = some (t, p, c) → t.values.size = (Array.replicate combined.length (0 : E)).size)
    (fun c ↦ by exact walw_batchRounds _ _ _ _ c) (fun o ho ↦ ?tail)
    (S2 := 0) (W2 := 24 * combined.length) (C2 := 0) (le_of_eq rfl) (le_of_eq rfl) le_rfl
  case tail =>
    rcases o with _ | ⟨t, point, c⟩
    · exact (wcost_pure _).mono (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
    · have hs := ho t point c rfl
      refine wcost_bind' (wcost_sendAll _) (fun _ ↦ wcost_pure _) (le_refl _) ?_ (le_refl _)
      simp only [Array.length_toList, hs, Array.size_replicate]
      omega

theorem wcost_sendValues (trace : Trace) (c1w fw : Array K) (c2 : C2Data) (alphas : List E) (beta t : E) :
    WCost (sendAll (valuesAt trace c1w fw c2 alphas beta t) : WriterM Rpm.Comp Unit) 0 2832 0 := by
  have h := wcost_sendAll (valuesAt trace c1w fw c2 alphas beta t)
  rwa [valuesAt_length] at h

/-- **The writer after `C2`'s commitment**: at most `batchVars + 2` challenges, `192 · batchVars + 2968` bytes, `2^8`
other calls, from a seed of 32 bytes. -/
theorem wcost_back (shape : Shape) (hs : shape ∈ shapes) (seed publicInput : Bytes) (hseed : seed.length = 32)
    (trace : Trace) (c1w fw : Array K) (c2 : C2Data) (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) :
    WCost (back Rpm.queryPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com)
      (batchVars shape + 2) (192 * batchVars shape + 2968) (2 ^ 8) := by
  unfold back
  refine WCost.mono (wcost_bind (wcost_sendRoot _ (le_of_eq (Pi1.Bytes.length_digestBytes _))) fun _ ↦
    wcost_bind (wcost_send _) fun _ ↦
    wcost_bind (wcost_sampleWideW _) fun pointDraw ↦
    wcost_bind (wcost_sendValues _ _ _ _ _ _ _) fun _ ↦
    wcost_bind (wcost_sampleWideW _) fun _ ↦
    wcost_bind wcost_get fun st ↦
    wcost_bind_always (wcost_lift (combinedOn_calls shape hs seed publicInput st.stream.toList hseed))
      (always_lift_run (combinedOn_out shape seed publicInput st.stream.toList)) (fun o ho ↦ ?tail)
      (S2 := batchVars shape) (W2 := 192 * batchVars shape + 72) (C2 := 0) le_rfl le_rfl le_rfl) ?_ ?_ ?_
  case tail =>
    rcases o with _ | out
    · exact (wcost_pure _).mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    · obtain ⟨h1, h2⟩ := ho out rfl
      have hl : out.combined.length = 3 := by
        have := congrArg List.length h1
        simpa using this
      have hv : batchVarsOf out.layouts = batchVars shape := by rw [h2]; rfl
      refine wcost_bind' (wcost_batchProve _ _ _ _ _) (fun o2 ↦ ?_) (S2 := 0) (W2 := 0) (C2 := 0)
        (by rw [hv]; omega) (by rw [hv, hl]) le_rfl
      rcases o2 with _ | ⟨point, _⟩
      · exact wcost_pure _
      · exact wcost_pure _
  all_goals omega

end Pi1.Complete

end

/-- info: 'Pi1.Complete.back_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.back_order

/-- info: 'Pi1.Complete.combinedOn_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.combinedOn_calls
