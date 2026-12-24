-- New here: the honest writer after C2's commitment: its claims' order and its calls.
module

public import Pi1.Complete.Phase.Order
public import Pi1.Complete.Phase.Writer
public import Pi1.Complete.Phase.Count
public import Pi1.Complete.Games
public import Pi1.Complete.Core.Batch.Split
public import Pi1.Sound.Inst.Cost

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

theorem walw_bind_true {α β : Type} {p : WriterM Rpm.Comp α} {f : α → WriterM Rpm.Comp β} {P : β → Prop}
    (hf : ∀ a, WAlw (f a) P) : WAlw (p >>= f) P :=
  walw_bind (walw_true p) fun a _ ↦ hf a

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

end Pi1.Complete

end

/-- info: 'Pi1.Complete.back_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.back_order

/-- info: 'Pi1.Complete.combinedOn_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.combinedOn_calls
