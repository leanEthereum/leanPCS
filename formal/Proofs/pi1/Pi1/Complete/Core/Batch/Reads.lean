-- New here: the verifier's reads of scalars and narrow draws on a written stream, in `Id`.
module

public import Pi1.Complete.Sync
public import Pi1.Sound.Code

/-!
# Reads and draws on a written stream

The verifier at the reader of a written stream (`Pi1.Complete.Sync`), its run in `Id` over a function `g`
(`Pi1.Sound.Code.runC`): **`R c rest Z`** is the reader at the writer's state `c` with the bytes `rest` still to read.

* `nextScalars` of `n` scalars reads the `n` scalars written next (`runC_nextScalars_R`), as `sendAll` wrote them
  (`sendAll_run`);
* a narrow draw is the writer's (`runC_sampleNarrow_R`, `sampleNarrowW_run`).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Pi1.Sound.Code

/-- The permutation `g` in `Id`. -/
abbrev permOf (g : KeccakState → KeccakState) : KeccakState → Id KeccakState := fun x ↦ pure (g x)

/-- **The reader at the writer's state `c` with `rest` unread**, the values required zero `Z`. -/
def R (c : KeccakChannel) (rest : Bytes) (Z : Array E) : KeccakChannel := c.on (c.stream.toList ++ rest) Z

/-- The bytes of scalars sent one after the other. -/
def scalarsBytes (xs : List E) : Bytes := xs.flatMap scalarBytes

theorem scalarsBytes_cons (x : E) (xs : List E) : scalarsBytes (x :: xs) = scalarBytes x ++ scalarsBytes xs := by
  simp [scalarsBytes]

theorem scalarsBytes_append (xs ys : List E) : scalarsBytes (xs ++ ys) = scalarsBytes xs ++ scalarsBytes ys := by
  simp [scalarsBytes]

theorem write_nil (c : KeccakChannel) : c.write [] = c := by
  simp [KeccakChannel.write]

/-- **`sendAll` writes its scalars' bytes.** -/
theorem sendAll_run (xs : List E) (c : KeccakChannel) :
    (sendAll xs : WriterM Id Unit).run c = pure ((), c.write (scalarsBytes xs)) := by
  induction xs generalizing c with
  | nil => simp [sendAll, scalarsBytes, write_nil]
  | cons x xs ih =>
    unfold sendAll at ih ⊢
    show StateT.run (send x >>= fun _ ↦ List.forM xs send) c = _
    rw [StateT.run_bind, send_run, pure_bind, ih, scalarsBytes_cons, write_write]

theorem written_R {c : KeccakChannel} (rest : Bytes) (Z : Array E) : R c rest Z = c.on (c.stream.toList ++ rest) Z :=
  rfl

/-- **The next `n` scalars read** are the `n` written. -/
theorem runC_nextScalars_R (g : KeccakState → KeccakState) {c : KeccakChannel} (h : Written c) (xs : List E)
    (rest : Bytes) (Z : Array E) :
    runC (nextScalars (S := E) (M := ChannelM Id) xs.length) (permOf g) (R c (scalarsBytes xs ++ rest) Z) =
      pure (.ok xs, R (c.write (scalarsBytes xs)) rest Z) := by
  induction xs generalizing c with
  | nil => simp [nextScalars_zero, runC_pure, scalarsBytes, write_nil]
  | cons x xs ih =>
    rw [List.length_cons, nextScalars_succ, runC_bind, runC_nextScalar]
    have hr := read_on h x (scalarsBytes xs ++ rest) Z
    rw [← List.append_assoc] at hr
    simp only [R, scalarsBytes_cons, List.append_assoc] at hr ⊢
    rw [hr]
    simp only [pure_bind]
    rw [runC_bind]
    have := ih (h.write (scalarBytes x))
    simp only [R] at this
    rw [this, pure_bind]
    simp only [runC_pure, write_write]

theorem written_sample {c : KeccakChannel} (h : Written c) (g : KeccakState → KeccakState) :
    Written (Id.run (c.sampleWith (permOf g))).2 := by
  rw [sampleWith_eq]
  exact h

theorem stream_sample (c : KeccakChannel) (g : KeccakState → KeccakState) :
    (Id.run (c.sampleWith (permOf g))).2.stream = c.stream := by
  rw [sampleWith_eq]
  rfl

/-- **A narrow draw of the reader** is the writer's, narrowed. -/
theorem runC_sampleNarrow_R (g : KeccakState → KeccakState) {c : KeccakChannel} (h : Written c) (rest : Bytes)
    (Z : Array E) :
    runC (Channel.sampleNarrow (S := E) (M := ChannelM Id)) (permOf g) (R c rest Z) =
      pure (.ok (narrow (Id.run (c.sampleWith (permOf g))).1), R (Id.run (c.sampleWith (permOf g))).2 rest Z) := by
  rw [runC_sampleNarrow]
  simp only [R, absorbing_on h, sampleWith_eq]
  rfl

/-- `sample_narrow()` of the writer. -/
theorem sampleNarrowW_run (g : KeccakState → KeccakState) (c : KeccakChannel) :
    (sampleNarrowW (permOf g)).run c =
      pure (narrow (Id.run (c.sampleWith (permOf g))).1, (Id.run (c.sampleWith (permOf g))).2) := by
  unfold sampleNarrowW
  rw [StateT.run_map, sampleW_run]
  rfl

end Pi1.Complete

end

/-- info: 'Pi1.Complete.runC_nextScalars_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.runC_nextScalars_R

/-- info: 'Pi1.Complete.runC_sampleNarrow_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.runC_sampleNarrow_R
