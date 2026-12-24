-- New here: the verifier's channel run, step by step, on a stream the honest writer wrote.
module

public import Pi1.Complete.Sync
public import Pi1.Flock.Bridge.Pure

/-!
# The verifier run on a written stream

`vrun g v st`: the verifier's computation `v` in `Spec.Pi1.ChannelM Id` over the function `g`, from the channel
`st`: its result (or error) and the channel it leaves. On a stream `S` the honest writer wrote, the reader sits at
the writer's state (`KeccakChannel.on c S Z`, `Sync.lean`); each read returns the written value and each
draw the writer's challenge, and the reader moves to the writer's next state (`vrun_nextScalar`, `vrun_sample`). The
writer's operations, run in `Id`, keep `Written` and extend the stream (`Prefix`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1

/-- **The verifier's run** of `v` over the function `g` from the channel `st`. -/
def vrun {α : Type} (g : KeccakState → KeccakState) (v : ChannelM Id α) (st : KeccakChannel) :
    Except Error α × KeccakChannel :=
  Id.run (((v.run (fun x ↦ pure (g x))).run).run st)

/-- `g` as a permutation in `Id`. -/
abbrev pg (g : KeccakState → KeccakState) : KeccakState → Id KeccakState := fun x ↦ pure (g x)

variable (g : KeccakState → KeccakState)

theorem vrun_pure {α : Type} (a : α) (st : KeccakChannel) : vrun g (pure a : ChannelM Id α) st = (.ok a, st) :=
  rfl

/-- A successful `vrun` of `v` passes its value and channel on to `f`. -/
theorem vrun_bind {α β : Type} {v : ChannelM Id α} {st st' : KeccakChannel} {a : α}
    (h : vrun g v st = (.ok a, st')) (f : α → ChannelM Id β) : vrun g (v >>= f) st = vrun g (f a) st' := by
  unfold vrun at *
  simp only [ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind] at *
  simp only [Id.run] at h ⊢
  rw [h]
  rfl

/-- The writer's stream is a prefix of `S`. -/
def Pre (c : KeccakChannel) (S : Bytes) : Prop := c.stream.toList <+: S

/-- A read of the channel that succeeds. -/
theorem vrun_read {α : Type} (f : KeccakChannel → Option (α × KeccakChannel)) {st st' : KeccakChannel} {x : α}
    (h : f st = some (x, st')) : vrun g (ChannelM.read f : ChannelM Id α) st = (.ok x, st') := by
  unfold vrun ChannelM.read
  show (((ReaderT.run (match f st with
      | some (x, c) => do set c; pure x
      | none => throw Error.streamExhausted : ChannelM Id α) fun x => pure (g x)).run.run st)).run = _
  rw [h]
  rfl

/-- **A scalar read** on a written stream: the written value. -/
theorem vrun_nextScalar {c : KeccakChannel} (h : Written c) (x : E) {S : Bytes}
    (hS : Pre (c.write (scalarBytes x)) S) (Z : Array E) :
    vrun g (Channel.nextScalar : ChannelM Id E) (c.on S Z) =
      (.ok x, (c.write (scalarBytes x)).on S Z) := by
  obtain ⟨rest, hr⟩ := hS
  rw [write_stream] at hr
  subst hr
  refine vrun_read g KeccakChannel.read ?_
  rw [read_on h x rest Z, write_stream]

/-- **A challenge** drawn on a written stream: the writer's. -/
theorem vrun_sample {c : KeccakChannel} (h : Written c) {S : Bytes} (hS : Pre c S) (Z : Array E) :
    vrun g (Channel.sample : ChannelM Id E) (c.on S Z) =
      (.ok (Id.run (c.sampleWith (pg g))).1, (Id.run (c.sampleWith (pg g))).2.on S Z) := by
  obtain ⟨rest, hr⟩ := hS
  subst hr
  show (Id.run (do
      let (x, c') ← (c.on (c.stream.toList ++ rest) Z).sampleWith (pg g)
      pure (Except.ok x, c'))) = _
  rw [sampleWith_on (pg g) h rest Z]
  rfl

/-- **A value required zero** is collected. -/
theorem vrun_requireZero (x : E) (c : KeccakChannel) (S : Bytes) (Z : Array E) :
    vrun g (Channel.requireZero x : ChannelM Id Unit) (c.on S Z) = (.ok (), c.on S (Z.push x)) := rfl

/-! ## The writer in `Id` -/

/-- The writer's run in `Id`. -/
def wrun {β : Type} (p : WriterM Id β) (c : KeccakChannel) : β × KeccakChannel := Id.run (p.run c)

/-- `wrun` of a bind runs `p`, then `f` on its value and channel. -/
theorem wrun_bind {β γ : Type} (p : WriterM Id β) (f : β → WriterM Id γ) (c : KeccakChannel) :
    wrun (p >>= f) c = wrun (f (wrun p c).1) (wrun p c).2 := rfl

/-- `wrun` of a map applies `f` to the value and keeps the channel. -/
theorem wrun_map {β γ : Type} (f : β → γ) (p : WriterM Id β) (c : KeccakChannel) :
    wrun (f <$> p) c = (f (wrun p c).1, (wrun p c).2) := rfl

/-- `wrun` of `pure b` is `b` with the channel unchanged. -/
theorem wrun_pure {β : Type} (b : β) (c : KeccakChannel) : wrun (pure b : WriterM Id β) c = (b, c) := rfl

/-- `send x` writes `x`'s bytes. -/
theorem wrun_send (x : E) (c : KeccakChannel) : wrun (send x : WriterM Id Unit) c = ((), c.write (scalarBytes x)) :=
  rfl

/-- Running `sampleW` is the channel's `sampleWith`. -/
theorem wrun_sampleW (c : KeccakChannel) :
    wrun (sampleW (pg g) : WriterM Id E) c = Id.run (c.sampleWith (pg g)) := by
  unfold wrun
  rw [sampleW_run]

/-- A draw keeps the stream. -/
theorem sampleWith_stream (c : KeccakChannel) : (Id.run (c.sampleWith (pg g))).2.stream = c.stream := rfl

/-- Sampling keeps a channel `Written`. -/
theorem sampleWith_written {c : KeccakChannel} (h : Written c) : Written (Id.run (c.sampleWith (pg g))).2 := h

theorem Pre.of_write {c : KeccakChannel} {b : Bytes} {S : Bytes} (h : Pre (c.write b) S) : Pre c S := by
  obtain ⟨t, ht⟩ := h
  exact ⟨b ++ t, by rw [← ht, write_stream, List.append_assoc]⟩

theorem Pre.of_sample {c : KeccakChannel} {S : Bytes} (h : Pre (Id.run (c.sampleWith (pg g))).2 S) : Pre c S := by
  unfold Pre at *; rwa [sampleWith_stream] at h

/-- `send` of each scalar: the stream the scalars' bytes. -/
theorem wrun_sendAll (xs : List E) (c : KeccakChannel) :
    wrun (sendAll xs : WriterM Id Unit) c = ((), c.write (xs.flatMap scalarBytes)) := by
  induction xs generalizing c with
  | nil => simp [sendAll, wrun, KeccakChannel.write]
  | cons x xs ih =>
    show wrun (send x >>= fun _ ↦ sendAll xs) c = _
    rw [wrun_bind, wrun_send, ih, write_write]
    rfl

/-- **`next_scalars`** on a written stream: the written values. -/
theorem vrun_nextScalars {c : KeccakChannel} (h : Written c) (xs : List E) {S : Bytes}
    (hS : Pre (c.write (xs.flatMap scalarBytes)) S) (Z : Array E) :
    vrun g (nextScalars xs.length : ChannelM Id (List E)) (c.on S Z) =
      (.ok xs, (c.write (xs.flatMap scalarBytes)).on S Z) := by
  unfold nextScalars
  induction xs generalizing c with
  | nil => simp [KeccakChannel.write]; rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons]
    have hS' : Pre ((c.write (scalarBytes x)).write (xs.flatMap scalarBytes)) S := by
      rwa [write_write]
    rw [vrun_bind g (vrun_nextScalar g h x hS'.of_write Z)]
    have hm : (List.map Nat.succ (List.range xs.length)).mapM (fun _ ↦ (Channel.nextScalar : ChannelM Id E)) =
        (List.range xs.length).mapM (fun _ ↦ (Channel.nextScalar : ChannelM Id E)) := by
      rw [List.mapM_map]; rfl
    rw [hm, vrun_bind g (ih (h.write _) hS'), write_write]
    rfl

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.vrun_nextScalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.vrun_nextScalars
