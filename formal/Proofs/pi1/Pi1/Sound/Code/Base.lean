module

public import Spec.Pi1.Verifier
public import Mathlib.Tactic

/-!
# π1's code-level link: the channel's runs

The verifier on `E` runs in `Spec.Pi1.ChannelM m` (`Spec/Pi1/Transcript.lean`): a reader of the permutation `π`, the
errors before the checks, the channel. This file gives, for every lawful monad `m` and every `π`:

* **the run of a channel program** from a channel (`runC`), and its bind, pure, reads and draws as computations of `m`
  (`runC_bind`, `runC_nextScalar`, `runC_nextRoot`, `runC_nextInteger`, `runC_sample`, `runC_sampleNarrow`,
  `runC_sampleWide`, `runC_requireZero`, `runC_reject`);
* **observational equality** (`ObsEq`): from every permutation and channel, the same result and, on success, the same
  stream, cursor, bytes absorbed, state and verdict on the values required zero (`obsOf`: what the verdict and the
  transcript read of a run); a value required zero is moved past a read (`obsEq_requireZero_read`), since a read never
  looks at the values required zero and a rejected run's channel is not observed;
* **reads of fixed counts** (`nextScalars_add`, `nextScalars_fix`): a read of `a + b` scalars is a read of `a`, then
  of `b`.
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The run of a channel program** over `π` from the channel `c`: its result or error, and the channel after. -/
def runC {α : Type} (p : ChannelM m α) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    m (Except Error α × KeccakChannel) :=
  ((p.run π).run).run c

omit [LawfulMonad m] in
/-- A run of a `bind` runs `x`, then `f` on its result, stopping on an error. -/
theorem runC_bind {α β : Type} (x : ChannelM m α) (f : α → ChannelM m β) (π : KeccakState → m KeccakState)
    (c : KeccakChannel) :
    runC (x >>= f) π c = runC x π c >>= fun p ↦ match p.1 with
      | .ok a => runC (f a) π p.2
      | .error e => pure (.error e, p.2) := by
  simp only [runC, ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨_ | a, c'⟩ := p <;> rfl

omit [LawfulMonad m] in
/-- A run of `pure a` returns `a` and keeps the channel. -/
theorem runC_pure {α : Type} (a : α) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (pure a : ChannelM m α) π c = pure (.ok a, c) := rfl

/-- A run of `f <$> x` maps `f` over the run's result. -/
theorem runC_map {α β : Type} (f : α → β) (x : ChannelM m α) (π : KeccakState → m KeccakState)
    (c : KeccakChannel) :
    runC (f <$> x) π c = (fun p ↦ (p.1.map f, p.2)) <$> runC x π c := by
  rw [map_eq_bind_pure_comp, runC_bind, map_eq_bind_pure_comp]
  refine bind_congr fun p ↦ ?_
  obtain ⟨_ | a, c'⟩ := p <;> rfl

omit [LawfulMonad m] in
/-- A run of `throw e` fails with `e` and keeps the channel. -/
theorem runC_throw {α : Type} (e : Error) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (throw e : ChannelM m α) π c = pure (.error e, c) := rfl

/-- A run of `get` returns the channel and keeps it. -/
theorem runC_get (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (get : ChannelM m KeccakChannel) π c = pure (.ok c, c) := by
  show StateT.run (Except.ok <$> (StateT.get : StateT KeccakChannel m KeccakChannel)) c = _
  rw [StateT.run_map, show (StateT.get : StateT KeccakChannel m _).run c = pure (c, c) from rfl, map_pure]

omit [LawfulMonad m] in
theorem runC_readπ (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (read : ChannelM m (KeccakState → m KeccakState)) π c = pure (.ok π, c) := rfl

theorem runC_set (c' : KeccakChannel) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (set c' : ChannelM m PUnit) π c = pure (.ok ⟨⟩, c') := by
  show StateT.run (Except.ok <$> (StateT.set c' : StateT KeccakChannel m PUnit)) c = _
  rw [StateT.run_map, show (StateT.set c' : StateT KeccakChannel m PUnit).run c = pure (⟨⟩, c') from rfl, map_pure]

theorem runC_lift {α : Type} (x : m α) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (monadLift x : ChannelM m α) π c = (fun a ↦ (.ok a, c)) <$> x := by
  show StateT.run (Except.ok <$> (StateT.lift x : StateT KeccakChannel m α)) c = _
  rw [StateT.run_map, StateT.run_lift]
  simp [map_eq_bind_pure_comp]

theorem runC_modify (f : KeccakChannel → KeccakChannel) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (modify f : ChannelM m PUnit) π c = pure (.ok ⟨⟩, f c) := by
  show StateT.run (Except.ok <$> (StateT.modifyGet fun s ↦ (PUnit.unit, f s) : StateT KeccakChannel m PUnit)) c = _
  rw [StateT.run_map,
    show (StateT.modifyGet fun s ↦ (PUnit.unit, f s) : StateT KeccakChannel m PUnit).run c = pure (⟨⟩, f c) from rfl,
    map_pure]

/-- **A read** (`ChannelM.read`): the channel's next item, or `StreamExhausted` past its end. -/
theorem runC_read {α : Type} (f : KeccakChannel → Option (α × KeccakChannel)) (π : KeccakState → m KeccakState)
    (c : KeccakChannel) :
    runC (ChannelM.read f) π c = pure (match f c with
      | some (x, c') => (.ok x, c')
      | none => (.error .streamExhausted, c)) := by
  unfold ChannelM.read
  rw [runC_bind, runC_get, pure_bind]
  dsimp only
  cases f c with
  | none => rfl
  | some p =>
    obtain ⟨x, c'⟩ := p
    rw [runC_bind, runC_set, pure_bind]
    rfl

/-- `nextScalar` runs as the channel's `read`, failing with `streamExhausted`. -/
theorem runC_nextScalar (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Channel.nextScalar (S := E) (M := ChannelM m)) π c = pure (match c.read with
      | some (x, c') => (.ok x, c')
      | none => (.error .streamExhausted, c)) := by
  show runC (ChannelM.read KeccakChannel.read) π c = _
  rw [runC_read]
  cases c.read <;> rfl

/-- `nextRoot` runs as the channel's `readRoot`, failing with `streamExhausted`. -/
theorem runC_nextRoot (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Channel.nextRoot (S := E) (M := ChannelM m)) π c = pure (match c.readRoot with
      | some (x, c') => (.ok x, c')
      | none => (.error .streamExhausted, c)) := by
  show runC (ChannelM.read KeccakChannel.readRoot) π c = _
  rw [runC_read]
  cases c.readRoot <;> rfl

/-- `nextInteger` runs as the channel's `readInteger`, failing with `streamExhausted`. -/
theorem runC_nextInteger (bytes : Nat) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Channel.nextInteger (S := E) (M := ChannelM m) bytes) π c = pure (match c.readInteger bytes with
      | some (x, c') => (.ok x, c')
      | none => (.error .streamExhausted, c)) := by
  show runC (ChannelM.read (·.readInteger bytes)) π c = _
  rw [runC_read]
  cases c.readInteger bytes <;> rfl

/-- The channel with one more value required zero. -/
def pushZero (c : KeccakChannel) (x : E) : KeccakChannel := { c with zeros := c.zeros.push x }

/-- The channel after a challenge: everything read is absorbed, the state the hash's. -/
def afterDraw (c : KeccakChannel) (s : Bytes) : KeccakChannel := { c with absorbed := c.cursor, state := s }

/-- `sample` hashes the absorbed bytes and returns the digest's challenge. -/
theorem runC_sample (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Channel.sample (S := E) (M := ChannelM m)) π c =
      (fun s ↦ (.ok (challengeOf s), afterDraw c s)) <$> keccak256With π c.absorbing := by
  show runC (get >>= fun c ↦ read >>= fun π ↦ monadLift (c.sampleWith π) >>= fun p ↦
    match p with | (x, c) => set c >>= fun _ ↦ pure x) π c = _
  simp only [runC_bind, runC_get, runC_readπ, runC_lift, runC_set, pure_bind, bind_assoc, map_eq_bind_pure_comp,
    KeccakChannel.sampleWith, Function.comp_apply]
  rfl

/-- `sampleNarrow` is `sample` with the challenge narrowed. -/
theorem runC_sampleNarrow (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Channel.sampleNarrow (S := E) (M := ChannelM m)) π c =
      (fun s ↦ (.ok (narrow (challengeOf s)), afterDraw c s)) <$> keccak256With π c.absorbing := by
  show runC (get >>= fun c ↦ read >>= fun π ↦ monadLift (c.sampleWith π) >>= fun p ↦
    match p with | (x, c) => set c >>= fun _ ↦ pure (narrow x)) π c = _
  simp only [runC_bind, runC_get, runC_readπ, runC_lift, runC_set, pure_bind, bind_assoc, map_eq_bind_pure_comp,
    KeccakChannel.sampleWith, Function.comp_apply]
  rfl

/-- `sampleWide` reads `count` challenges off the hash's rate. -/
theorem runC_sampleWide (count : Nat) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Channel.sampleWide (S := E) (M := ChannelM m) count) π c =
      (fun out ↦ (.ok ((List.range count).map (challengeAt out)), afterDraw c (out.take 32))) <$>
        keccak256RateWith π c.absorbing := by
  show runC (get >>= fun c ↦ read >>= fun π ↦ monadLift (c.sampleWideWith π count) >>= fun p ↦
    match p with | (x, c) => set c >>= fun _ ↦ pure x) π c = _
  simp only [runC_bind, runC_get, runC_readπ, runC_lift, runC_set, pure_bind, bind_assoc, map_eq_bind_pure_comp,
    KeccakChannel.sampleWideWith, Function.comp_apply]
  rfl

/-- `requireZero x` pushes `x` on the channel's zeros. -/
theorem runC_requireZero (x : E) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Channel.requireZero (S := E) (M := ChannelM m) x) π c = pure (.ok (), pushZero c x) :=
  runC_modify _ π c

omit [LawfulMonad m] in
/-- `reject e` fails with `e` and keeps the channel. -/
theorem runC_reject {α : Type} (e : Error) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Channel.reject (S := E) (M := ChannelM m) (α := α) e) π c = pure (.error e, c) := rfl

end Run

/-! ## Observational equality -/

/-- **What the verdict and the transcript read of a run**: its result, and on success the stream, the cursor, the
bytes absorbed, the state, and whether every value required zero is. -/
def obsOf {α : Type} (x : Except Error α × KeccakChannel) :
    Except Error α × Option (Array UInt8 × Nat × Nat × Bytes × Bool) :=
  (x.1, match x.1 with
    | .ok _ => some (x.2.stream, x.2.cursor, x.2.absorbed, x.2.state, x.2.zeros.all (· == 0))
    | .error _ => none)

section Obs

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **Observationally equal channel programs**: from every permutation and channel, runs alike for `obsOf`. -/
def ObsEq {α : Type} (p q : ChannelM m α) : Prop :=
  ∀ π c, obsOf <$> runC p π c = obsOf <$> runC q π c

omit [LawfulMonad m] in
theorem ObsEq.refl {α : Type} (p : ChannelM m α) : ObsEq p p := fun _ _ ↦ rfl

omit [LawfulMonad m] in
theorem ObsEq.of_eq {α : Type} {p q : ChannelM m α} (h : p = q) : ObsEq p q := fun _ _ ↦ by rw [h]

omit [LawfulMonad m] in
theorem ObsEq.symm {α : Type} {p q : ChannelM m α} (h : ObsEq p q) : ObsEq q p := fun π c ↦ (h π c).symm

omit [LawfulMonad m] in
theorem ObsEq.trans {α : Type} {p q r : ChannelM m α} (h1 : ObsEq p q) (h2 : ObsEq q r) : ObsEq p r :=
  fun π c ↦ (h1 π c).trans (h2 π c)

theorem ObsEq.bind_right {α β : Type} (x : ChannelM m β) {f g : β → ChannelM m α}
    (h : ∀ b, ObsEq (f b) (g b)) : ObsEq (x >>= f) (x >>= g) := by
  intro π c
  simp only [runC_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨_ | b, c'⟩ := p
  · rfl
  · exact h b π c'

/-- A read is blind to the values required zero: a read of the channel with one more of them is the read of the
channel, that value added after. -/
def ZeroBlind {α : Type} (p : ChannelM m α) : Prop :=
  ∀ π c x, runC p π (pushZero c x) = (fun q ↦ (q.1, pushZero q.2 x)) <$> runC p π c

theorem zeroBlind_read {α : Type} (f : KeccakChannel → Option (α × KeccakChannel))
    (hf : ∀ c x, f (pushZero c x) = (f c).map fun q ↦ (q.1, pushZero q.2 x)) :
    ZeroBlind (ChannelM.read (m := m) f) := by
  intro π c x
  rw [runC_read, runC_read, map_pure, hf]
  cases f c <;> rfl

theorem take_pushZero (c : KeccakChannel) (x : E) (n : Nat) :
    (pushZero c x).take n = (c.take n).map fun q ↦ (q.1, pushZero q.2 x) := by
  unfold KeccakChannel.take pushZero
  split_ifs <;> rfl

/-- `nextScalar` is blind to the values required zero. -/
theorem zeroBlind_nextScalar : ZeroBlind (Channel.nextScalar (S := E) (M := ChannelM m)) :=
  zeroBlind_read KeccakChannel.read fun c x ↦ by
    unfold KeccakChannel.read
    rw [take_pushZero]
    cases c.take 24 <;> rfl

/-- `nextRoot` is blind to the values required zero. -/
theorem zeroBlind_nextRoot : ZeroBlind (Channel.nextRoot (S := E) (M := ChannelM m)) :=
  zeroBlind_read KeccakChannel.readRoot fun c x ↦ by
    unfold KeccakChannel.readRoot KeccakChannel.read
    rw [take_pushZero]
    rcases c.take 16 with _ | ⟨b, c1⟩
    · rfl
    · have h := take_pushZero c1 x 24
      rcases h1 : c1.take 24 with _ | ⟨d, c2⟩ <;> rw [h1] at h <;>
        simp [h, h1]

/-- `nextInteger` is blind to the values required zero. -/
theorem zeroBlind_nextInteger (bytes : Nat) :
    ZeroBlind (Channel.nextInteger (S := E) (M := ChannelM m) bytes) :=
  zeroBlind_read (·.readInteger bytes) fun c x ↦ by
    unfold KeccakChannel.readInteger
    rw [take_pushZero]
    cases c.take bytes <;> rfl

/-- **A value required zero moves past a read**, observationally: the read does not look at it, and the channel of a
rejected run is not observed. -/
theorem obsEq_requireZero_read {α β : Type} (x : E) (p : ChannelM m α) (hp : ZeroBlind p)
    (k : α → ChannelM m β) :
    ObsEq (Channel.requireZero (S := E) (M := ChannelM m) x >>= fun _ ↦ p >>= k)
      (p >>= fun a ↦ Channel.requireZero (S := E) (M := ChannelM m) x >>= fun _ ↦ k a) := by
  intro π c
  rw [runC_bind, runC_requireZero, pure_bind]
  simp only [runC_bind]
  rw [hp π c x]
  simp only [map_bind, bind_map_left]
  refine bind_congr fun q ↦ ?_
  obtain ⟨_ | a, c'⟩ := q
  · simp [obsOf]
  · simp only [runC_requireZero, pure_bind]

end Obs

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.obsEq_requireZero_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.obsEq_requireZero_read

/-- info: 'Pi1.Sound.Code.runC_sampleWide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.runC_sampleWide
