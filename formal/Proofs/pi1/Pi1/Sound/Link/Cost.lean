-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Verifier
public import Pi1.Sound.Pcs
public import Pi1.Bytes

/-!
# The verifier's calls

Over the model's permutation, a chain program laid out in the stream makes one chain hash a round, of the state and
the round's bytes (`calls_runRoundsW`: `roundsCost`, one call a block of 136 bytes, `LeanPcs.Sound.Calls.blocks`); reads
and checks make none. π1's verifier adds the contract's IV and the seed (`calls_verifyWith`); its reduction, being
observationally the chain program, makes the program's calls (`calls_of_obsEq`).
-/

@[expose] public section

open Security

namespace Pi1.Sound.Link

open Spec Spec.Pi1 Spec.Field Spec.Keccak Pi1.Rounds Pi1.Sound.Code
open PcsUse (Always always_bind always_pure always_map always_keccak256With_length)
open Security.Frame (recorded)

/-- A computation's calls at most `n`. -/
abbrev Calls {α : Type} (c : Rpm.Comp α) (n : ℕ) : Prop := c.QueryCostAtMost Rpm.permutationCallCost n

/-- Mapping a computation's result does not change its call bound. -/
theorem calls_map_iff {α β : Type} (f : α → β) : ∀ (c : Rpm.Comp α) (n : ℕ), Calls (f <$> c) n ↔ Calls c n
  | .pure _, _ => Iff.rfl
  | .query _ k, _ => and_congr Iff.rfl (forall_congr' fun r ↦ calls_map_iff f (k r) _)

/-- A call bound can be raised. -/
theorem calls_mono {α : Type} {c : Rpm.Comp α} {a b : ℕ} (h : Calls c a) (hab : a ≤ b) : Calls c b :=
  PcsUse.queryCostAtMost_mono _ h hab

/-- The call bounds of a `bind` add. -/
theorem calls_bind {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {a b : ℕ} (hc : Calls c a)
    (hf : ∀ x, Calls (f x) b) : Calls (c >>= f) (a + b) :=
  LeanPcs.Complete.free_bind _ hc hf

/-- A bind whose continuation's calls are bounded on the values the first part can take. -/
theorem calls_bind_always {α β : Type} :
    ∀ {c : Rpm.Comp α} {f : α → Rpm.Comp β} {P : α → Prop} {a b : ℕ}, Calls c a → Always c P →
      (∀ x, P x → Calls (f x) b) → Calls (c >>= f) (a + b)
  | .pure x, _, _, _, _, _, hP, hf => calls_mono (hf x hP) (Nat.le_add_left _ _)
  | .query q k, f, P, a, b, hc, hP, hf => ⟨by have := hc.1; omega, fun r ↦ by
      have h := calls_bind_always (c := k r) (f := f) (hc.2 r) (hP r) hf
      rw [show a + b - Rpm.permutationCallCost q = a - Rpm.permutationCallCost q + b by
        have := hc.1; omega]
      exact h⟩

/-! ## The sponges -/

theorem absorbWith_calls : ∀ (n : ℕ) (s : KeccakState) (d : Bytes),
    Calls (Spec.Keccak.absorbWith Rpm.queryPermutation n s d) (n + 1)
  | 0, _, _ => ⟨le_rfl, fun _ ↦ trivial⟩
  | n + 1, s, d => by
    rw [show n + 1 + 1 = 1 + (n + 1) by omega]
    exact calls_bind ⟨le_rfl, fun _ ↦ trivial⟩ fun s' ↦ absorbWith_calls n s' _

theorem spongeAbsorbWith_calls (t : UInt8) : ∀ (n : ℕ) (s : KeccakState) (d : Bytes),
    Calls (Spec.Chain.spongeAbsorbWith Rpm.queryPermutation t n s d) (n + 1)
  | 0, _, _ => ⟨le_rfl, fun _ ↦ trivial⟩
  | n + 1, s, d => by
    rw [show n + 1 + 1 = 1 + (n + 1) by omega]
    exact calls_bind ⟨le_rfl, fun _ ↦ trivial⟩ fun s' ↦ spongeAbsorbWith_calls t n s' _

/-- `chainRateWith` makes one call a block of the input. -/
theorem chainRateWith_calls (d : Bytes) :
    Calls (chainRateWith Rpm.queryPermutation d) (LeanPcs.Sound.Calls.blocks d.length) :=
  (calls_map_iff _ _ _).mpr (spongeAbsorbWith_calls _ _ _ _)

/-- `chainStateWith` makes one call a block of the input. -/
theorem chainStateWith_calls (d : Bytes) :
    Calls (chainStateWith Rpm.queryPermutation d) (LeanPcs.Sound.Calls.blocks d.length) :=
  (calls_map_iff _ _ _).mpr (chainRateWith_calls d)

/-- The chain's state has `stateBytes` bytes. -/
theorem always_chainStateWith_length (d : Bytes) :
    Always (chainStateWith Rpm.queryPermutation d) fun h ↦ h.length = stateBytes := by
  unfold chainStateWith chainRateWith
  rw [Functor.map_map]
  exact always_map ((PcsUse.always_true _).mono fun s _ ↦ by
    rw [List.length_take, PcsUse.length_rateBytes]
    rfl)

/-- `keccak256With` makes one call a block of the input. -/
theorem keccak256With_calls (d : Bytes) :
    Calls (Spec.keccak256With Rpm.queryPermutation d) (LeanPcs.Sound.Calls.blocks d.length) := by
  unfold Spec.keccak256With Spec.Keccak.keccak256With
  rw [calls_map_iff, ← Nat.add_zero (LeanPcs.Sound.Calls.blocks _)]
  exact calls_bind (absorbWith_calls _ _ _) fun _ ↦ trivial

/-! ## Reads and checks make no call -/

/-- **A channel program that makes no call**, from every channel. -/
def Free0 {α : Type} (p : ChannelM Rpm.Comp α) : Prop := ∀ c, Calls (runC p Rpm.queryPermutation c) 0

theorem free0_pure {α : Type} (a : α) : Free0 (pure a : ChannelM Rpm.Comp α) := fun _ ↦ trivial

theorem free0_bind {α β : Type} {p : ChannelM Rpm.Comp α} {f : α → ChannelM Rpm.Comp β} (hp : Free0 p)
    (hf : ∀ a, Free0 (f a)) : Free0 (p >>= f) := fun c ↦ by
  rw [runC_bind]
  refine calls_bind (b := 0) (hp c) fun r ↦ ?_
  rcases r with ⟨_ | a, c'⟩
  · exact trivial
  · exact hf a c'

theorem free0_map {α β : Type} (f : α → β) {p : ChannelM Rpm.Comp α} (hp : Free0 p) : Free0 (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact free0_bind hp fun _ ↦ free0_pure _

theorem free0_read {α : Type} (f : KeccakChannel → Option (α × KeccakChannel)) : Free0 (ChannelM.read f) :=
  fun c ↦ by rw [runC_read]; exact trivial

theorem free0_mapM {α β : Type} (f : α → ChannelM Rpm.Comp β) (hf : ∀ a, Free0 (f a)) :
    ∀ l : List α, Free0 (l.mapM f)
  | [] => free0_pure _
  | x :: xs => by
    rw [List.mapM_cons]
    exact free0_bind (hf x) fun _ ↦ free0_bind (free0_mapM f hf xs) fun _ ↦ free0_pure _

theorem free0_nextScalars (n : ℕ) : Free0 (nextScalars (S := E) (M := ChannelM Rpm.Comp) n) :=
  free0_mapM _ (fun _ ↦ free0_read _) _

theorem free0_readRound (L : Layout) (j : ℕ) (s : RoundSpec) : Free0 (readRound (m := Rpm.Comp) L j s) := by
  unfold readRound
  refine free0_bind (free0_mapM _ (fun _ ↦ free0_read _) _) fun _ ↦ free0_bind (free0_nextScalars _) fun _ ↦ ?_
  dsimp only
  split <;> first
    | exact free0_bind (free0_map _ (free0_read _)) fun _ ↦ free0_bind (free0_nextScalars _) fun _ ↦ free0_pure _
    | exact free0_bind (free0_pure _) fun _ ↦ free0_bind (free0_nextScalars _) fun _ ↦ free0_pure _

theorem free0_requireZeros (zs : List E) : Free0 (requireZeros (m := Rpm.Comp) zs) :=
  fun c ↦ by rw [runC_requireZeros]; exact trivial

theorem calls_draw (d : Draw) (c : KeccakChannel) :
    Calls (runC (d.run (m := Rpm.Comp)) Rpm.queryPermutation c) (LeanPcs.Sound.Calls.blocks c.absorbing.length) := by
  cases d with
  | plain => rw [runC_drawPlain]; exact (calls_map_iff _ _ _).mpr (chainStateWith_calls _)
  | wide n => rw [runC_drawWide]; exact (calls_map_iff _ _ _).mpr (chainRateWith_calls _)

/-- **What a successful run did**, without its calls. -/
theorem always_of_ok {α : Type} {p : ChannelM Rpm.Comp α} {c : KeccakChannel}
    {Post : α → KeccakChannel → Rpm.Log → Prop} (h : Ok p c Post) :
    Always (runC p Rpm.queryPermutation c) fun r ↦ ∀ a, r.1 = .ok a → ∃ L, Post a r.2 L := by
  rw [← PcsUse.fst_recorded (runC p Rpm.queryPermutation c)]
  exact always_map (PcsUse.Always.mono (fun q hq a ha ↦ ⟨q.2, hq a ha⟩) h)

/-- **The rounds' calls**: one chain hash a round, of the state and the round's bytes. -/
def roundsCost (L : Layout) : ℕ → List RoundSpec → ℕ
  | _, [] => 0
  | j, s :: rs => LeanPcs.Sound.Calls.blocks (stateBytes + L.roundBytes j s) + roundsCost L (j + 1) rs

theorem calls_runRoundsW {α : Type} (P : ChainProg α) (L : Layout) :
    ∀ (rs : List RoundSpec) (done : Done) (c : KeccakChannel), c.absorbed = c.cursor →
      c.state.length = stateBytes →
      (∀ k (h : k < rs.length), L.ints (done.length + k) + L.pre (done.length + k) ≤ rs[k].nv) →
      Calls (runC (runRoundsW (m := Rpm.Comp) P L rs done) Rpm.queryPermutation c) (roundsCost L done.length rs)
  | [], _, _, _, _, _ => trivial
  | s :: rs, done, c, ha, hs, hfit => by
    unfold runRoundsW
    rw [runC_bind, ← Nat.zero_add (roundsCost L _ _)]
    refine calls_bind_always (free0_readRound L done.length s c)
      (always_of_ok (ok_readRound L done.length s (hfit 0 (by simp)) c)) fun r hr ↦ ?_
    obtain ⟨_ | msg, c₁⟩ := r
    · exact trivial
    obtain ⟨_, hle, -, rfl⟩ := hr msg rfl
    show Calls (runC (requireZeros _ >>= _) _ _) _
    rw [runC_bind, runC_requireZeros, pure_bind]
    show Calls (runC (_ >>= _) _ _) _
    rw [runC_bind, roundsCost]
    refine calls_bind_always (calls_mono (calls_draw _ _) (le_of_eq ?_)) (always_of_ok (ok_draw _ _))
      fun r hr ↦ ?_
    · rw [absorbing_advance _ _ _ ha, List.length_append, hs, bytesAt_eq, List.length_take, length_rest]
      congr 2
      omega
    obtain ⟨_ | chs, c₃⟩ := r
    · exact trivial
    obtain ⟨_, t, -, -, rfl⟩ := hr chs rfl
    have e : (done ++ [(msg, chs)]).length = done.length + 1 := by simp
    rw [← e]
    exact calls_runRoundsW P L rs _ _ (by simp [afterDraw])
      (length_rateOf_take _) fun k hk ↦ by
        have h1 := hfit (k + 1) (by simp; omega)
        have e : ∀ x : UMsg × List E, (done ++ [x]).length + k = done.length + (k + 1) := fun x ↦ by
          simp only [List.length_append, List.length_singleton]; omega
        rw [e]
        exact h1

/-- A chain program makes at most `roundsCost` calls. -/
theorem calls_runW {α : Type} (P : ChainProg α) (L : Layout) (c : KeccakChannel) (ha : c.absorbed = c.cursor)
    (hs : c.state.length = stateBytes) (hfit : L.Fits P.rounds) :
    Calls (runC (runW (m := Rpm.Comp) P L) Rpm.queryPermutation c) (roundsCost L 0 P.rounds) := by
  unfold runW
  rw [runC_bind, ← Nat.add_zero (roundsCost L 0 P.rounds)]
  refine calls_bind (calls_runRoundsW P L P.rounds [] c ha hs fun k hk ↦ by simpa using (hfit k hk).1) fun r ↦ ?_
  obtain ⟨_ | done, c₁⟩ := r
  · exact trivial
  · exact free0_bind (free0_nextScalars _) (fun _ ↦ free0_bind (free0_requireZeros _) fun _ ↦ free0_pure _) c₁

/-- **An observationally equal program makes the same calls.** -/
theorem calls_of_obsEq {α : Type} {p q : ChannelM Rpm.Comp α} (h : ObsEq p q) (c : KeccakChannel) {n : ℕ}
    (hq : Calls (runC q Rpm.queryPermutation c) n) : Calls (runC p Rpm.queryPermutation c) n := by
  rw [← calls_map_iff obsOf, h Rpm.queryPermutation c, calls_map_iff]
  exact hq

/-- The final stream-consumed check makes no call. -/
theorem free0_check {α : Type} (a : α) :
    Free0 (do
      if (← get).cursor ≠ (← get).stream.size then throw Error.streamNotConsumed
      pure a : ChannelM Rpm.Comp α) := by
  refine free0_bind (fun c ↦ by rw [runC_get]; exact trivial) fun _ ↦
    free0_bind (fun c ↦ by rw [runC_get]; exact trivial) fun _ ↦ ?_
  split
  · exact free0_bind (fun c ↦ by rw [runC_throw]; exact trivial) fun _ ↦ free0_pure _
  · exact free0_pure _

/-- **π1's verifier's calls**: the contract's IV, the seed, and the rounds' of the chain program its reduction is,
on public inputs of 32 bytes and the deployed program IV. -/
theorem length_commitment_bytes (c : Spec.LeanPcs.Commitment) : c.bytes.length = 64 := by
  rw [Spec.LeanPcs.Commitment.bytes, List.length_append, Pi1.Bytes.length_digestBytes,
    Pi1.Bytes.elementBytes_eq_scalarBytes,
    Pi1.Bytes.length_scalarBytes]

/-- **π1's verifier's calls**: the contract's IV and the seed (one block each), and the rounds' of the chain program
its reduction is, on public inputs of 32 bytes, the deployed program IV, at six tables. -/
theorem calls_verifyWith (shape : Shape) (hh : shape.heights.length = 6) (setup : Spec.LeanPcs.Commitment)
    (publicInput stream : Bytes) (hpi : publicInput.length = 32) (P : ChainProg (Reduced E)) (L : Layout)
    (hobs : ObsEq (m := Rpm.Comp) (reduce shape (publicWords publicInput)) (runW P L)) (hfit : L.Fits P.rounds) :
    Calls (verifyWith Rpm.queryPermutation shape setup Data.programIv publicInput stream)
      (1 + (1 + (roundsCost L 0 P.rounds + 0) + 0)) := by
  unfold verifyWith contractIvWith
  refine calls_bind_always (calls_mono (chainStateWith_calls _) ?_) (always_chainStateWith_length _) fun iv hiv ↦ ?_
  · simp only [List.length_append, length_commitment_bytes, shapeBytes, List.length_map, hh, List.length_cons,
      List.length_nil]
    decide
  refine calls_bind ?_ fun _ ↦ trivial
  unfold reduceWith KeccakChannel.initWith seedWith
  rw [bind_assoc]
  refine calls_bind_always (calls_mono (chainStateWith_calls _) ?_) (always_chainStateWith_length _) fun st hst ↦ ?_
  · simp only [List.length_append, hiv, hpi]
    decide
  rw [pure_bind]
  show Calls (runC (reduce shape (publicWords publicInput) >>= _) Rpm.queryPermutation _) _
  rw [runC_bind]
  refine calls_bind (calls_of_obsEq hobs _ (calls_runW P L _ rfl hst hfit)) fun r ↦ ?_
  obtain ⟨_ | red, c₁⟩ := r
  · exact trivial
  refine free0_bind (fun c ↦ by rw [runC_get]; exact trivial) (fun _ ↦
    free0_bind (fun c ↦ by rw [runC_get]; exact trivial) fun _ ↦ ?_) c₁
  split
  · exact free0_bind (fun c ↦ by rw [runC_throw]; exact trivial) fun _ ↦ free0_pure _
  · exact free0_pure _

/-- **The verifier's calls are bounded** when, at each reference shape, its reduction is a chain program of the
public input's words laid out alike, whose rounds' calls are at most `Qr`. -/
theorem verifierCost_of (prog : Shape → List E → ChainProg (Reduced E)) (L : Shape → Layout)
    (hobs : ∀ shape ∈ Security.Pi1.shapes, ∀ pw,
      ObsEq (m := Rpm.Comp) (reduce shape pw) (runW (prog shape pw) (L shape)))
    (hfit : ∀ shape ∈ Security.Pi1.shapes, ∀ pw, (L shape).Fits (prog shape pw).rounds)
    (hh : ∀ shape ∈ Security.Pi1.shapes, shape.heights.length = 6) {Qr : ℕ}
    (hr : ∀ shape ∈ Security.Pi1.shapes, ∀ pw, roundsCost (L shape) 0 (prog shape pw).rounds ≤ Qr) :
    Pi1.Sound.VerifierCost (Qr + 2) := by
  intro shape hs setup publicInput stream hpi
  exact calls_mono (calls_verifyWith shape (hh shape hs) setup publicInput stream hpi _ _ (hobs shape hs _)
    (hfit shape hs _)) (by have := hr shape hs (publicWords publicInput); omega)

end Pi1.Sound.Link

end
