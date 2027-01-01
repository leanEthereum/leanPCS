-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Facts
public import Pi1.Sound.Game

/-!
# π1's verifier, accepted, traced

`Spec.Pi1.verifyWith` hashes the contract's IV, starts the channel at the seed (the chain's state of the name, the IV
and the public input), runs the reduction, requires the stream consumed, and accepts when every value required zero is.
What it accepts depends on the reduction's run only through what `Code.obsOf` observes (`accepted_reduceWithP`), so a
reduction observationally equal to a chain program (`Code.ObsEq`, the code link) is accepted alike
(`accepted_eq_of_obsEq`). **`always_verify`**: in a recorded game over the model's permutation, an accepted run's
claims are `claims setup` of the chain program's result, its seed's sponge run and its rounds' trace are in the calls
(`Verified`).
-/

@[expose] public section

open Security

namespace Pi1.Sound.Link

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Pi1.Rounds
  Pi1.Sound.Code PcsUse.Rate
open PcsUse (Always SpSt always_bind always_pure always_map always_recorded_bind)
open Security.Frame (recorded)

section Generic

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- `reduceWith` with the reduction `p`. -/
def reduceWithP (p : ChannelM m (Reduced E)) (iv publicInput stream : Bytes) :
    m (Except Error (Reduced E) × KeccakChannel) := do
  let channel ← KeccakChannel.initWith π name iv publicInput stream
  let run : ChannelM m (Reduced E) := do
    let reduced ← p
    if (← get).cursor ≠ (← get).stream.size then throw Error.streamNotConsumed
    pure reduced
  (run.run π).run.run channel

omit [LawfulMonad m] in
theorem reduceWith_eq (shape : Shape) (iv publicInput stream : Bytes) :
    reduceWith π shape iv publicInput stream =
      reduceWithP π (reduce shape (publicWords publicInput)) iv publicInput stream := rfl

/-- What the verifier accepts of an observed run: its value, when it succeeded, every value required zero is zero
and the stream is consumed. -/
def acc {α : Type} (x : Except Error α × Option (Array UInt8 × Nat × Nat × Bytes × Bool)) : Option α :=
  match x with
  | (.ok r, some (s, cur, _, _, true)) => if cur = s.size then some r else none
  | _ => none

theorem accepted_reduceWithP (p : ChannelM m (Reduced E)) (iv publicInput stream : Bytes) :
    accepted <$> reduceWithP π p iv publicInput stream =
      KeccakChannel.initWith π name iv publicInput stream >>= fun ch ↦
        (fun x ↦ acc (obsOf x)) <$> runC p π ch := by
  unfold reduceWithP
  rw [map_bind]
  refine bind_congr fun ch ↦ ?_
  show accepted <$> runC _ π ch = _
  rw [runC_bind, map_bind, map_eq_bind_pure_comp]
  refine bind_congr fun r ↦ ?_
  obtain ⟨_ | a, c'⟩ := r
  · show accepted <$> (pure (Except.error _, c') : m _) = _
    rw [map_pure]
    rfl
  · show accepted <$> runC _ π c' = _
    simp only [runC_bind, runC_get, pure_bind]
    by_cases h : c'.cursor = c'.stream.size
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, runC_pure, map_pure]
      unfold accepted acc obsOf
      cases hz : c'.zeros.all (· == 0) <;> simp [hz, h]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      simp only [runC, bind_pure_comp, ReaderT.run_map, ReaderT.run_throw, ExceptT.map_throw, ExceptT.run_throw,
          StateT.run_pure, map_pure, accepted, Function.comp_apply]
      unfold acc obsOf
      cases c'.zeros.all (· == 0) <;> simp [h]

/-- **An observationally equal reduction is accepted alike.** -/
theorem accepted_eq_of_obsEq {p q : ChannelM m (Reduced E)} (h : ObsEq p q) (iv publicInput stream : Bytes) :
    accepted <$> reduceWithP π p iv publicInput stream = accepted <$> reduceWithP π q iv publicInput stream := by
  rw [accepted_reduceWithP, accepted_reduceWithP]
  refine bind_congr fun ch ↦ ?_
  simpa only [Functor.map_map, Function.comp_def] using congrArg (acc <$> ·) (h π ch)

end Generic

/-! ## The accepted run in a recorded game -/

variable (P : ChainProg (Reduced E)) (L : Layout)

/-- **A verified run**, in the calls `Lg`: an IV, the seed's sponge run, the rounds' trace from the channel at the
seed, the tail, every value required zero zero, and the claims those of the chain program's result. -/
def Verified (Lg : Rpm.Log) (setup : Spec.LeanPcs.Commitment) (publicInput stream : Bytes) (claims' : List Bytes) :
    Prop :=
  ∃ iv t₀ xs done c₁, Drawn Lg (name ++ iv ++ publicInput) t₀ ∧
    RoundsTrace P L Lg P.rounds [] (KeccakChannel.start ((rateOf t₀.1).take stateBytes) stream) xs done c₁ ∧
    24 * P.tail ≤ c₁.stream.size - c₁.cursor ∧ (∀ z ∈ c₁.zeros.toList, z = 0) ∧
    (∀ z ∈ P.tailZeros done (scalarsAt (rest c₁) P.tail), z = 0) ∧
    claims' = claims setup (P.out done (scalarsAt (rest c₁) P.tail))

theorem all_beq_zero {zs : Array E} (h : zs.all (· == 0) = true) : ∀ z ∈ zs.toList, z = 0 := by
  intro z hz
  have := Array.all_eq_true_iff_forall_mem.mp h z (Array.mem_toList_iff.mp hz)
  simpa using this

/-- **An accepted run is verified**: in a recorded game over the model's permutation, at a shape whose reduction is
observationally equal to the chain program `P` laid out by `L`. -/
theorem always_verify (shape : Shape) (setup : Spec.LeanPcs.Commitment) (programIv publicInput stream : Bytes)
    (hobs : ObsEq (m := Rpm.Comp) (reduce shape (publicWords publicInput)) (runW P L)) (hfit : L.Fits P.rounds) :
    Always (recorded (verifyWith Rpm.queryPermutation shape setup programIv publicInput stream)) fun q ↦
      ∀ cl, q.1 = some cl → Verified P L q.2 setup publicInput stream cl := by
  have e : verifyWith Rpm.queryPermutation shape setup programIv publicInput stream =
      contractIvWith Rpm.queryPermutation shape programIv setup >>= fun iv ↦
        (fun o ↦ o.map (claims setup)) <$>
          (KeccakChannel.initWith Rpm.queryPermutation name iv publicInput stream >>= fun ch ↦
            (fun x ↦ acc (obsOf x)) <$> runC (runW P L) Rpm.queryPermutation ch) := by
    unfold verifyWith
    refine bind_congr fun iv ↦ ?_
    have h1 := accepted_eq_of_obsEq Rpm.queryPermutation hobs iv publicInput stream
    rw [← reduceWith_eq, accepted_reduceWithP] at h1
    rw [← h1, Functor.map_map, map_eq_bind_pure_comp]
    rfl
  rw [e]
  refine always_recorded_bind (Pi1.Sound.always_true _) fun p _ ↦ ?_
  rw [PcsUse.recorded_map]
  refine always_map ?_
  simp only [KeccakChannel.initWith, seedWith, Pi1.Bytes.chainStateWith_eq_take, bind_assoc, bind_map_left, pure_bind]
  refine always_recorded_bind (always_recorded_chainRateWith _) fun q hq ↦ ?_
  obtain ⟨t₀, ht₀, he⟩ := hq
  rw [PcsUse.recorded_map]
  refine always_map (PcsUse.Always.mono (fun r hr ↦ ?_) (ok_runW P L _ rfl hfit))
  intro cl hcl
  dsimp only at hcl ⊢
  obtain ⟨⟨res, c'⟩, Lr⟩ := r
  cases res with
  | error e => simp [obsOf, acc] at hcl
  | ok red =>
    obtain ⟨xs, done, c₁, htr, hle, hc', hred⟩ := hr red rfl
    simp only [obsOf, Option.map_eq_some_iff] at hcl
    obtain ⟨red', hacc, rfl⟩ := hcl
    have hz : c'.zeros.all (· == 0) = true := by
      revert hacc; unfold acc; cases c'.zeros.all (· == 0) <;> simp
    have hred' : red' = red := by
      revert hacc; unfold acc; rw [hz]; dsimp only; split_ifs <;> simp [eq_comm]
    subst hred'
    have hz' := all_beq_zero hz
    subst hc'
    rw [zeros_foldl_pushZero] at hz'
    rw [he] at htr
    refine ⟨p.1, t₀, xs, done, c₁, (Drawn.append_right (L := q.2) ht₀ Lr).append_left p.2, ?_, hle,
      fun z h ↦ hz' z (List.mem_append_left _ h), fun z h ↦ hz' z (List.mem_append_right _ h), by rw [hred]⟩
    exact RoundsTrace.mono P L (fun e he ↦ by
      rw [PcsUse.commitQueries_append, PcsUse.commitQueries_append]
      exact List.mem_append_right _ (List.mem_append_right _ he)) htr

end Pi1.Sound.Link

end
