module

public import LeanPcs.Zk.Step.RunIdealDefs
public import LeanPcs.Zk.Step.RunIdealQueries
public import LeanPcs.Zk.Step.RunIdealChoice
public import LeanPcs.Zk.Step.HashedLe
public import LeanPcs.Complete.Moves
public import LeanPcs.Complete.Levels
public import LeanPcs.Zk.Step.MerkleWalk
public import LeanPcs.Zk.Stop.Program

/-!
# The opening from a fresh start

Step S5 of the run against the ideal opening (`RunIdealSteps.lean`'s `opening_step`) is
`opening_step_proved` (`RunIdealOpeningStep.lean`), from three steps:

| step | statement | what it says |
| --- | --- | --- |
| S5a | `opening_run_le` | the run in the environment is the driver's run in the oracles (proved) |
| S5b | `driverLeIdeal` | the driver's run against the ideal driver's, on any script (`RunIdealDriver.lean`) |
| S5c | `idealDriver_coins_le_proved` | the ideal driver's level-`0` challenges are the ideal ones |

**The ideal driver** (`driveIdeal`) answers the script's moves as `driveLazy` does, with no
oracle: a challenge is a uniform draw, a proof of work always finds a nonce and draws the
challenge it leaves, a commitment keeps the height of its tree, and an opening is at the
program's positions.

S5b is the comparison of the two drivers on any script (`DriverLeIdeal`): from a sponge whose
next duplex inputs are new and answered by `F` (`SpFresh`), every answer of the driver is a
fresh uniform state, so the histories of the two runs have one law, but for a failed proof of
work and the coincidences of capacities (`hybridErr`). The opening's case of it is
`opening_le_idealDriver` (`RunIdealDriver.lean`), proved from it: the script first sends the scalar of the fresh start,
which is absorbed with no call, and the program is within a budget of `2^81` calls.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open LeanPcs.WhirProver (prodRound grindTries)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The sponge's next inputs -/

/-- **Every input of `π` with the last nine lanes of a state is new and answered by `F`.** -/
def FreshAll (s : RomSim) (c : RomCache) (state : KeccakState) : Prop :=
  ∀ x : Common.KState320,
    (∀ i, 16 ≤ i → i < 25 → Keccak.lane (state320Equiv.symm x) i = Keccak.lane state i) →
      FreshF s c x

/-- **The next duplex inputs of a sponge are new and answered by `F`**: all inputs with the last
nine lanes of its state if no scalar waits, and those that hold the first waiting scalar
otherwise, which every later duplex input does. -/
def SpFresh (s : RomSim) (c : RomCache) (sp : Sponge) : Prop :=
  match sp.pending with
  | [] => FreshAll s c sp.state
  | (x, _) :: _ => FreshStartAt s c sp.state x

/-! ## The ideal driver -/

/-- **The ideal environment of a script's moves**, as `driveLazy` with no oracle, on the same
state, of which it reads the program, the flags, the history, the heights of the trees and the
challenge that a proof of work left. A challenge is a uniform draw, or the challenge that the
last proof of work left; a proof of work always passes and leaves a uniform challenge; a
commitment keeps the height of its tree; a query names the program's positions. -/
noncomputable def driveIdeal (fallback : History → Nat × List Nat) {A : Type} :
    (q : Move Word) → StateT (LazyDriver A) ProbComp q.Answer
  | .send x => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .read k =>
      pure ((), LazyDriver.hear { d with program := k x } (.send x) ())
    | _, _, _ => pure ((), d.stop.hear (.send x) ())
  | .sample => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .sample k => match d.sponge.ground with
      | some c => pure (c, LazyDriver.hear
          { d with program := k c, sponge := { d.sponge with ground := none } } .sample c)
      | none => do
        let c ← $ᵗ E
        pure (c, LazyDriver.hear { d with program := k c } .sample c)
    | _, _, _ => pure ((1 : E), d.stop.hear .sample (1 : E))
  | .grind => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .grind _ k => do
      let c ← $ᵗ E
      pure ((), LazyDriver.hear
        { d with program := k, sponge := { d.sponge with ground := some c } } .grind ())
    | _, _, _ => pure ((), d.stop.hear .grind ())
  | .commit word => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .commit height _ row k =>
      pure ((), LazyDriver.hear
        { d with program := k, trees := d.trees ++ [(⟨height, word, #[]⟩, row)] } (.commit word) ())
    | _, _, _ => pure ((), d.stop.hear (.commit word) ())
  | .query => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .query i ps _ => match d.trees[i]? with
      | none => pure (fallback d.heard, d.stop.hear .query (fallback d.heard))
      | some (tree, _) =>
        pure ((i, ps.map (· % 2 ^ tree.height)),
          LazyDriver.hear { d with awaiting := true } .query (i, ps.map (· % 2 ^ tree.height)))
    | _, _, _ => pure (fallback d.heard, d.stop.hear .query (fallback d.heard))
  | .rows opened => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, true, .query i _ k => match d.trees[i]? with
      | none => pure ((), d.stop.hear (.rows opened) ())
      | some _ => pure ((), LazyDriver.hear
          { d with program := k opened, awaiting := false } (.rows opened) ())
    | _, _, _ => pure ((), d.stop.hear (.rows opened) ())

/-- **Two states of the driver agree on what the ideal driver reads**: the program, the flags
of an awaited opening and of a stop, the history, the challenge that a proof of work left, and
the heights of the trees. -/
def Agree {A : Type} (d d' : LazyDriver A) : Prop :=
  d.program = d'.program ∧ d.awaiting = d'.awaiting ∧ d.stopped = d'.stopped ∧
    d.heard = d'.heard ∧ d.sponge.ground = d'.sponge.ground ∧
    d.trees.map (·.1.height) = d'.trees.map (·.1.height)

/-- **The error of the comparison of the two drivers**, from states of size `N`, for a driver
within a budget of `b` calls: the answer to a new input has the capacity of one of the at most
`N + b` edges, answers of `F` or rooted states, `(3 N + 3 b + 4) / 2^512` a call; and a search of
`grindTries` nonces for a proof of work of at most 17 bits finds none, `1 / 2^320` a search. -/
noncomputable def hybridErr (N b : Nat) : ℝ :=
  (b : ℝ) * (3 * N + 3 * b + 4) / 2 ^ 512 + (b : ℝ) / 2 ^ 320

/-! ## The steps -/

/-- A property of every value a computation can return holds of the value of its run. -/
theorem mem_support_of_runS {α : Type} (X : OracleComp LSpec α) :
    ∀ (s : RomSim) (c : RomCache), ∀ w ∈ support (runS X s c), w.1.1 ∈ support X := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro s c w hw
    rw [runS_pure] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    simp
  | query_bind t k ih =>
    intro s c w hw
    rw [runS_bind] at hw
    simp only [mem_support_bind_iff] at hw
    obtain ⟨v, -, hw⟩ := hw
    rw [mem_support_bind_iff]
    exact ⟨v.1.1, by simp, ih v.1.1 _ _ w hw⟩

/-- A property of the values of a continuation holds after a bind. -/
theorem forall_support_bind {α β : Type} {X : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {P : β → Prop} (h : ∀ a, ∀ r ∈ support (f a), P r) : ∀ r ∈ support (X >>= f), P r := by
  intro r hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨a, -, hr⟩ := hr
  exact h a r hr

/-- A property of a value holds of what `pure` returns. -/
theorem forall_support_pure {β : Type} {b : β} {P : β → Prop} (h : P b) :
    ∀ r ∈ support (pure b : OracleComp LSpec β), P r := by
  intro r hr
  rw [support_pure, Set.mem_singleton_iff] at hr
  exact hr ▸ h

/-- An event computed after a draw, at most another one for each possible value of the draw, is
so after the draw. -/
theorem prEvent_bind_mono_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    (g : α → ProbComp β) (q : β → Prop)
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ Pr{let y ← g a}[q y]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let y ← mx >>= g}[q y] := by
  have h' := prEvent_bind_mono_of_forall_le_of_support mx f g (fun b ↦ b) q
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

/-- The run of a script that first sends a scalar: the move, then the rest. -/
theorem interp_send_run {m : Type → Type} [Monad m] [LawfulMonad m] {D α : Type}
    (f : (q : Move Word) → StateT D m q.Answer) (x : E)
    (k : Unit → Rpm.Free (Move Word) Move.Answer α) (d : D) :
    ((Rpm.Free.query (Move.send x) k).interp f).run d =
      (f (.send x)).run d >>= fun r ↦ ((k r.1).interp f).run r.2 := by
  show ((Rpm.Free.query (Move.send x) (fun r : Move.Answer (Move.send x : Move Word) ↦ k r)).interp
    f).run d = _
  rw [Rpm.Free.interp_query, StateT.run_bind]

/-- **The ideal driver reads a scalar sent at a program that reads.** -/
theorem driveIdeal_send_first {A : Type} (fallback : History → Nat × List Nat) (x : E)
    (k' : E → VerifierProgram A) (sp : Sponge) (trees : List (Tree × Nat)) (front back : Bytes)
    (heard : History) :
    (driveIdeal fallback (.send x)).run
        ⟨.read k', sp, trees, front, back, heard, false, false, false⟩ =
      (pure ((), LazyDriver.hear ⟨k' x, sp, trees, front, back, heard, false, false, false⟩
          (.send x) ()) : ProbComp (Move.Answer (Move.send x : Move Word) × LazyDriver A)) := rfl

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 600 in
/-- The error of the comparison of the two drivers, at the budget of the opening, is within the
error of the opening and the term of the proofs of work. -/
theorem hybridErr_le (N : Nat) : hybridErr N (2 ^ 81) ≤ openErr N + grindError := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  simp only [hybridErr, openErr, grindError]
  push_cast
  have e1 : (2 : ℝ) ^ 81 * (3 * N + 3 * 2 ^ 81 + 4) / 2 ^ 512 ≤ ((N : ℝ) + 2 ^ 40) / 2 ^ 380 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hN]
  have e2 : (2 : ℝ) ^ 81 / 2 ^ 320 ≤ 1 / 2 ^ 200 := by norm_num
  linarith

end LeanPcs.Zk

end
