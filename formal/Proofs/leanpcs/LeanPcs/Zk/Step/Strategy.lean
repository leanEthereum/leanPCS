module

public import LeanPcs.Zk.Simulator
public import LeanPcs.Zk.Invisible
public import LeanPcs.Zk.Masks
public import LeanPcs.Zk.Shapes

/-!
# The Merkle-lazy game as a strategy with a secret

After the distinguisher's choice, the Merkle-lazy game reads the masks only through the table the
prover holds (`Pick`). This module writes it as `Common.Interactive` wants it: a strategy whose
secret is the masks, in an environment that never sees them.

* **The moves** (`GMove`): `plant`, answered by the out-of-domain point of the root of a tree
  planted now, computed twice as `lazyCommit` does; `announce` of the committed value at that
  point, answered by the distinguisher's point, the claimed value and the out-of-domain point of
  the opening, or by nothing if the point does not hide the data; and the prover's moves of the
  opening (`iop`).
* **The strategy** (`gameStrategy`): for each masks, `plant`, and if the second point has no
  coordinate in `K`, `announce` then the moves of `tableMoves` on the table that `pick` opens,
  which end at the first fold challenge of level `0` in `K`.
* **The environment** (`gameMove`, `gameEnv`): the game's own state (`GameState`) with the state of
  the random oracles. It is stated for any way of holding the two random oracles (`RomBase`), the
  state of which is a parameter.
* **The end** (`gameEnd`): the verifier's run on the driver's proof and the distinguisher's bit.
* **The factorization** (`inRom_lazyGame`, `lazyWorld_eq_strategyWorld`): the Merkle-lazy world
  that is false when no commitment is made is the distinguisher's choice, then on admitted layouts
  the masks, the strategy in the environment and the end.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.WhirProver (Script findNonceBelow stackWordFast grindTries)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The moves and the strategy -/

/-- **A move of the Merkle-lazy game** on data of `2^n` words: a tree planted, the committed value
announced, or a move of the opening's script. -/
inductive GMove (n : Nat) where
  | plant
  | announce (oodValue : E)
  | iop (move : Move Word)

/-- The answer to a move of the game: to `plant`, the out-of-domain point of the planted root,
computed twice; to `announce`, the distinguisher's point, the claimed value and the out-of-domain
point of the opening, or nothing if the point does not hide the data; to a move of the script, its
answer. Reducible, so that an answer has its type to `rw` and `simp`. -/
@[reducible] def GMove.Answer {n : Nat} : GMove n → Type
  | .plant => List E × List E
  | .announce _ => Option (Vector E n × E × List E)
  | .iop move => move.Answer

/-- A history of the game: its moves with their answers. -/
abbrev GHistory (n : Nat) : Type := Rpm.Free.Transcript (GMove n) GMove.Answer

/-- A computation of the script's moves as one of the game's moves. -/
def iopMoves {n : Nat} {α : Type} :
    Rpm.Free (Move Word) Move.Answer α → Rpm.Free (GMove n) GMove.Answer α
  | .pure a => .pure a
  | .query q k => .query (.iop q) fun r ↦ iopMoves (k r)

/-- The levels of the table of `2^(n + 2)` words, none if the ladder has none. -/
def zkLevels (n logInvRate : Nat) : List LeanPcs.Level := (ladder (n + 2) logInvRate).getD []

/-- The height of the tree of level `0` of the table of `2^(n + 2)` words. -/
def zkHeight (n logInvRate : Nat) : Nat :=
  levelHeight (n + 2) (((zkLevels n logInvRate).head?.map (·.whir)).getD ⟨0, 0, 0⟩)

/-! ## The run in the random-oracle model -/

section Rom

variable {κ : Type} (base : RomBase (StateT κ ProbComp))

/-- **The random-oracle run of a computation of the Merkle-lazy game**, from a state of the
indifferentiability simulator and of the two random oracles. -/
noncomputable def inRom {α : Type} (x : OracleComp LSpec α) : StateT (RomSim × κ) ProbComp α :=
  fun s ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((simulateQ (lazyImpl base) x).run s.1).run s.2

theorem inRom_run {α : Type} (x : OracleComp LSpec α) (s : RomSim × κ) :
    (inRom base x).run s =
      (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((simulateQ (lazyImpl base) x).run s.1).run s.2 :=
  rfl

theorem inRom_pure {α : Type} (a : α) : inRom base (pure a : OracleComp LSpec α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [inRom_run, simulateQ_pure, StateT.run_pure, map_pure]

theorem inRom_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    inRom base (x >>= f) = inRom base x >>= fun a ↦ inRom base (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [inRom_run, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

theorem inRom_map {α β : Type} (f : α → β) (x : OracleComp LSpec α) :
    inRom base (f <$> x) = f <$> inRom base x := by
  rw [map_eq_bind_pure_comp, inRom_bind, map_eq_bind_pure_comp]
  exact congrArg _ (funext fun a ↦ inRom_pure base _)

/-- **A computation of the game with a state of its own, in the random-oracle run**: its state
with the run's. -/
noncomputable def inRomS {D α : Type} (x : StateT D (OracleComp LSpec) α) :
    StateT (D × (RomSim × κ)) ProbComp α :=
  fun s ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (inRom base (x.run s.1)).run s.2

theorem inRomS_run {D α : Type} (x : StateT D (OracleComp LSpec) α) (s : D × (RomSim × κ)) :
    (inRomS base x).run s = (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (inRom base (x.run s.1)).run s.2 :=
  rfl

theorem inRomS_pure {D α : Type} (a : α) :
    inRomS base (pure a : StateT D (OracleComp LSpec) α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [inRomS_run, StateT.run_pure, inRom_pure, map_pure]

theorem inRomS_bind {D α β : Type} (x : StateT D (OracleComp LSpec) α)
    (f : α → StateT D (OracleComp LSpec) β) :
    inRomS base (x >>= f) = inRomS base x >>= fun a ↦ inRomS base (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [inRomS_run, StateT.run_bind, inRom_bind, map_bind, bind_map_left]

/-- **Moves interpreted in the game, then run in the random-oracle model**, are the moves
interpreted in the environment that runs each move there. -/
theorem inRom_interp {Q D α : Type} {A : Q → Type}
    (answer : (q : Q) → StateT D (OracleComp LSpec) (A q)) (c : Rpm.Free Q A α) (d : D)
    (s : RomSim × κ) :
    (inRom base ((c.interp answer).run d)).run s =
      (fun r ↦ ((r.1, r.2.1), r.2.2)) <$> (c.interp fun q ↦ inRomS base (answer q)).run (d, s) := by
  rw [← Rpm.Free.map_interp answer (fun x ↦ inRomS base x) (inRomS_pure base) (inRomS_bind base) c,
    inRomS_run, Functor.map_map]
  exact (id_map _).symm

end Rom

/-! ## The environment -/

/-- The root of the planted levels of a tree of level `0`. -/
def plantedRoot (n logInvRate : Nat) (levels : Array (Array Digest320)) : Digest320 :=
  (levels.getD (zkHeight n logInvRate) #[]).getD 0 default

/-! ## The game after the commitment, on the game's own state -/

/-- The game's form of a script is interpreted as the script, each move as a move of the game. -/
theorem interp_iopMoves {n : Nat} {α : Type} {m : Type → Type} [Monad m]
    (answer : (q : GMove n) → m q.Answer) (c : Rpm.Free (Move Word) Move.Answer α) :
    (iopMoves c).interp answer = c.interp fun q ↦ answer (.iop q) := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (answer (.iop q) >>= ·) (funext fun r ↦ ih r)

section Rom

variable {κ : Type} (base : RomBase (StateT κ ProbComp))

end Rom

end LeanPcs.Zk

end
