module

public import LeanPcs.Zk.Masked.Simulator
public import LeanPcs.Zk.Masked.AlgInterface
public import LeanPcs.Zk.Masked.WithHash
public import LeanPcs.Zk.Stop.Defs
public import LeanPcs.Common.FieldLaws
public import LeanPcs.WhirProver.Mle
public import LeanPcs.ToMathlib.Array
public import Mathlib.Tactic.Ring
public import LeanPcs.Zk.Invisible
public import LeanPcs.Zk.Masks
public import LeanPcs.Zk.Masked.Hybrids
public import LeanPcs.Zk.Shapes
public import LeanPcs.Zk.Step.Strategy

/-!
# The Merkle-lazy game as a strategy with a secret

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.Strategy`'s, which this module imports.

After the environment's choice, the Merkle-lazy game reads the masks only through the table the
prover holds (`Pick`). This module writes it as `LeanPcs.Common.Interactive` wants it: a strategy whose
secret is the masks, in an environment that never sees them.

* **The moves** (`GMove`): `plant`, a tree planted now, as `lazyCommit` does; `announce` of the
  commitment, its root, answered by the environment's point and the claimed value, or by nothing
  if the point does not hide the data; and the prover's moves of the opening (`iop`).
* **The strategy** (`gameStrategy`): `plant`, `announce`, then the moves of `tableMoves` on the
  table that `pick` opens, which end at the first fold challenge of level `0` in `K`.
* **The environment** (`gameMove`, `gameEnv`): the game's own state (`GameState`) with the state of
  the random oracles. It is stated for any way of holding the two random oracles (`RomBase`), the
  state of which is a parameter.
* **The end** (`gameEnd`): the verifier's run on the driver's proof and the environment's bit.
* **The factorization** (`inRom_lazyGame`, `lazyWorld_eq_strategyWorld`): the Merkle-lazy world is
  the environment's choice, then on admitted layouts the masks, the strategy in the environment and
  the end.
-/

open LeanPCS

@[expose] public section

open Security

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Protocol Spec.Verifier LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile Spec.Prover
open LeanPCS.Spec.Prover (Script stackWordFast grindTries)
open LeanPcs.Protocol (findNonceBelow)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The moves and the strategy -/

variable (L) in
/-- **The prover's moves once the environment's point is known**: none if the point does not
hide the data, and otherwise the moves of the opening of the table that `pick` opens. -/
def openingMoves {n : Nat} (pick : Pick n) (logInvRate : Nat) (masks : Vector K (2 ^ (n + 2))) :
    Option (Vector E n × E) → Rpm.Free (GMove n) GMove.Answer Unit
  | none => .pure ()
  | some (p, value) =>
    iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (L.point p).toList
      (pick.opened masks p value))

variable (L) in
/-- **The prover's moves once the tree is planted**: the commitment is announced, then the
opening. -/
def attemptMoves {n : Nat} (pick : Pick n) (logInvRate : Nat) (masks : Vector K (2 ^ (n + 2))) :
    Rpm.Free (GMove n) GMove.Answer Unit :=
  .query .announce (openingMoves L pick logInvRate masks)

variable (L) in
/-- **The Merkle-lazy game as a strategy**, its secret the masks: a tree is planted, the
commitment made, and opened. -/
def gameStrategy {n : Nat} (pick : Pick n) (logInvRate : Nat) (masks : Vector K (2 ^ (n + 2))) :
    Rpm.Free (GMove n) GMove.Answer Unit :=
  .query .plant fun _ ↦ attemptMoves L pick logInvRate masks

/-! ## The run in the random-oracle model -/

section Rom

variable {κ : Type} (base : RomBase (StateT κ ProbComp))

end Rom

/-! ## The environment -/

/-- **The game's own state**: the levels of the tree planted last, the commitment made, how the
environment decides, once it chose its point, the point and the claimed value, once an opening
started, and the state of the Merkle-lazy run of the opening. -/
structure GameState (n : Nat) where
  levels : Array (Array Digest320)
  commitment : Commitment
  decide : Option (Option Proof → OracleComp ESpec Bool)
  claim : Option (Vector E n × E)
  driver : LazyDriver (List E)

/-- The game's first state: no tree, no commitment, no opening. -/
def GameState.start (n : Nat) : GameState n :=
  ⟨#[], ⟨default⟩, none, none, ⟨.fail, ⟨default, [], none⟩, [], [], [], [], false, true, false⟩⟩

/-- **A tree planted**: its levels. -/
def plantStep (n logInvRate : Nat) : OracleComp LSpec (Array (Array Digest320)) :=
  plantLevels lazyOps (zkHeight n logInvRate)

variable (L) in
/-- **The start of an opening**: the seed of the claim. -/
def openStep (n logInvRate : Nat) (commitment : Commitment) (p : Vector E n) (value : E) :
    OracleComp LSpec KeccakState :=
  claimSeedWith lazyOps.perm ⟨n + 2, logInvRate⟩ commitment ⟨L.point p, value⟩

variable (L) in
/-- **The first state of the Merkle-lazy run of an opening**: the verifier's program, ended at the
first fold challenge of level `0` in `K` (`stopInK`), the sponge on the seed, the planted tree of
level `0`, no byte and no move. -/
def openDriver (n logInvRate : Nat) (levels : Array (Array Digest320)) (p : Vector E n)
    (value : E) (seed : KeccakState) : LazyDriver (List E) :=
  ⟨stopInK 0 Spec.Verifier.Whir.initialFold
      (Spec.LeanPcs.verifyWhir (zkLevels n logInvRate) (n + 2) (L.point p).toList value),
    ⟨seed, [], none⟩,
    [(⟨zkHeight n logInvRate, fun _ ↦ [], levels⟩, (⟨n + 2, logInvRate⟩ : Shape).lanes)],
    [], [], [], false, false, false⟩

variable (L) in
/-- **The end of a Merkle-lazy opening**: the verifier's run on the proof of the driver's last
state; the proof if it is accepted with no fold challenge of level `0` in `K`. -/
def lazyEnd (n logInvRate : Nat) (commitment : Commitment) (p : Vector E n) (value : E)
    (driver : LazyDriver (List E)) : OracleComp LSpec (Option Proof) :=
  match driver.proof with
  | none => pure none
  | some proof => do
    match ← verifyFoldsH lazyOps.hash lazyOps.perm ⟨n + 2, logInvRate⟩ commitment
        ⟨L.point p, value⟩ proof with
    | none => pure none
    | some folds =>
      pure (if (folds.take Spec.Verifier.Whir.initialFold).all fun x ↦ !inK x then some proof else none)

/-- **The environment of the game's moves**, on the game's own state. `plant` plants a tree.
`announce` forms the commitment of the last planted root, runs the environment's choice of the
point, and if the point hides the data starts the opening of the claim of the data's value. A move
of the script is answered by `driveLazy`. The masks are read by no move. -/
def gameMove (choice : EnvChoice L) :
    (q : GMove choice.n) → StateT (GameState choice.n) (OracleComp LSpec) q.Answer
  | .plant => fun g ↦ do
    let levels ← plantStep choice.n choice.logInvRate
    pure ((), { g with levels := levels })
  | .announce => fun g ↦ do
    let commitment : Commitment := ⟨plantedRoot choice.n choice.logInvRate g.levels⟩
    let pd ← lazyOps.env (choice.choosePoint commitment)
    let value := L.value choice.data pd.1
    if L.hides pd.1 then do
      let seed ← openStep L choice.n choice.logInvRate commitment pd.1 value
      pure (some (pd.1, value),
        { g with
          commitment := commitment, decide := some pd.2, claim := some (pd.1, value)
          driver := openDriver L choice.n choice.logInvRate g.levels pd.1 value seed })
    else
      pure (none, { g with commitment := commitment, decide := some pd.2, claim := none })
  | .iop move => fun g ↦
    (fun y ↦ (y.1, { g with driver := y.2 })) <$>
      (driveLazy lazyOps grindTries (fun _ ↦ (0, [])) move).run g.driver

/-- **The end of the game**, from its own last state: false if no commitment was made; the
environment's bit on no proof if its point does not hide the data; otherwise its bit on the
proof of the opening (`lazyEnd`). -/
def gameEnd (choice : EnvChoice L) (g : GameState choice.n) : OracleComp LSpec Bool :=
  match g.decide with
  | none => pure false
  | some decide =>
    match g.claim with
    | none => lazyOps.env (decide none)
    | some (p, value) => do
      let proof ← lazyEnd L choice.n choice.logInvRate g.commitment p value g.driver
      lazyOps.env (decide proof)

/-! ## The game after the commitment, on the game's own state -/

/-- **The Merkle-lazy game after the commitment**: false if none was made; otherwise the
environment's point, the Merkle-lazy opening of the claim of the data's value there, and the
environment's bit. -/
def commitTail (choice : EnvChoice L) (pick : Pick choice.n) :
    Option (LazyCommitted choice.n) → OracleComp LSpec Bool
  | none => pure false
  | some committed =>
    lazyOps.env (choice.choosePoint committed.commitment) >>= fun pd ↦
      lazyProve L lazyOps pick choice.logInvRate committed pd.1
        (L.value choice.data pd.1) >>= fun y ↦ lazyOps.env (pd.2 y.1)

/-- **The Merkle-lazy game**: the environment's choice, and on an admitted layout the masks, the
commitment and the game after it. -/
theorem lazyGame_eq_commitTail (pick : (n : Nat) → Vector K (L.dataLen n) → Pick n)
    (env : Environment L) :
    lazyGame pick env =
      lazyOps.env env >>= fun choice ↦
        if L.Valid choice.n choice.logInvRate then
          lazyOps.lift (Rpm.liftCoins (uniformTable (choice.n + 2))) >>=
            fun masks ↦ lazyCommit lazyOps (pick choice.n choice.data) choice.logInvRate masks >>=
              commitTail choice (pick choice.n choice.data)
        else pure false := by
  unfold lazyGame lazyWorldWith
  refine bind_congr fun choice ↦ ?_
  by_cases hvalid : L.Valid choice.n choice.logInvRate
  · simp only [hvalid, ↓reduceIte]
    refine bind_congr fun masks ↦ bind_congr fun made ↦ ?_
    cases made <;> rfl
  · simp only [hvalid, ↓reduceIte]

/-- **A script in the environment of the game's moves** runs as in `driveLazy`, on the state of
the opening's run. -/
theorem interp_iop_run {α : Type} (choice : EnvChoice L)
    (c : Rpm.Free (Move Word) Move.Answer α) (g : GameState choice.n) :
    (c.interp fun q ↦ gameMove choice (.iop q)).run g =
      (fun y ↦ (y.1, { g with driver := y.2 })) <$>
        (c.interp (driveLazy lazyOps grindTries fun _ ↦ (0, []))).run g.driver := by
  induction c generalizing g with
  | pure a =>
    show (pure (a, g) : OracleComp LSpec (α × GameState choice.n)) =
      (fun y ↦ (y.1, { g with driver := y.2 })) <$>
        (pure (a, g.driver) : OracleComp LSpec (α × LazyDriver (List E)))
    rw [map_pure]
  | query q k ih =>
    simp only [Rpm.Free.interp_query, StateT.run_bind, map_bind]
    show ((fun y ↦ (y.1, { g with driver := y.2 })) <$>
      (driveLazy lazyOps grindTries (fun _ ↦ (0, [])) q).run g.driver) >>= _ = _
    rw [bind_map_left]
    exact bind_congr fun y ↦ ih y.1 _

/-- The Merkle-lazy opening at a point that does not hide the data gives no proof. -/
theorem lazyProve_of_not_hides {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (committed : LazyCommitted n) (p : Vector E n) (value : E) (hh : L.hides p = false) :
    lazyProve L lazyOps pick logInvRate committed p value = pure (none, []) := by
  unfold lazyProve
  simp only [hh, Bool.not_false, ↓reduceIte]

/-- **The Merkle-lazy opening at a point that hides the data**: the start of the opening, the
script's moves in `driveLazy` from the first state, and the end. -/
theorem lazyProve_bind {n logInvRate : Nat} {first : Spec.LeanPcs.Level} {rest : List Spec.LeanPcs.Level}
    (hladder : ladder (n + 2) logInvRate = some (first :: rest)) (pick : Pick n)
    (committed : LazyCommitted n) (p : Vector E n) (value : E) (hh : L.hides p = true)
    {β : Type} (F : Option Proof → OracleComp LSpec β) :
    (lazyProve L lazyOps pick logInvRate committed p value >>= fun y ↦ F y.1) =
      openStep L n logInvRate committed.commitment p value >>= fun seed ↦
        ((tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (L.point p).toList
          (pick.opened committed.masks p value)).interp
            (driveLazy lazyOps grindTries fun _ ↦ (0, []))).run
              (openDriver L n logInvRate committed.levels p value seed) >>=
          fun d ↦ lazyEnd L n logInvRate committed.commitment p value d.2 >>= F := by
  have hl : zkLevels n logInvRate = first :: rest := by
    simp only [zkLevels, hladder, Option.getD_some]
  unfold lazyProve
  simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hladder, bind_assoc,
    openStep, openDriver, lazyEnd, tableMoves, zkHeight, hl]
  refine bind_congr fun seed ↦ bind_congr fun d ↦ ?_
  cases d.2.proof with
  | none => simp only [pure_bind]
  | some proof =>
    simp only [bind_assoc]
    refine bind_congr fun folds ↦ ?_
    cases folds <;> simp only [pure_bind]

/-- The `plant` move runs `plantStep` and keeps the tree's levels in the game's state. -/
theorem gameMove_plant_run (choice : EnvChoice L) (g : GameState choice.n) :
    (gameMove choice .plant).run g =
      plantStep choice.n choice.logInvRate >>= fun levels ↦
        pure ((), { g with levels := levels }) := rfl

/-- The `announce` move lets the environment choose a point and starts an opening if it hides. -/
theorem gameMove_announce_run (choice : EnvChoice L) (g : GameState choice.n) :
    (gameMove choice .announce).run g =
      lazyOps.env (choice.choosePoint ⟨plantedRoot choice.n choice.logInvRate g.levels⟩) >>=
        fun pd ↦
        if L.hides pd.1 then
          openStep L choice.n choice.logInvRate ⟨plantedRoot choice.n choice.logInvRate g.levels⟩
            pd.1 (L.value choice.data pd.1) >>= fun seed ↦
            pure (some (pd.1, L.value choice.data pd.1),
              { g with
                commitment := ⟨plantedRoot choice.n choice.logInvRate g.levels⟩
                decide := some pd.2, claim := some (pd.1, L.value choice.data pd.1)
                driver := openDriver L choice.n choice.logInvRate g.levels pd.1
                  (L.value choice.data pd.1) seed })
        else
          pure (none,
            { g with
              commitment := ⟨plantedRoot choice.n choice.logInvRate g.levels⟩
              decide := some pd.2, claim := none }) := rfl

/-- **The game after the commitment is the attempt's moves in the environment, then the end**,
from a state of the game that holds the planted levels. -/
theorem commitTail_some {choice : EnvChoice L}
    (hvalid : L.Valid choice.n choice.logInvRate) (pick : Pick choice.n)
    (masks : Vector K (2 ^ (choice.n + 2))) (g : GameState choice.n) :
    commitTail choice pick (some ⟨masks, g.levels,
        ⟨plantedRoot choice.n choice.logInvRate g.levels⟩⟩) =
      ((attemptMoves L pick choice.logInvRate masks).interp (gameMove choice)).run g >>=
        fun z ↦ gameEnd choice z.2 := by
  obtain ⟨first, rest, hladder, -⟩ := ladder_zkValid hvalid.zk
  rw [attemptMoves, Rpm.Free.interp_query, StateT.run_bind, gameMove_announce_run, commitTail]
  simp only [bind_assoc]
  refine bind_congr fun pd ↦ ?_
  cases hh : L.hides pd.1
  · rw [lazyProve_of_not_hides _ _ _ _ _ hh, pure_bind]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, openingMoves, Rpm.Free.interp_pure,
      StateT.run_pure, gameEnd]
  · refine (lazyProve_bind hladder pick _ pd.1 _ hh fun proof ↦ lazyOps.env (pd.2 proof)).trans ?_
    simp only [↓reduceIte, bind_assoc, pure_bind, openingMoves, interp_iopMoves, interp_iop_run,
      bind_map_left, gameEnd]

section Rom

variable {κ : Type} (base : RomBase (StateT κ ProbComp))

/-- **The environment of the game's moves in the random-oracle run**: its state is the game's own
with the indifferentiability simulator's and the two random oracles'. -/
noncomputable def gameEnv (choice : EnvChoice L) (q : GMove choice.n) :
    StateT (GameState choice.n × (RomSim × κ)) ProbComp q.Answer :=
  inRomS base (gameMove choice q)

/-- **The end of the game in the random-oracle run**, from the last state of the strategy's run:
the bit and the last state of the random oracles. -/
noncomputable def gamePost (choice : EnvChoice L)
    (z : Unit × GameState choice.n × (RomSim × κ)) : ProbComp (Bool × (RomSim × κ)) :=
  (inRom base (gameEnd choice z.2.1)).run z.2.2

/-- **The game after the environment's choice, as a strategy in the environment**: on an
admitted layout the masks, the strategy's run from the game's first state, and the end; false
otherwise. -/
noncomputable def strategyTail (pick : (n : Nat) → Vector K (L.dataLen n) → Pick n)
    (c : EnvChoice L × (RomSim × κ)) : ProbComp (Bool × (RomSim × κ)) :=
  if L.Valid c.1.n c.1.logInvRate then do
    let masks ← masksLaw (c.1.n + 2)
    let z ← ((gameStrategy L (pick c.1.n c.1.data) c.1.logInvRate masks).interp
      (gameEnv base c.1)).run (GameState.start c.1.n, c.2)
    gamePost base c.1 z
  else pure (false, c.2)

/-- **The environment's choice in the random-oracle run**, with the state it leaves. -/
noncomputable def choiceRun (env : Environment L) (s : RomSim × κ) :
    ProbComp (EnvChoice L × (RomSim × κ)) :=
  (inRom base (lazyOps.env env)).run s

/-- **The Merkle-lazy game as a strategy in the environment**, from a state of the random
oracles: the environment's choice, then `strategyTail`. -/
noncomputable def strategyRun (pick : (n : Nat) → Vector K (L.dataLen n) → Pick n)
    (env : Environment L) (s : RomSim × κ) :
    ProbComp (Bool × (RomSim × κ)) :=
  choiceRun base env s >>= strategyTail base pick

/-- A record of a planted tree's leaves does nothing in the run, if the random oracles' does
nothing. -/
theorem inRom_note (hnote : ∀ leaves, base.note leaves = pure ()) (leaves : List Bytes) :
    inRom base (lazyOps.note leaves) = pure () := by
  refine StateT.ext fun s ↦ ?_
  simp [inRom_run, lazyOps, lazyImpl, hnote]

/-- **Coins of the game are VCVio's coins** in the run, the state untouched, if the random
oracles' coins are. -/
theorem inRom_liftCoins
    (hcoin : ∀ (n : Nat) (s : RomSim × κ),
      (inRom base (askL (.coin n))).run s = (·, s) <$> ($[0..n] : ProbComp _))
    {α : Type} (c : Rpm.Coins α) (s : RomSim × κ) :
    (inRom base (lazyOps.lift (Rpm.liftCoins c))).run s = (·, s) <$> c.toProbComp := by
  induction c with
  | pure a => simp [lazyOps, Rpm.liftCoins, inRom_pure]
  | query n k ih =>
    have h : lazyOps.lift (Rpm.liftCoins (.query n k)) =
        askL (.coin n) >>= fun r ↦ lazyOps.lift (Rpm.liftCoins (k r)) := by
      simp [lazyOps, Rpm.liftCoins]
    rw [h, inRom_bind, StateT.run_bind, hcoin, bind_map_left, Rpm.Coins.toProbComp_query, map_bind]
    exact bind_congr fun r ↦ ih r

/-- **The Merkle-lazy commitment in the run**, on an admitted layout: a tree is planted, and the
commitment is its root. -/
theorem inRom_lazyCommit (hnote : ∀ leaves, base.note leaves = pure ()) {n logInvRate : Nat}
    (hvalid : L.Valid n logInvRate) (pick : Pick n) (masks : Vector K (2 ^ (n + 2))) :
    inRom base (lazyCommit lazyOps pick logInvRate masks) =
      inRom base (plantStep n logInvRate >>= fun levels ↦
        pure (some ⟨masks, levels, ⟨plantedRoot n logInvRate levels⟩⟩)) := by
  obtain ⟨first, rest', hladder, -⟩ := ladder_zkValid hvalid.zk
  have hmin : ¬(n + 2 < Zk.minVariables) := Nat.not_lt.mpr hvalid.zk.2
  have hh : zkHeight n logInvRate = levelHeight (n + 2) first.whir := by
    simp only [zkHeight, zkLevels, hladder, Option.getD_some, List.head?_cons, Option.map_some]
  have e : lazyCommit lazyOps pick logInvRate masks =
      lazyOps.note (leafContents (levelHeight (n + 2) first.whir)
        (stackWordFast (n + 2) logInvRate (pick.committed masks).toArray)) >>= fun _ ↦
        plantStep n logInvRate >>= fun levels ↦
          pure (some ⟨masks, levels, ⟨plantedRoot n logInvRate levels⟩⟩) := by
    rw [lazyCommit]
    simp only [hmin, ↓reduceIte, hladder, plantStep, plantedRoot, hh]
  rw [e, inRom_bind, inRom_note base hnote, pure_bind]

/-- **The Merkle-lazy commitment and the game after it are the strategy in the environment, then
the end**, in the run, from a state of the game where no commitment was made. -/
theorem inRom_commitTail (hnote : ∀ leaves, base.note leaves = pure ())
    (choice : EnvChoice L) (hvalid : L.Valid choice.n choice.logInvRate)
    (pick : Pick choice.n) (masks : Vector K (2 ^ (choice.n + 2))) (g : GameState choice.n) :
    inRom base (lazyCommit lazyOps pick choice.logInvRate masks >>= commitTail choice pick) =
      inRom base (((gameStrategy L pick choice.logInvRate masks).interp (gameMove choice)).run g >>=
        fun z ↦ gameEnd choice z.2) := by
  rw [inRom_bind base, inRom_lazyCommit base hnote hvalid, ← inRom_bind base, gameStrategy,
    Rpm.Free.interp_query, StateT.run_bind, gameMove_plant_run]
  simp only [bind_assoc, pure_bind]
  rw [inRom_bind base, inRom_bind base]
  refine bind_congr fun levels ↦ ?_
  exact congrArg (inRom base) (commitTail_some hvalid pick masks { g with levels := levels })

/-- **The factorization of the Merkle-lazy game.** For random oracles whose record of a planted
tree does nothing and whose coins are uniform and keep the state, the run of the game is the
environment's choice, then on admitted layouts the masks, the strategy in the environment and the
end. -/
theorem inRom_lazyGame (hnote : ∀ leaves, base.note leaves = pure ())
    (hcoin : ∀ (n : Nat) (s : RomSim × κ),
      (inRom base (askL (.coin n))).run s = (·, s) <$> ($[0..n] : ProbComp _))
    (pick : (n : Nat) → Vector K (L.dataLen n) → Pick n) (env : Environment L)
    (s : RomSim × κ) :
    (inRom base (lazyGame pick env)).run s =
      strategyRun base pick env s := by
  rw [lazyGame_eq_commitTail, strategyRun, choiceRun, inRom_bind, StateT.run_bind]
  refine bind_congr fun c ↦ ?_
  by_cases hvalid : L.Valid c.1.n c.1.logInvRate
  · simp only [strategyTail, hvalid, ↓reduceIte]
    rw [inRom_bind, StateT.run_bind, inRom_liftCoins base hcoin, bind_map_left]
    refine bind_congr fun masks ↦ ?_
    rw [inRom_commitTail base hnote c.1 hvalid _ masks (GameState.start c.1.n), inRom_bind,
      StateT.run_bind, inRom_interp, bind_map_left]
    rfl
  · simp only [strategyTail, hvalid, ↓reduceIte, inRom_pure, StateT.run_pure]

end Rom

/-- **The Merkle-lazy game as a strategy in the environment**, over the two random oracles lazily
sampled, from their first state: the bit. -/
noncomputable def strategyWorld (pick : (n : Nat) → Vector K (L.dataLen n) → Pick n)
    (env : Environment L) : ProbComp Bool :=
  Prod.fst <$>
    strategyRun plainBase pick env (Common.SimState.init Common.KState320.zero, ∅)

/-- A coin of the game in the run over the two random oracles lazily sampled. -/
theorem inRom_plainBase_coin (n : Nat) (s : RomSim × RomCache) :
    (inRom plainBase (askL (.coin n))).run s = (·, s) <$> ($[0..n] : ProbComp _) := by
  rw [inRom_run, simulateQ_coin_run, Functor.map_map]

/-- **Lemma A.** The Merkle-lazy world is the environment's choice followed, on admitted layouts,
by the masks, the strategy in the environment and the end. -/
theorem lazyWorld_eq_strategyWorld (pick : (n : Nat) → Vector K (L.dataLen n) → Pick n)
    (env : Environment L) :
    lazyWorld pick env = strategyWorld pick env := by
  rw [strategyWorld, ← inRom_lazyGame plainBase (fun _ ↦ rfl) inRom_plainBase_coin, lazyWorld,
    runRom, inRom_run]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

end LeanPcs.Zk.Masked

end
