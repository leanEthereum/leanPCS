module

public import PcsUse.Zk.Transfer
public import PcsUse.Zk.Stop.Defs
public import LeanVM.Pcs.Zk.Moves
public import Common.Interactive

/-!
# The hybrids of leanPCS's zero knowledge

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Hybrids.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

The games between hybrid `H1` (`romWorld`, the real world in the two-oracle random-oracle model)
and the ideal world, and the errors of the steps between them, which `Main.lean` assembles.

* **The table the prover holds** (`Pick`): the table it commits, of which the commitment shows
  the value at the out-of-domain point, and the table it opens, from the point and the claimed
  value. `realPick`: the layout's table of the data, for both. `fakePick`: the table of zero data
  for the commitment, and for the opening a table of data with the claimed value at the point,
  its masks shifted so that it keeps the committed value at the out-of-domain point. It never
  reads the data.
* **The Merkle-lazy prover** (`plantLevels`, `lazyCommit`, `driveLazy`, `lazyProve`): the tree of
  level `0` of each commitment is planted with fresh uniform leaf digests, the nodes above
  hashed, and `H` is programmed at a leaf when its row is opened. The trees of the later levels
  are built as the honest prover builds them. No leaf of level `0` is hashed unless it is opened,
  and the table is read at the out-of-domain point and by the prover's moves only.
* **The game as a computation with oracles** (`LSpec`, `lazyGame`) and **its run in the
  random-oracle model** (`lazyImpl`, `lazyWorld`), where a programmed point is written in the
  cache of `H`.
* **The environment** (`ESpec`, `EnvChoice`, `Environment`): what is not the opening is a
  computation that asks coins, `H`, `π` and `π⁻¹`, and may reprogram `H` at a point, asking it
  there first (`askE`): a distinguisher (`envOf`), and beside it other commitments and openings,
  honest or Merkle-lazy, that a protocol makes under the same oracles. `romWorldE`: hybrid `H1`
  with such an environment.
* **The steps** (`RomCloseLazy`, `LazyCloseFake`, `RefuseClose`), for every environment, and their
  errors.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceBelow stackWordFast grindTries)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The table the prover holds -/

/-- **The table the prover holds**, from the masks of a commitment: the table it commits, and
the table it opens from the out-of-domain point, the data point and the claimed value. -/
structure Pick (n : Nat) where
  committed : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))
  opened : Vector K (2 ^ (n + 2)) → List E → Vector E n → E → Vector K (2 ^ (n + 2))

/-- **The honest prover's table**: the data in the layout with the masks. -/
def realPick (n : Nat) (data : Vector K (ZkLayout.dataLen n)) : Pick n where
  committed masks := ZkLayout.table data masks
  opened masks _ _ _ := ZkLayout.table data masks

open Classical in
/-- **Data with a given value at a point**, if there is any; the zero data otherwise. -/
noncomputable def fakeData {n : Nat} (p : Vector E n) (value : E) : Vector K (ZkLayout.dataLen n) :=
  if h : ∃ data : Vector K (ZkLayout.dataLen n), ZkLayout.value data p = value then h.choose
  else Vector.replicate _ 0

open Classical in
/-- **Masks that cancel the data** `fakeData p value` at the out-of-domain point, if there are
any; the zero masks otherwise. -/
noncomputable def fakeMask {n : Nat} (oodPoint : List E) (p : Vector E n) (value : E) :
    Vector K (2 ^ (n + 2)) :=
  if h : ∃ masks : Vector K (2 ^ (n + 2)),
      evalWords (ZkLayout.table (fakeData p value) masks) oodPoint = 0 then h.choose
  else Vector.replicate _ 0

/-- **The simulator's table**: the layout's table of zero data for the commitment; for the
opening, data with the claimed value at the point, the masks shifted so that the table keeps
its value at the out-of-domain point. -/
noncomputable def fakePick (n : Nat) : Pick n where
  committed masks := ZkLayout.table (Vector.replicate _ 0) masks
  opened masks oodPoint p value :=
    ZkLayout.table (fakeData p value) (addWords masks (fakeMask oodPoint p value))

/-! ## The environment -/

/-- **An environment's queries**: those of `ZSpec` (a coin, SHAKE256-320's `H`, `π` and `π⁻¹`), and
`H` reprogrammed at the bytes of a point with a digest. -/
abbrev ESpec := ZSpec + ((Bytes × Digest320) →ₒ Unit)

/-- A query of the statement's model as an environment's. -/
def askEnv : (q : Rpm.Query) → OracleComp ESpec q.Answer
  | .coin n => liftM (ESpec.query (.inl (.inl n)))
  | .permutation (.forward x) => liftM (ESpec.query (.inl (.inr (.inr (.forward x)))))
  | .permutation (.inverse y) => liftM (ESpec.query (.inl (.inr (.inr (.inverse y)))))

/-- A computation of the statement's model as an environment's. -/
def liftE {α : Type} (c : Rpm.Comp α) : OracleComp ESpec α := c.interp askEnv

/-- **The cost of an environment's query**: a coin nothing, a call of `H`, `π` or `π⁻¹` one, a
reprogramming two (`H` asked at the point, then programmed there). -/
def envCost : ESpec.Domain → Nat
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

/-- **An environment's choice**: the number of variables of the data, a rate exponent and the
data; from the commitment, the data point and how to decide from the opening, as computations of
the environment. -/
structure EnvChoice where
  n : Nat
  logInvRate : Nat
  data : Vector K (ZkLayout.dataLen n)
  choosePoint : Commitment → OracleComp ESpec (Vector E n × (Option Proof → OracleComp ESpec Bool))

/-- **An environment** of one opening: a computation of `ESpec` that outputs its choice. Besides a
distinguisher (`envOf`), it may run other commitments and openings, honest or Merkle-lazy, under
the same oracles. -/
abbrev Environment : Type := OracleComp ESpec EnvChoice

/-- **The environment makes at most `Q` calls on every path** (`envCost`), over its three phases
together: its choice, the choice of the point from any commitment, and the decision from any
opening. -/
def Environment.CallsAtMost (env : Environment) (Q : Nat) : Prop :=
  ∀ (commitment : Commitment) (proof : Option Proof),
    Common.QueryCostAtMost (env >>= fun c ↦ c.choosePoint commitment >>= fun pd ↦ pd.2 proof)
      envCost Q

/-- A distinguisher's choice as an environment's. -/
def ZeroKnowledgeChoice.toEnv (c : ZeroKnowledgeChoice) : EnvChoice where
  n := c.n
  logInvRate := c.logInvRate
  data := c.data
  choosePoint commitment :=
    (fun pd ↦ (pd.1, fun proof ↦ liftE (pd.2 proof))) <$> liftE (c.choosePoint commitment)

/-- **A distinguisher as an environment.** -/
def envOf (distinguisher : ZeroKnowledgeDistinguisher) : Environment :=
  ZeroKnowledgeChoice.toEnv <$> liftE distinguisher

/-- **A phase of a distinguisher, then an environment's continuation**: the phase within `B` and
what it leaves for the continuation. -/
theorem liftE_bind_cost {α β : Type} (c : Rpm.Comp α) (B : Nat) (next : α → Nat → Prop)
    (hc : c.QueryCostWithin Rpm.permutationCallCost B next) (f : α → OracleComp ESpec β)
    (hf : ∀ a r, next a r → Common.QueryCostAtMost (f a) envCost r) :
    Common.QueryCostAtMost (liftE c >>= f) envCost B := by
  induction c generalizing B with
  | pure a => exact hf a B hc
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hc
    have e : liftE (Rpm.Free.query q k) >>= f = askEnv q >>= fun r ↦ liftE (k r) >>= f := by
      simp only [liftE, Rpm.Free.interp_query, bind_assoc]
    rw [e]
    rcases q with n | x | y <;>
    · simp only [askEnv]
      rw [Common.isWeightBound_query_bind_iff]
      refine ⟨?_, fun u ↦ (ih u _ (hk u)).mono ?_⟩ <;>
        simp only [envCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- The last phase of a distinguisher, as an environment's. -/
theorem liftE_cost {α : Type} (c : Rpm.Comp α) (B : Nat)
    (hc : c.QueryCostAtMost Rpm.permutationCallCost B) :
    Common.QueryCostAtMost (liftE c) envCost B := by
  induction c generalizing B with
  | pure a => trivial
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hc
    have e : liftE (Rpm.Free.query q k) = askEnv q >>= fun r ↦ liftE (k r) := by
      simp only [liftE, Rpm.Free.interp_query]
    rw [e]
    rcases q with n | x | y <;>
    · simp only [askEnv]
      rw [Common.isWeightBound_query_bind_iff]
      refine ⟨?_, fun u ↦ (ih u _ (hk u)).mono ?_⟩ <;>
        simp only [envCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- **A distinguisher's environment makes as many calls as the distinguisher.** -/
theorem envOf_callsAtMost {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) : (envOf distinguisher).CallsAtMost Q := by
  intro commitment proof
  simp only [envOf, ZeroKnowledgeChoice.toEnv, map_eq_bind_pure_comp, bind_assoc,
    Function.comp_apply, pure_bind]
  refine liftE_bind_cost _ Q _ hD _ fun choice rest h ↦ ?_
  exact liftE_bind_cost _ rest _ (h commitment) _ fun pd left h' ↦ liftE_cost _ _ (h' proof)

/-! ## The Merkle-lazy prover -/

/-- A uniform lane, from one coin with `2^64` answers. -/
def uniformLane : Rpm.Coins UInt64 := (fun i ↦ UInt64.ofNat i.val) <$> Rpm.coin (2 ^ 64 - 1)

/-- A uniform digest, its five lanes drawn in order. -/
def uniformDigest : Rpm.Coins Digest320 := do
  let a ← uniformLane
  let b ← uniformLane
  let c ← uniformLane
  let d ← uniformLane
  let e ← uniformLane
  return #v[a, b, c, d, e]

/-- **What the Merkle-lazy game calls**, in a monad: the tree hash `H`, the permutation, the
coins, the environment's computations, the programming of `H` at a point, and the record of the
leaves of a planted tree. -/
structure LazyOps (M : Type → Type) where
  hash : Bytes → M Digest320
  perm : KeccakState → M KeccakState
  lift : {α : Type} → Rpm.Comp α → M α
  env : {α : Type} → OracleComp ESpec α → M α
  program : Bytes → Digest320 → M Unit
  note : List Bytes → M Unit

/-- The bytes of the leaves of a matrix of `2^height` rows, in order. -/
def leafContents (height : Nat) (word : Word) : List Bytes :=
  (List.range (2 ^ height)).map fun x ↦ (word x).flatMap K.toBytes

/-- A history of the prover's moves, each with its answer, the committed matrices shown. -/
abbrev History : Type := Rpm.Free.Transcript (Move Word) Move.Answer

/-- **A commitment of the Merkle-lazy prover**: the masks, the levels of the planted tree of
level `0`, and the commitment. -/
structure LazyCommitted (n : Nat) where
  masks : Vector K (2 ^ (n + 2))
  levels : Array (Array Digest320)
  commitment : Commitment

/-- The commitment that stands for none: no masks, no tree. -/
def LazyCommitted.none (n : Nat) : LazyCommitted n :=
  ⟨Vector.replicate _ 0, #[], ⟨default, 0⟩⟩

section Lazy

variable {M : Type → Type} [Monad M] (ops : LazyOps M)

/-- The levels of a planted tree of `2^height` leaves: fresh uniform leaf digests, and the nodes
above them hashed. -/
def plantLevels (height : Nat) : M (Array (Array Digest320)) := do
  let leaves ← (Array.range (2 ^ height)).mapM fun _ ↦ ops.lift (Rpm.liftCoins uniformDigest)
  let levels ← levelsH ops.hash height leaves
  pure levels.toArray

/-- **The Merkle-lazy commitment in the layout**, as `maskedCommitH` with the tree of level
`0` planted: for each masks, the leaves of the committed table are recorded, a tree is planted,
and the commitment is its root with the value of the committed table at the out-of-domain point
of the root; the next masks are taken while that point has a coordinate in `K`. -/
def lazyCommit {n : Nat} (pick : Pick n) (logInvRate : Nat) :
    List (Vector K (2 ^ (n + 2))) → M (Option (LazyCommitted n))
  | [] => pure none
  | masks :: rest => do
    if n + 2 < LeanPcs.Zk.minVariables then return none
    let some (first :: _) := ladder (n + 2) logInvRate | pure none
    let height := levelHeight (n + 2) first.whir
    ops.note (leafContents height (stackWordFast (n + 2) logInvRate (pick.committed masks).toArray))
    let levels ← plantLevels ops height
    let root := (levels.getD height #[]).getD 0 default
    let oodPoint ← oodPointWith ops.perm ⟨n + 2, logInvRate⟩ root
    let oodValue := evalWords (pick.committed masks) oodPoint
    let oodPoint ← oodPointWith ops.perm ⟨n + 2, logInvRate⟩ root
    if oodPoint.all fun x ↦ !inK x then return some ⟨masks, levels, ⟨root, oodValue⟩⟩
    lazyCommit pick logInvRate rest

/-- **The state of the Merkle-lazy run of the verifier's program against a script's moves**: the
program left, the sponge, the trees with their row widths, the planted tree of level `0` first,
its matrix unknown, the proof's bytes so far, front and back, the history of the moves with their
answers, whether an opening awaits its rows, whether the script's moves count no more, and
whether a grind found no nonce. -/
structure LazyDriver (A : Type) where
  program : VerifierProgram A
  sponge : Sponge
  trees : List (Tree × Nat)
  front : Bytes
  back : Bytes
  heard : History
  awaiting : Bool
  stopped : Bool
  failed : Bool

/-- The state from which the script's moves count no more. -/
def LazyDriver.stop {A : Type} (d : LazyDriver A) : LazyDriver A := { d with stopped := true }

/-- The state with one more move and its answer in the history. -/
def LazyDriver.hear {A : Type} (d : LazyDriver A) (q : Move Word) (r : q.Answer) :
    LazyDriver A :=
  { d with heard := d.heard ++ [⟨q, r⟩] }

/-- **The proof of a state**: the bytes so far, none if a grind found no nonce. -/
def LazyDriver.proof {A : Type} (d : LazyDriver A) : Option Bytes :=
  if d.failed then none else some (d.front ++ d.back)

/-- **The Merkle-lazy environment of a script's moves**, as `Prover.runFromH` a move at a time,
the tree of level `0` planted. A commitment builds the tree of its matrix, as the honest prover
does. A query names the opened positions, and the rows the script then sends are the opened
leaves: for the planted tree, `H` is programmed at each with the leaf's digest. The proof's bytes
and the verifier's program go on with them. Any move that is not the program's next step stops
the script's moves from counting, as does a grind that finds no nonce; from then on a sample is
answered by one and a query by `fallback` of the history. Every move joins the history with its
answer. -/
def driveLazy (fuel : Nat) (fallback : History → Nat × List Nat) {A : Type} :
    (q : Move Word) → StateT (LazyDriver A) M q.Answer
  | .send x => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .read k => do
      let sponge ← absorb ops.perm d.sponge x dsObserve
      pure ((), LazyDriver.hear
        { d with program := k x, sponge := sponge, front := d.front ++ x.toBytes } (.send x) ())
    | _, _, _ => pure ((), d.stop.hear (.send x) ())
  | .sample => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .sample k => do
      let (challenge, sponge) ← squeeze ops.perm d.sponge
      pure (challenge, LazyDriver.hear
        { d with program := k challenge, sponge := sponge } .sample challenge)
    | _, _, _ => pure ((1 : E), d.stop.hear .sample (1 : E))
  | .grind => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .grind bits k => do
      match ← findNonceBelow ops.perm bits d.sponge fuel with
      | none => pure ((), LazyDriver.hear { d with stopped := true, failed := true } .grind ())
      | some n => do
        let (_, sponge) ← absorbNonce ops.perm d.sponge n
        pure ((), LazyDriver.hear
          { d with program := k, sponge := sponge, front := d.front ++ n.toBytes } .grind ())
    | _, _, _ => pure ((), d.stop.hear .grind ())
  | .commit word => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .commit height _ row k => do
      let tree ← buildTreeH ops.hash height word
      let (low, high) := rootScalars tree.root
      let sp0 ← absorb ops.perm d.sponge low dsObserve
      let sp1 ← absorb ops.perm sp0 high dsObserve
      pure ((), LazyDriver.hear
        { d with
          program := k, sponge := sp1, trees := d.trees ++ [(tree, row)]
          front := d.front ++ (low.toBytes ++ high.toBytes) } (.commit word) ())
    | _, _, _ => pure ((), d.stop.hear (.commit word) ())
  | .query => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .query i ps _ => match d.trees[i]? with
      | none => pure (fallback d.heard, d.stop.hear .query (fallback d.heard))
      | some (tree, _) =>
        pure ((i, ps.map (· % 2 ^ tree.height)),
          LazyDriver.hear { d with awaiting := true } .query (i, ps.map (· % 2 ^ tree.height)))
    | _, _, _ => pure (fallback d.heard, d.stop.hear .query (fallback d.heard))
  | .rows opened => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, true, .query i ps k => match d.trees[i]? with
      | none => pure ((), d.stop.hear (.rows opened) ())
      | some (tree, row) => do
        let leaves := (ps.map (· % 2 ^ tree.height)).zip opened
        if i = 0 then
          leaves.forM fun (x, leaf) ↦
            ops.program (leaf.flatMap K.toBytes) ((tree.levels.getD 0 #[]).getD x default)
        let rowTree : Tree := { tree with word := fun x ↦ (leaves.lookup x).getD [] }
        pure ((), LazyDriver.hear
          { d with
            program := k opened, awaiting := false
            back := rowTree.openingBytes row ps ++ d.back } (.rows opened) ())
    | _, _, _ => pure ((), d.stop.hear (.rows opened) ())

/-- The challenges of a history, in order. -/
def challengesOf (history : History) : List E :=
  history.filterMap fun
    | ⟨.sample, challenge⟩ => some challenge
    | _ => none

/-- **The Merkle-lazy opening in the layout**, as `zkProveStopH` with the tree of level `0`
planted: none if the point does not hide the data. Otherwise the out-of-domain point and the
seed of the claim of `value` at the point of the table; then the prover's program on the table
that `pick` opens asks its moves of `driveLazy`, from the verifier's program, both ended at the
first fold challenge of level `0` in `K` (`stopScript`, `stopInK`); then the verifier runs on the
proof, and the proof is refused if a fold challenge of level `0` is in `K`. With the proof, the
history of the prover's moves. -/
def lazyProve {n : Nat} (pick : Pick n) (logInvRate : Nat) (committed : LazyCommitted n)
    (p : Vector E n) (value : E) : M (Option Proof × History) := do
  if !ZkLayout.hides p then return (none, [])
  let shape : Shape := ⟨n + 2, logInvRate⟩
  let point := ZkLayout.point p
  let some levels := ladder shape.n shape.logInvRate | pure (none, [])
  let claim : PcsClaim shape.n := ⟨point, value⟩
  let oodPoint ← oodPointWith ops.perm shape committed.commitment.root
  let seed ← claimSeedWith ops.perm shape committed.commitment claim
  let verifier :=
    verifyWhir levels shape.n point.toList value oodPoint committed.commitment.oodValue
  let table := pick.opened committed.masks oodPoint p value
  let prover := proveWhir levels shape.n table.toArray point.toList oodPoint
  let height := levelHeight shape.n ((levels.head?.map (·.whir)).getD ⟨0, 0, 0⟩)
  let planted : Tree := ⟨height, fun _ ↦ [], committed.levels⟩
  let start : LazyDriver (List E) :=
    ⟨stopInK 1 Whir.initialFold verifier, ⟨seed, [], none⟩, [(planted, shape.lanes)], [], [], [],
      false, false, false⟩
  let (_, driver) ←
    (((stopScript 1 Whir.initialFold prover).moves id
        [stackWordFast shape.n shape.logInvRate table.toArray]).interp
      (driveLazy ops grindTries fun _ ↦ (0, []))).run start
  let some proof := driver.proof | pure (none, driver.heard)
  let some folds ← verifyFoldsH ops.hash ops.perm shape committed.commitment claim proof
    | pure (none, driver.heard)
  return (if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none,
    driver.heard)

/-- **The Merkle-lazy world.** The environment's choice; if the layout is admitted, the masks,
the Merkle-lazy commitment (`lazyCommit`), the environment's point, the Merkle-lazy opening
(`lazyProve`) of the claim of the data's value there, and the environment's bit. If no commitment
is made, it is false, or, if `total`, the game goes on with the commitment that stands for none. -/
def lazyWorldWith (total : Bool) (pick : (n : Nat) → Vector K (ZkLayout.dataLen n) → Pick n)
    (env : Environment) : M Bool := do
  let choice ← ops.env env
  if ZkLayout.Valid choice.n choice.logInvRate then
    let masks ← ops.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2))))
    let made ← lazyCommit ops (pick choice.n choice.data) choice.logInvRate masks
    match if total then some (made.getD (LazyCommitted.none choice.n)) else made with
    | none => pure false
    | some committed =>
      let (p, decide) ← ops.env (choice.choosePoint committed.commitment)
      let value := ZkLayout.value choice.data p
      let (proof, _) ← lazyProve ops (pick choice.n choice.data) choice.logInvRate committed p value
      ops.env (decide proof)
  else
    pure false

end Lazy

/-! ## The game as a computation with oracles -/

/-- **The oracles of the Merkle-lazy game**: those of `ZSpec` (coins, SHAKE256-320, `π` and
`π⁻¹`), the programming of SHAKE256-320 at a point, and the record of the leaves of a planted
tree. -/
abbrev LSpec := ZSpec + (((Bytes × Digest320) →ₒ Unit) + (List Bytes →ₒ Unit))

/-- A query of the statement's model as one of `LSpec`. -/
def askL : (q : Rpm.Query) → OracleComp LSpec q.Answer
  | .coin n => liftM (LSpec.query (.inl (.inl n)))
  | .permutation (.forward x) => liftM (LSpec.query (.inl (.inr (.inr (.forward x)))))
  | .permutation (.inverse y) => liftM (LSpec.query (.inl (.inr (.inr (.inverse y)))))

/-- **An environment's query among the game's**: a query of `ZSpec` as itself; a reprogramming
as `H` asked at the point, then programmed there. -/
def askE : (t : ESpec.Domain) → OracleComp LSpec (ESpec.Range t)
  | .inl t => liftM (LSpec.query (.inl t))
  | .inr (data, digest) =>
    liftM (LSpec.query (.inl (.inr (.inl data)))) >>= fun _ ↦
      liftM (LSpec.query (.inr (.inl (data, digest))))

/-- **An environment's computation as one of the game.** -/
def embedE {α : Type} (x : OracleComp ESpec α) : OracleComp LSpec α := simulateQ askE x

/-- The calls of the Merkle-lazy game as queries of `LSpec`. -/
def lazyOps : LazyOps (OracleComp LSpec) where
  hash data := liftM (LSpec.query (.inl (.inr (.inl data))))
  perm x := liftM (LSpec.query (.inl (.inr (.inr (.forward x)))))
  lift c := c.interp askL
  env x := embedE x
  program data digest := liftM (LSpec.query (.inr (.inl (data, digest))))
  note leaves := liftM (LSpec.query (.inr (.inr leaves)))

@[simp] theorem lazyOps_env {α : Type} (x : OracleComp ESpec α) : lazyOps.env x = embedE x := rfl

theorem embedE_pure {α : Type} (a : α) : embedE (pure a : OracleComp ESpec α) = pure a := by
  simp [embedE]

theorem embedE_bind {α β : Type} (x : OracleComp ESpec α) (f : α → OracleComp ESpec β) :
    embedE (x >>= f) = embedE x >>= fun a ↦ embedE (f a) := by
  simp [embedE]

theorem embedE_map {α β : Type} (f : α → β) (x : OracleComp ESpec α) :
    embedE (f <$> x) = f <$> embedE x := by
  simp [embedE]

/-- **A computation of the statement's model, as an environment's, is the game's lift of it.** -/
theorem embedE_liftE {α : Type} (c : Rpm.Comp α) : embedE (liftE c) = lazyOps.lift c := by
  induction c with
  | pure a => exact embedE_pure a
  | query q k ih =>
    show embedE (askEnv q >>= fun r ↦ liftE (k r)) = askL q >>= fun r ↦ lazyOps.lift (k r)
    rw [embedE_bind]
    refine congrArg₂ (· >>= ·) ?_ (funext ih)
    rcases q with n | x | y <;> simp [embedE, askEnv, askE, askL]

/-- **A distinguisher's environment in the game** is its lift, its choice read as an
environment's. -/
theorem embedE_envOf (distinguisher : ZeroKnowledgeDistinguisher) :
    embedE (envOf distinguisher) = ZeroKnowledgeChoice.toEnv <$> lazyOps.lift distinguisher := by
  rw [envOf, embedE_map, embedE_liftE]

/-- A distinguisher's choice of the point, as an environment's, in the game. -/
theorem embedE_toEnv_choosePoint (c : ZeroKnowledgeChoice) (commitment : Commitment) :
    embedE (c.toEnv.choosePoint commitment) =
      (fun pd ↦ (pd.1, fun proof ↦ liftE (pd.2 proof))) <$>
        lazyOps.lift (c.choosePoint commitment) := by
  simp only [ZeroKnowledgeChoice.toEnv, embedE_map, embedE_liftE]

/-- **A property of the game's computations holds of every environment's**, if it holds of a
returned value and of an environment's query (`askE`) and is kept by sequencing. -/
theorem embedE_induction {P : ∀ {α : Type}, OracleComp LSpec α → Prop}
    (hpure : ∀ {α : Type} (a : α), P (pure a : OracleComp LSpec α))
    (hbind : ∀ {α β : Type} {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}, P x →
      (∀ a, P (f a)) → P (x >>= f))
    (hask : ∀ t, P (askE t)) {α : Type} (x : OracleComp ESpec α) : P (embedE x) := by
  induction x using OracleComp.inductionOn with
  | pure a => rw [embedE_pure]; exact hpure a
  | query_bind t k ih =>
    rw [embedE_bind]
    have hq : embedE (liftM (ESpec.query t) : OracleComp ESpec (ESpec.Range t)) = askE t := by
      simp [embedE]
    rw [hq]
    exact hbind (hask t) ih

/-- **An environment's phase, then a continuation, in the game's costs.** For a cost `w` of the
game's queries under which an environment's query costs at most `envCost`: if the phase `x`
followed by any of the environment's continuations `G i` costs at most `B`, and in the game the
continuation `f` costs at most `E` more than the `G i` do, then `x` in the game, then `f`, cost at
most `B + E`. -/
theorem embedE_bind_cost {α β γ ι : Type} (w : LSpec.Domain → Nat)
    (hw : ∀ t, Common.QueryCostAtMost (askE t) w (envCost t)) (x : OracleComp ESpec α)
    (G : ι → α → OracleComp ESpec γ) (f : α → OracleComp LSpec β) (B E : Nat) (i₀ : ι)
    (hx : ∀ i, Common.QueryCostAtMost (x >>= G i) envCost B)
    (hf : ∀ a r, (∀ i, Common.QueryCostAtMost (G i a) envCost r) →
      Common.QueryCostAtMost (f a) w (r + E)) :
    Common.QueryCostAtMost (embedE x >>= f) w (B + E) := by
  induction x using OracleComp.inductionOn generalizing B with
  | pure a =>
    rw [embedE_pure, pure_bind]
    exact hf a B fun i ↦ by simpa using hx i
  | query_bind t k ih =>
    have hx' : ∀ i, envCost t ≤ B ∧ ∀ u, Common.QueryCostAtMost (k u >>= G i) envCost
        (B - envCost t) := fun i ↦ by
      have := hx i
      rwa [bind_assoc, Common.isWeightBound_query_bind_iff] at this
    rw [embedE_bind, bind_assoc]
    have hq : embedE (liftM (ESpec.query t) : OracleComp ESpec (ESpec.Range t)) = askE t := by
      simp [embedE]
    rw [hq]
    refine ((hw t).bind (b := B - envCost t + E) fun u ↦
      ih u (B - envCost t) fun i ↦ (hx' i).2 u).mono ?_
    have := (hx' i₀).1
    omega

/-- **An environment's computation in the game's costs**: at most its `envCost`. -/
theorem embedE_cost {α : Type} (w : LSpec.Domain → Nat)
    (hw : ∀ t, Common.QueryCostAtMost (askE t) w (envCost t)) (x : OracleComp ESpec α) (B : Nat)
    (hx : Common.QueryCostAtMost x envCost B) : Common.QueryCostAtMost (embedE x) w B := by
  have h := embedE_bind_cost w hw x (fun (_ : Unit) a ↦ (pure a : OracleComp ESpec α)) pure B 0
    () (fun _ ↦ by rwa [bind_pure]) fun _ _ _ ↦ Common.isWeightBound_pure _ _ _
  rwa [bind_pure, Nat.add_zero] at h

/-- **The Merkle-lazy game** as a computation with the oracles `LSpec`. -/
def lazyGame (total : Bool) (pick : (n : Nat) → Vector K (ZkLayout.dataLen n) → Pick n)
    (env : Environment) : OracleComp LSpec Bool :=
  lazyWorldWith lazyOps total pick env

/-! ## The random-oracle run -/

/-- The state of the indifferentiability simulator, on bytes. -/
abbrev RomSim : Type := Common.SimState Common.DigestBytes320 Common.KRest320 Common.KCap

/-- The cache of the two random oracles `H` and `F`, on bytes. -/
abbrev RomCache : Type := HFS.QueryCache

/-- **How the two random oracles are held**: the answers to coins, `H` and `F`, the programming of
`H` at the bytes of a point, and the record of a planted tree's leaves. -/
structure RomBase (B : Type → Type) where
  oracle : QueryImpl HFSpec B
  program : Bytes → Common.DigestBytes320 → B Unit
  note : List Bytes → B Unit

/-- **The Merkle-lazy game's oracles in the two-oracle random-oracle model.** A query of `ZSpec` is
read on bytes (`toRSpec`) and answered as in `romWorld`: a coin and SHAKE256-320 by the base, `π`
and `π⁻¹` by the indifferentiability simulator over the base. The two other calls go to the
base, which programs `H` at the input of the hash for the point (`hKey`). -/
noncomputable def lazyImpl {B : Type → Type} [Monad B] (base : RomBase B) :
    QueryImpl LSpec (StateT RomSim B)
  | .inl t => StateT.mk fun σ ↦
      simulateQ base.oracle
        ((simulateQ (Common.advImpl2 Common.padding320) (toRSpec t)).run σ)
  | .inr (.inl (data, digest)) => StateT.lift (base.program data (digest320Equiv digest))
  | .inr (.inr leaves) => StateT.lift (base.note leaves)

/-- **The two random oracles, lazily sampled**: a programmed point is written in the cache of `H`
at its input of the hash (`hKey`), over what it held, and nothing is recorded. -/
noncomputable def plainBase : RomBase (StateT RomCache ProbComp) where
  oracle := HFS.romImpl
  program data digest := modify fun cache ↦ cache.cacheQuery (.inl (hKey data)) digest
  note _ := pure ()

/-- A run in the two-oracle random-oracle model from the simulator's first state and no answer. -/
noncomputable def runRom {α : Type} (x : StateT RomSim (StateT RomCache ProbComp) α) :
    ProbComp α :=
  (x.run' (Common.SimState.init Common.KState320.zero)).run' ∅

/-- **The Merkle-lazy world in the two-oracle random-oracle model.** -/
noncomputable def lazyWorld (total : Bool) (pick : (n : Nat) → Vector K (ZkLayout.dataLen n) → Pick n)
    (env : Environment) : ProbComp Bool :=
  runRom (simulateQ (lazyImpl plainBase) (lazyGame total pick env))

/-- **The real world with an environment, the tree hash a call**: the environment's choice; on an
admitted layout the masks, the honest commitment in the layout with SHAKE256-320 a call of `H`
(`maskedCommitH`), the environment's point, the honest opening stopped at the first fold
challenge of level `0` in `K` (`zkProveStopH`), and the environment's bit. -/
def realGameE (env : Environment) : OracleComp LSpec Bool := do
  let choice ← lazyOps.env env
  if ZkLayout.Valid choice.n choice.logInvRate then
    let masks ← lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2))))
    match ← maskedCommitH lazyOps.hash lazyOps.perm choice.logInvRate choice.data masks with
    | none => pure false
    | some committed =>
      let (p, decide) ← lazyOps.env (choice.choosePoint committed.commitment)
      lazyOps.env (decide (← zkProveStopH lazyOps.hash lazyOps.perm committed p grindTries))
  else
    pure false

/-- **Hybrid `H1` with an environment**: `realGameE` in the two-oracle random-oracle model. At a
distinguisher's environment it is `romWorld` (`romWorld_eq_romWorldE`). -/
noncomputable def romWorldE (env : Environment) : ProbComp Bool :=
  runRom (simulateQ (lazyImpl plainBase) (realGameE env))

/-! ## The error terms -/

/-- **The error left to the bad histories** of the Merkle-lazy step: the challenges that are not
good, the leaves whose lane the out-of-domain point vanishes on, a proof of work that finds no
nonce, and the freshness of the oracles' answers, for a leaf of a planted tree to stop being
hidden. -/
def leafBadError (Q : Nat) : Rat :=
  ZkLayout.goodError + ZkLayout.leafError +
    (((Q : Rat) + 2 ^ 34) / 2 ^ 191 + ((Q : Rat) + 2 ^ 36) / 2 ^ 309 + 1 / 2 ^ 200)

/-- The error of `M1`: each call of `H` meets a planted leaf that is not opened with probability
at most `2^-1088` for each leaf, for good challenges, and the challenges are good but rarely. -/
def m1Error (Q : Nat) : Rat := leafBadError Q + ((Q : Rat) + 2 ^ 82) / 2 ^ 1000

/-- The error of `M2`: two rows of a table with uniform masks, or of two such tables, agree on
their first `17` words with probability `2^-1088`. -/
def m2Error : Rat := 1 / 2 ^ 200

/-- **The error of the Merkle-lazy step**: `H` asked at the bytes of a planted leaf that is not
opened, two equal leaves, and the challenges for which a leaf is not hidden. -/
def lazyError (Q : Nat) : Rat := m1Error Q + m2Error

/-- **The error of the tables' step**: a duplex input of the opening asked before the opening,
the first of which holds the first round message, uniform given the commitment; then, every
challenge fresh, the challenges for which the opening does not hide the data. -/
def wordsError (Q : Nat) : Rat :=
  ZkLayout.goodError + (((Q : Rat) + 2 ^ 34) / 2 ^ 191 + ((Q : Rat) + 2 ^ 36) / 2 ^ 309 + 1 / 2 ^ 200)

theorem leafBadError_nonneg (Q : Nat) : 0 ≤ leafBadError Q :=
  add_nonneg (add_nonneg ZkLayout.goodError_nonneg ZkLayout.leafError_nonneg) (by positivity)

theorem m1Error_nonneg (Q : Nat) : 0 ≤ m1Error Q :=
  add_nonneg (leafBadError_nonneg Q) (by positivity)

theorem lazyError_nonneg (Q : Nat) : 0 ≤ lazyError Q :=
  add_nonneg (m1Error_nonneg Q) (by unfold m2Error; positivity)

theorem wordsError_nonneg (Q : Nat) : 0 ≤ wordsError Q :=
  add_nonneg ZkLayout.goodError_nonneg (by positivity)

/-- **The error of the refusals' step**: every commitment refused, each by an out-of-domain
point, a fresh hash of its root, with a coordinate in `K`. The first attempt is refused with
probability at most `32 / 2^128` plus the freshness of its root and of the point's inputs, and
the second, from any state the first leaves, with at most as much: the probability of both is
the product. -/
def refuseError (Q : Nat) : Rat := ((Q : Rat) + 2 ^ 41) / 2 ^ 200

/-! ## The steps

Each step is stated for every environment of at most `Q` calls (`Environment.CallsAtMost`); a
distinguisher's (`envOf`) is one. -/

/-- **`H1` and the Merkle-lazy world on the honest table** output `true` with probabilities
within `lazyError Q`, both ways, for every environment of at most `Q` calls. -/
def RomCloseLazy : Prop :=
  ∀ (env : Environment) (Q : Nat), env.CallsAtMost Q →
    Pr{let b ← romWorldE env}[b = true] ≤
        Pr{let b ← lazyWorld false realPick env}[b = true] + ENNReal.ofReal (lazyError Q) ∧
      Pr{let b ← lazyWorld false realPick env}[b = true] ≤
        Pr{let b ← romWorldE env}[b = true] + ENNReal.ofReal (lazyError Q)

/-- **The Merkle-lazy worlds on the honest table and on the simulator's** output `true` with
probabilities within `wordsError Q`, both ways, for every environment of at most `Q` calls. -/
def LazyCloseFake : Prop :=
  ∀ (env : Environment) (Q : Nat), env.CallsAtMost Q →
    Pr{let b ← lazyWorld false realPick env}[b = true] ≤
        Pr{let b ← lazyWorld false (fun n _ ↦ fakePick n) env}[b = true] +
          ENNReal.ofReal (wordsError Q) ∧
      Pr{let b ← lazyWorld false (fun n _ ↦ fakePick n) env}[b = true] ≤
        Pr{let b ← lazyWorld false realPick env}[b = true] + ENNReal.ofReal (wordsError Q)

/-- **The Merkle-lazy world on the simulator's table, false or going on when no commitment is
made**, outputs `true` with probabilities within `refuseError Q`, both ways, for every
environment of at most `Q` calls. -/
def RefuseClose : Prop :=
  ∀ (env : Environment) (Q : Nat), env.CallsAtMost Q →
    Pr{let b ← lazyWorld false (fun n _ ↦ fakePick n) env}[b = true] ≤
        Pr{let b ← lazyWorld true (fun n _ ↦ fakePick n) env}[b = true] +
          ENNReal.ofReal (refuseError Q) ∧
      Pr{let b ← lazyWorld true (fun n _ ↦ fakePick n) env}[b = true] ≤
        Pr{let b ← lazyWorld false (fun n _ ↦ fakePick n) env}[b = true] +
          ENNReal.ofReal (refuseError Q)

end LeanPcs.Zk.Masked

end
