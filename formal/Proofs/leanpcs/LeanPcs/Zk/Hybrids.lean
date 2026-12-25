module

public import LeanPcs.Zk.Transfer
public import LeanPcs.Zk.Stop.Defs
public import LeanPcs.Zk.Moves
public import LeanPcs.Common.Interactive

/-!
# The hybrids of leanPCS's zero knowledge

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
* **The steps** (`RomCloseLazy`, `LazyCloseFake`, `RefuseClose`) and their errors.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.WhirProver (Script findNonceBelow stackWordFast grindTries)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The table the prover holds -/

/-- The value of the multilinear extension of a table of words at a point. -/
def evalWords {m : Nat} (words : Vector K (2 ^ m)) (point : List E) : E :=
  multilinearEval (words.toList.map ofK) point

/-- The sum of two tables of words, word by word. -/
def addWords {m : Nat} (a b : Vector K m) : Vector K m := Vector.zipWith (· + ·) a b

/-- **The table the prover holds**, from the masks of a commitment: the table it commits, and
the table it opens from the out-of-domain point, the data point and the claimed value. -/
structure Pick (n : Nat) where
  committed : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))
  opened : Vector K (2 ^ (n + 2)) → List E → Vector E n → E → Vector K (2 ^ (n + 2))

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
distinguisher's computations and the coins, the programming of `H` at a point, and the record of
the leaves of a planted tree. -/
structure LazyOps (M : Type → Type) where
  hash : Bytes → M Digest320
  perm : KeccakState → M KeccakState
  lift : {α : Type} → Rpm.Comp α → M α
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

/-- The challenges of a history, in order. -/
def challengesOf (history : History) : List E :=
  history.filterMap fun
    | ⟨.sample, challenge⟩ => some challenge
    | _ => none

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

/-- The calls of the Merkle-lazy game as queries of `LSpec`. -/
def lazyOps : LazyOps (OracleComp LSpec) where
  hash data := liftM (LSpec.query (.inl (.inr (.inl data))))
  perm x := liftM (LSpec.query (.inl (.inr (.inr (.forward x)))))
  lift c := c.interp askL
  program data digest := liftM (LSpec.query (.inr (.inl (data, digest))))
  note leaves := liftM (LSpec.query (.inr (.inr leaves)))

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

/-! ## The error terms -/

/-- The error of `M2`: two rows of a table with uniform masks, or of two such tables, agree on
their first `17` words with probability `2^-1088`. -/
def m2Error : Rat := 1 / 2 ^ 200

/-- **The error of the refusals' step**: every commitment refused, each by an out-of-domain
point, a fresh hash of its root, with a coordinate in `K`. The first attempt is refused with
probability at most `32 / 2^128` plus the freshness of its root and of the point's inputs, and
the second, from any state the first leaves, with at most as much: the probability of both is
the product. -/
def refuseError (Q : Nat) : Rat := ((Q : Rat) + 2 ^ 41) / 2 ^ 200

/-! ## The steps -/

end LeanPcs.Zk

end
