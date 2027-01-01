module

public import Spec.Schemes.LeanPcsVerifier
public import Spec.Prover.Run
public import Spec.Prover.Whir

/-!
# The honest prover of leanPCS

leanPCS commits to `2^n` words of `K` and opens their multilinear extension at one point of `E^n`. Its verifier is
upstream's (`Spec/Schemes/LeanPcsVerifier.lean`, namespace `LeanPcs`), at the rate `1/2`. This file defines the
honest commitment `commit` and the honest opening `prove` over a permutation `π` in any monad, SHAKE256-320 the sponge
over `π`, transcribed from leanVM's `crates/lean_pcs/src/prover.rs` (`commit`, `open`). Both are deterministic. The
zero-knowledge layout is the one of `crates/pcs_claim/src/mask.rs` (`embed`, `embed_point`).

* **The commitment** is the root of the tree of SHAKE256-320 over the level-`0` word of the words (`stackWordFast`),
  every lane committed.
* **The opening.** `prove` runs the prover's program beside the verifier's program, with the same steps: the honest
  prover of the WHIR levels (`levelsA`), with a grind before each fold challenge, from the weight table of the claim.
  Its only search is the proof-of-work nonce search of each grind, bounded by `LeanVM.Prover.grindTries`.
* **The zero-knowledge layout** (`Zk`, `Prover.Zk.commit`, `Prover.Zk.prove`): the commitment to data inside a table
  whose other words are the prover's coins, and the opening of a claim on the data, with the cases in which the
  prover gives no opening.
-/

@[expose] public section

namespace Spec.LeanPcs

open LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

export _root_.LeanPcs (minVariables maxVariables securityBits initialReduction subsequentFold levelsFrom Level
  Digest320 digestOfBytes digestBytes shakePadBlock shakeAbsorbWith shake256_320With hashLeafWith hashPairWith
  LeanPcsState takeDigestBack takeRoot beside pairUp climbLevels openWith run foldRounds version Commitment elementBytes
  elementOfBytes ValidSize ladder verifyWhir Claim claimSeedWith verifyReadWith verifyBytesWith)

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-! ## The public shape -/

/-- The public shape of a commitment: `2^n` words. -/
structure Shape where
  /-- `n`, the number of variables of `f`. -/
  n : Nat
  deriving DecidableEq, Repr

/-- `2^(ℓ_0)`, the number of lanes of level `0`. -/
def Shape.lanes (_ : Shape) : Nat := _root_.LeanPcs.lanes

/-- **A valid shape**: a valid size, `16 ≤ n ≤ 32`. -/
def Shape.Valid (shape : Shape) : Prop := ValidSize shape.n

instance {shape : Shape} : Decidable shape.Valid := inferInstanceAs (Decidable (ValidSize _))

/-! ## The hash -/

/-- **A root as the two scalars it travels in**: its first three words, then its last two and a
zero word. -/
def rootScalars (root : Digest320) : E × E :=
  (E.ofLimbs (K.ofLane root[0]) (K.ofLane root[1]) (K.ofLane root[2]),
    E.ofLimbs (K.ofLane root[3]) (K.ofLane root[4]) 0)

/-- SHAKE256's state after the last block of `data`: its first bytes are SHAKE256's output. -/
def shakeStateWith (data : Bytes) : M KeccakState :=
  shakeAbsorbWith π (data.length / rate) (Vector.replicate 25 0) data

/-- SHAKE256-320's digest of a sponge's state: its first five lanes. -/
abbrev digest320Of (state : KeccakState) : Digest320 :=
  #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3, Keccak.lane state 4]

/-- SHAKE256-320 is the digest of SHAKE256's state. -/
theorem shake256_320With_eq (data : Bytes) :
    shake256_320With π data = (do let state ← shakeStateWith π data; pure (digest320Of state)) :=
  rfl

/-! ## The claim and its bytes -/

/-- **A claim** on `2^n` committed words: their multilinear extension takes `value` at `point`. The
commitment is given separately. -/
structure PcsClaim (n : Nat) where
  point : Vector E n
  value : E

/-- **The bytes of a claim** on `commitment`: upstream's (`Claim.encode`), `66 + 24 n` bytes. -/
def claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) : Bytes :=
  (⟨commitment, claim.point.toList, claim.value⟩ : Claim).encode

namespace Prover

open LeanVM.Prover

/-! ## The levels -/

/-- `k` rounds of the sumcheck on the product of the weight `w` and the folded polynomial `p`, as
the stock `foldRoundsA`, with a grind of `bits` bits before the challenge of each round; the tables
left. -/
def groundFoldRounds (bits : Nat) : Nat → Array E → Array E → Script (Array E × Array E)
  | 0, w, p => return (w, p)
  | k + 1, w, p => do
    Script.sendList (wire none (prodRound (w, p)))
    Script.grindBits bits
    let alpha ← Script.sampleE
    let (w, p) := prodFold (w, p) alpha
    groundFoldRounds bits k w p

/-- **The WHIR levels** from a level whose weight and folded polynomial are the tables `w` and
`p`, `mu` the variables before its folds: its fold rounds, with a grind before each fold challenge
(`groundFoldRounds`); then on the final level the folded polynomial, a grind, the queries and the
tail sumcheck; on another the next level's commitment to the folded polynomial, the out-of-domain
point and value, a grind, the queries and `λ`, the openings, and the claims glued into the weight. -/
def levelsA : Nat → List Level → Array E → Array E → Script Unit
  | _, [], _, _ => return ()
  | mu, ⟨level, foldGrindingBits⟩ :: rest, w, p => do
    let (w, p) ← groundFoldRounds foldGrindingBits level.fold w p
    let mu := mu - level.fold
    let depth := mu + level.logInvRate
    match rest with
    | [] => do
      Script.sendList p.toList
      Script.grindBits LeanVM.Parameters.Whir.queryGrindingBits
      let _ ← Script.follow (sampleQueries depth level.queries)
      let _ ← Script.queryS
      (foldRoundsA mu w p).bind fun _ ↦ .ret ()
    | ⟨next, _⟩ :: _ => do
      Script.commitS (levelWordFast (mu - next.fold) next.fold next.logInvRate p)
      let z ← Script.sampleN mu
      let e := eqTable z
      Script.sendE (dotA p e)
      Script.grindBits LeanVM.Parameters.Whir.queryGrindingBits
      let queries ← Script.follow (sampleQueries depth level.queries)
      let lam ← Script.sampleE
      let _ ← Script.queryS
      levelsA mu rest (glueTablesA lam w [e, queryTableA mu queries (powers lam queries.length)])
        p

/-- **The prover's program of the opening** (`verifyWhir`) on `levels` of the claim at `point` on
the `2^n` words: the levels from the table of the words and the weight table `eq(point, ·)`. -/
def proveWhir (levels : List Level) (n : Nat) (words : Array K) (point : List E) : Script Unit :=
  levelsA n levels (basisTableA n [1] [.ood point 0]) (stackTableA n words)

/-! ## The Merkle tree -/

/-- A committed matrix with its Merkle tree of SHAKE256-320: the height, the rows, and the levels
of the tree, the `2^height` leaf digests first and the root, alone, last. -/
structure Tree where
  height : Nat
  word : Word
  levels : Array (Array Digest320)

/-- The root of a tree. -/
def Tree.root (t : Tree) : Digest320 := (t.levels.getD t.height #[]).getD 0 default

/-- The bytes of the pruned opening of a tree at `positions` (`openWith`), which the verifier reads
from the back: its tokens, the last read first. In the order they are read, the tokens are the
words of the leaf at each distinct position, ascending; then, a level at a time from the leaves
up, the sibling of each node the paths climb through that no other path gives. -/
def Tree.openingBytes (t : Tree) (positions : List Nat) : Bytes :=
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let rows := distinct.map fun q ↦ (t.word (q % 2 ^ t.height)).flatMap K.toBytes
  let siblings := (List.range t.height).foldl (fun (acc : List Bytes × List Nat) l ↦
      let nodes := acc.2
      (acc.1 ++ (nodes.filter fun i ↦ sibling i ∉ nodes).map fun i ↦
          digestBytes ((t.levels.getD l #[]).getD (sibling i) default),
        (nodes.map (· / 2)).eraseDups))
    ([], distinct)
  (rows ++ siblings.1).reverse.flatten

/-! ## The run -/

/-- The levels of a tree from a level of `2^k` nodes up to the root: parent `j` hashes nodes `2j`
and `2j + 1` (`hashPairWith`). -/
def levelsM : Nat → Array Digest320 → M (List (Array Digest320))
  | 0, level => pure [level]
  | k + 1, level => do
    let parents ← (Array.range (2 ^ k)).mapM fun j ↦
      hashPairWith π (level.getD (2 * j) default) (level.getD (2 * j + 1) default)
    let rest ← levelsM k parents
    pure (level :: rest)

/-- The Merkle tree of the `2^height` rows of a matrix, each leaf the hash of its row
(`hashLeafWith`). -/
def buildTreeM (height : Nat) (word : Word) : M Tree := do
  let leaves ← (Array.range (2 ^ height)).mapM fun x ↦ hashLeafWith π (word x)
  let levels ← levelsM π height leaves
  pure ⟨height, word, levels.toArray⟩

/-- **The prover's program `S` against the verifier's program `P`**, from the sponge `sp` and the trees
`cs` committed so far: the bytes the proof holds from there on, what the verifier reads from the
front, then the openings, the later ones first. A scalar is absorbed and sent at each `read`, a
challenge squeezed at each `sample`; a `grind` takes the smallest nonce below
`LeanVM.Prover.grindTries` that passes (none if none does); a `commit` builds the matrix's tree of
SHAKE256-320 and sends its root as its two scalars (`rootScalars`); a `query` gives the script the
rows at the positions and puts their pruned opening (`Tree.openingBytes`) after the rest of the
proof. Where the script's move is not the program's, the run sends `0`, commits the empty matrix and
gives the script nothing more; a script that follows the program never meets it. -/
def runFrom {A B : Type} :
    VerifierProgram A → Option (Script B) → Sponge → List Tree → M (Option Bytes)
  | .ret _, _, _, _ => pure (some [])
  | .fail, _, _, _ => pure (some [])
  | .read k, S, sp, cs => do
    let sp' ← absorb π sp (Script.msgOf S) dsObserve
    let rest ← runFrom (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (rest.map ((Script.msgOf S).toBytes ++ ·))
  | .sample k, S, sp, cs => do
    let (challenge, sponge) ← squeeze π sp
    runFrom (k challenge) (Script.afterSample challenge S) sponge cs
  | .grind bits k, S, sp, cs => do
    match ← findNonceM π bits sp with
    | none => pure none
    | some n => do
      let (_, sponge) ← absorbNonce π sp n
      let rest ← runFrom k (Script.afterGrind S) sponge cs
      pure (rest.map (n.toBytes ++ ·))
  | .commit ht _ k, S, sp, cs => do
    let tree ← buildTreeM π ht (Script.wordOf S)
    let (low, high) := rootScalars tree.root
    let sp0 ← absorb π sp low dsObserve
    let sp1 ← absorb π sp0 high dsObserve
    let rest ← runFrom k (Script.afterCommit S) sp1 (cs ++ [tree])
    pure (rest.map (low.toBytes ++ high.toBytes ++ ·))
  | .query i ps k, S, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some tree => do
      let rows := ps.map fun x ↦ tree.word (x % 2 ^ tree.height)
      let rest ← runFrom (k rows) (Script.afterQuery rows S) sp cs
      pure (rest.map (· ++ tree.openingBytes ps))

/-! ## `commit` and `prove` -/

/-- **The honest prover's state** from `commit` to `prove` on `2^n` words. -/
structure Committed (shape : Shape) where
  words : Vector K (2 ^ shape.n)
  commitment : Commitment
  tree : Tree

/-- **The claim at `point`** on the committed words: the value of their multilinear extension. -/
def Committed.claimAt {shape : Shape} (committed : Committed shape) (point : Vector E shape.n) :
    PcsClaim shape.n :=
  ⟨point, multilinearEval (committed.words.toList.map ofK) point.toList⟩

/-- **The honest commitment** over `π` to the words. It builds the tree of the level-`0` word
of the words (`stackWordFast`), and the commitment is its root. It is none if the shape has no
levels. -/
def commit (shape : Shape) (words : Vector K (2 ^ shape.n)) : M (Option (Committed shape)) := do
  let some (first :: _) := ladder shape.n | pure none
  let tree ← buildTreeM π (levelHeight shape.n first.whir)
    (stackWordFast shape.n LeanPcs.logInvRate shape.lanes words.toArray)
  return some ⟨words, ⟨tree.root⟩, tree⟩

/-- **The honest opening** over `π` of the claim at `point` (`Committed.claimAt`), with at most
`LeanVM.Prover.grindTries` nonce candidates per grind. It runs the prover's program (`proveWhir`)
beside the verifier's program (`verifyWhir`), from `claimSeedWith`, the tree of level `0` as
commitment `0`. It is none if the shape has no levels or if a grind finds no nonce below
`LeanVM.Prover.grindTries`. -/
def prove {shape : Shape} (committed : Committed shape) (point : Vector E shape.n) :
    M (Option Proof) := do
  let some levels := ladder shape.n | pure none
  let claim := committed.claimAt point
  let seed ← claimSeedWith π ⟨committed.commitment, point.toList, claim.value⟩
  let verifier := verifyWhir levels shape.n point.toList claim.value
  let prover := proveWhir levels shape.n committed.words.toArray point.toList
  Spec.LeanPcs.Prover.runFrom π verifier (some prover) ⟨seed, [], none⟩ [committed.tree]

end Prover

/-! ## The zero-knowledge layout

Data of `2^n` words is committed inside a table of `2^(n+2)` words, `64` lanes of `2^(n-4)` cells, whose other words
are uniform in `K`. The data lies in the lanes of even index, in the half of their cells whose top bit is one. A claim
on the data at a point `p` is the claim on the table at `Zk.point p`, and its opening is an ordinary opening.

Such an opening hides the data beyond the claim's value if `p` hides it (`Zk.hides`) and no fold challenge of level
`0` lies in `K`. The honest prover gives no opening when a fold challenge does or `p` does not hide the data
(`Prover.Zk.prove`). -/

/-- Whether `x` lies in `K`. -/
def inK (x : E) : Bool := decide (x.c1 = 0 ∧ x.c2 = 0)

namespace Zk

/-- The smallest number of variables of a table in the layout. -/
def minVariables : Nat := 18

/-- **Where a table of `2^(n+2)` words holds the data**: at index `i`, cell `x` of lane `s`, the
word `x - 2^(n-5) + 2^(n-5) (s / 2)` of the data if `s` is even and `x ≥ 2^(n-5)`, and none
otherwise. -/
def dataWord (n i : Nat) : Option Nat :=
  let half := 2 ^ (n - 5)
  let x := i % (2 * half)
  let s := i / (2 * half)
  if s % 2 = 0 ∧ half ≤ x then some (x - half + half * (s / 2)) else none

/-- **The table of data and masks**: the data where the layout holds it (`dataWord`), and the
words of `masks` elsewhere. -/
def table {n : Nat} (data : Vector K (2 ^ n)) (masks : Vector K (2 ^ (n + 2))) :
    Vector K (2 ^ (n + 2)) :=
  Vector.ofFn fun i ↦ match dataWord n i.val with
    | some j => data.toArray.getD j 0
    | none => masks[i]

/-- **The point of the table at which it takes the value of the data at `p`**: `p` with the
coordinate `1` at the top cell bit and the coordinate `0` at the first lane bit, before its last
five coordinates. -/
def point {n : Nat} (p : Vector E n) : Vector E (n + 2) :=
  Vector.ofFn fun i ↦
    if i.val < n - 5 then p.toArray.getD i.val 0
    else if i.val = n - 5 then 1
    else if i.val = n - 4 then 0
    else p.toArray.getD (i.val - 2) 0

/-- **A point hides the data**: two of its cell coordinates, all but its last five, are outside
`K`. -/
def hides {n : Nat} (p : Vector E n) : Bool :=
  decide (2 ≤ ((p.toList.take (n - 5)).filter fun x ↦ !inK x).length)

end Zk

/-- **The fold challenges of level `0`** of an opening proof of `claim`, over `π`: the first fold rounds of the
verifier's program (`foldRounds`), from `claimSeedWith`. None if the size has no levels or if the rounds reject. -/
def Prover.Zk.firstFolds (claim : Claim) (proof : Proof) : M (Option (List E)) :=
  match ladder claim.point.length with
  | some (⟨level, bits⟩ :: _) => do
    let seed ← claimSeedWith π claim
    pure ((← run π (foldRounds bits level.fold claim.value) ⟨⟨seed, [], none⟩, proof, [], {}⟩).map (·.1.1))
  | _ => pure none

/-- **The honest commitment to data in the zero-knowledge layout**, over `π`, with the prover's coins `masks`, a table
of uniform words: the commitment to the table of the data and the masks (`Zk.table`). It is none if the table has
fewer than `2^Zk.minVariables` words or if the shape has no levels. -/
def Prover.Zk.commit {n : Nat} (data : Vector K (2 ^ n)) (masks : Vector K (2 ^ (n + 2))) :
    M (Option (Committed ⟨n + 2⟩)) := do
  if n + 2 < Spec.LeanPcs.Zk.minVariables then return none
  Spec.LeanPcs.Prover.commit π ⟨n + 2⟩ (Spec.LeanPcs.Zk.table data masks)

/-- **Whether an opening proof of `claim` is good**, over `π`: none if the verifier rejects it (`verifyReadWith`) or if
`Zk.firstFolds` gives none, else whether no fold challenge of level `0` lies in `K`. -/
def Prover.Zk.goodOpening (claim : Claim) (proof : Proof) : M (Option Bool) := do
  let some _ ← verifyReadWith π claim proof | pure none
  let some folds ← Zk.firstFolds π claim proof | pure none
  return some (folds.all fun x ↦ !inK x)

/-- **The honest opening of data in the zero-knowledge layout**, over `π`, at the point `p` of the data: the opening
of the table at `Zk.point p` (`prove`). It is none if `p` does not hide the data (`Zk.hides`), if `prove` gives none,
or if the opening is not good (`Zk.goodOpening`). -/
def Prover.Zk.prove {n : Nat} (committed : Committed ⟨n + 2⟩) (p : Vector E n) : M (Option Proof) := do
  if !Spec.LeanPcs.Zk.hides p then return none
  let point := Spec.LeanPcs.Zk.point p
  let some proof ← Spec.LeanPcs.Prover.prove π committed point | pure none
  let claim := committed.claimAt point
  let good ← Zk.goodOpening π ⟨committed.commitment, point.toList, claim.value⟩ proof
  return if good = some true then some proof else none

end Spec.LeanPcs

end
