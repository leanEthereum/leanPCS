module

public import Spec.Schemes.LeanPcsVerifier

/-!
# The leanPCS verifier

leanPCS commits to `2^n` words of `K` and opens their multilinear extension `f` at one point of
`E^n`. Its verifier at the rate `1/2` is upstream's (`Spec/Schemes/LeanPcsVerifier.lean`, namespace
`LeanPcs`). This file takes from there the ladder's constants, the hash, the tree of SHAKE256-320,
the run and the fold rounds, and adds four things that upstream does not have.

* The shape (`Shape`) holds the rate exponent `ν_0`, from `1` to `4`, and the query counts and the
  fold grinds have one table for each `ν_0`. At `ν_0 = 1` the ladder is upstream's
  (`ladder_logInvRate`).
* The levels (`whirLevels`) return the fold challenges, which the zero-knowledge prover checks.
* A claim (`PcsClaim`) has a point of `n` coordinates. Its bytes and its seed are upstream's
  (`claimBytes_eq_encode`, `claimSeedWith_eq`).
* The zero-knowledge layout (`Zk`, at the end) commits data inside a table four times larger whose
  other words are uniform, and a claim on the data is a claim on the table.

The verifier is a program of the stock language (`VerifierProgram`), read in the tree of
SHAKE256-320 (`openWith`, `run`). It accepts only if every check passes and it reads every byte of
the proof.
-/

@[expose] public section

namespace Spec.LeanPcs

open LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Verifier
  LeanVM.Protocol.Compile

export _root_.LeanPcs (minVariables maxVariables securityBits initialReduction subsequentFold
  levelsFrom Level Digest320 digestOfBytes digestBytes shakePadBlock shakeAbsorbWith
  shake256_320With hashLeafWith hashPairWith LeanPcsState takeDigestBack takeRoot beside pairUp
  climbLevels openWith run foldRounds version Commitment elementBytes elementOfBytes)

/-! ## The public shape -/

/-- The public shape of a commitment: `2^n` words, and `2^(ν_0)` domain points for each cell of a
lane of level `0`. -/
structure Shape where
  /-- `n`, the number of variables of `f`. -/
  n : Nat
  /-- `ν_0`, the rate exponent of level `0`. -/
  logInvRate : Nat
  deriving DecidableEq, Repr

/-- `2^(ℓ_0)`, the number of lanes of level `0`. -/
def Shape.lanes (_ : Shape) : Nat := _root_.LeanPcs.lanes

/-- **A valid shape**: `16 ≤ n ≤ 32` and `1 ≤ ν_0 ≤ 4`. -/
def Shape.Valid (shape : Shape) : Prop :=
  minVariables ≤ shape.n ∧ shape.n ≤ maxVariables ∧ 1 ≤ shape.logInvRate ∧ shape.logInvRate ≤ 4

instance {shape : Shape} : Decidable shape.Valid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-! ## The ladder -/

/-- **leanPCS's ladder geometry**, a pair (fold, rate exponent) per level, for `2^n` words at the
rate exponent `logInvRate`. -/
def ladderShape (n logInvRate : Nat) : List (Nat × Nat) :=
  (LeanVM.Parameters.Whir.initialFold, logInvRate) ::
    levelsFrom n (n - LeanVM.Parameters.Whir.initialFold) LeanVM.Parameters.Whir.initialFold logInvRate initialReduction

/-! ## The query counts and the levels -/

/-- The query counts: list `ν_0 - 1` for the rate exponent `ν_0`, entry `n - minVariables` for
`2^n` words, one count `ω_i` for each level. They are tabulated, not derived. They come from a
parameter search with the round-by-round analysis of WHIR (`thm:rbr`), level `0` in the
unique-decoding regime and the later levels at the Johnson bound, for an error of at most
`2^-securityBits` for each verifier message, with a query grind of `Whir.queryGrindingBits` bits
and the fold grinds of `foldGrindingTable`. The list of `ν_0 = 1` is upstream's. -/
def queryTable : List (List (List Nat)) :=
  [_root_.LeanPcs.queryTable,
  [[211, 71], [211, 72, 32], [211, 72, 34], [211, 72, 35], [211, 72, 36], [211, 72, 36],
   [211, 72, 36, 22], [211, 72, 36, 24], [211, 72, 36, 24], [211, 72, 36, 24], [211, 72, 36, 24],
   [211, 72, 36, 24, 17], [211, 72, 36, 24, 18], [211, 72, 36, 24, 18], [211, 72, 36, 24, 18],
   [211, 72, 36, 24, 18], [211, 72, 36, 24, 19, 14]],
  [[173, 57], [173, 57, 29], [173, 58, 31], [173, 58, 32], [173, 58, 32], [173, 58, 32],
   [173, 58, 32, 21], [173, 58, 32, 22], [173, 58, 32, 22], [173, 58, 32, 22], [173, 58, 32, 22],
   [173, 58, 32, 23, 16], [173, 58, 32, 23, 17], [173, 58, 32, 23, 17], [173, 58, 32, 23, 17],
   [173, 58, 32, 23, 18], [173, 58, 33, 23, 18, 16]],
  [[157, 48], [157, 48, 26], [157, 48, 28], [157, 48, 29], [157, 48, 29], [157, 48, 29],
   [157, 48, 29, 20], [157, 48, 29, 20], [157, 48, 29, 21], [157, 48, 29, 21], [157, 48, 29, 21],
   [157, 48, 29, 21, 16], [157, 48, 29, 21, 16], [157, 48, 29, 21, 16], [157, 48, 29, 21, 17],
   [157, 49, 29, 21, 17], [157, 49, 29, 21, 17, 19]]]

/-- The bits of the proof of work before each fold challenge `α` of a level, indexed as
`queryTable`, one count for each level. They are tabulated, not derived, by the same parameter
search. The list of `ν_0 = 1` is upstream's. -/
def foldGrindingTable : List (List (List Nat)) :=
  [_root_.LeanPcs.foldGrindingTable,
  [[0, 0], [0, 0, 0], [0, 0, 4], [0, 2, 5], [0, 3, 0], [0, 4, 2], [0, 5, 4, 15], [0, 6, 5, 1],
   [0, 7, 7, 3], [0, 8, 8, 6], [0, 9, 9, 8], [0, 10, 10, 10, 12], [0, 11, 11, 12, 8],
   [0, 12, 12, 13, 11], [0, 13, 13, 14, 14], [0, 14, 14, 15, 16], [0, 15, 15, 16, 12, 16]],
  [[0, 1], [0, 9, 0], [0, 0, 0], [0, 0, 0], [0, 1, 1], [0, 2, 4], [0, 3, 5, 3], [0, 4, 7, 4],
   [0, 5, 8, 7], [0, 6, 9, 11], [0, 7, 11, 15], [0, 8, 12, 6, 16], [0, 9, 13, 7, 10],
   [0, 10, 14, 8, 12], [0, 11, 15, 9, 15], [0, 12, 16, 10, 13], [0, 13, 10, 11, 14, 16]],
  [[0, 0], [0, 1, 6], [0, 2, 0], [0, 4, 0], [0, 5, 1], [0, 6, 3], [0, 7, 5, 4], [0, 9, 6, 10],
   [0, 10, 7, 5], [0, 11, 8, 6], [0, 12, 9, 8], [0, 13, 10, 9, 12], [0, 14, 11, 10, 12],
   [0, 15, 12, 11, 15], [0, 16, 13, 12, 14], [0, 11, 14, 13, 15], [0, 12, 15, 14, 16, 16]]]

/-- **The levels of `2^n` words** at the rate exponent `logInvRate`: leanPCS's ladder shape
(`ladderShape`) with the tabulated query counts and fold grinds. `none` outside the valid
shapes, and `none` if the tables do not have one count and one fold grind for each level, so that
no level or grind is silently dropped. -/
def ladder (n logInvRate : Nat) : Option (List Level) :=
  if Shape.Valid ⟨n, logInvRate⟩ then
    let shape := ladderShape n logInvRate
    let queries := (queryTable.getD (logInvRate - 1) []).getD (n - minVariables) []
    let foldGrindingBits :=
      (foldGrindingTable.getD (logInvRate - 1) []).getD (n - minVariables) []
    if shape.length = queries.length ∧ shape.length = foldGrindingBits.length then
      some (List.zipWith (fun ((fold, rate), queries) bits ↦ ⟨⟨fold, rate, queries⟩, bits⟩)
        (shape.zip queries) foldGrindingBits)
    else none
  else none

/-- At the rate `1/2` the ladder is upstream's. -/
theorem ladder_logInvRate (n : Nat) :
    ladder n _root_.LeanPcs.logInvRate = _root_.LeanPcs.ladder n := by
  have hValid : Shape.Valid ⟨n, _root_.LeanPcs.logInvRate⟩ ↔ _root_.LeanPcs.ValidSize n := by
    simp [Shape.Valid, _root_.LeanPcs.ValidSize, _root_.LeanPcs.logInvRate]
  unfold ladder _root_.LeanPcs.ladder
  simp only [hValid]
  rfl

/-! ## The hash -/

/-- **A root as the two scalars it travels in**: its first three words, then its last two and a
zero word. -/
def rootScalars (root : Digest320) : E × E :=
  (E.ofLimbs (K.ofLane root[0]) (K.ofLane root[1]) (K.ofLane root[2]),
    E.ofLimbs (K.ofLane root[3]) (K.ofLane root[4]) 0)

section Hash

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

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

end Hash

/-! ## The levels -/

/-- **One level of the opening and every level after it**: upstream's `whirLevels`, which also
returns the fold challenges, those of level `0` first. -/
def whirLevels (logN laneFolds : Nat) (evaluateBasis : List E → E) :
    Nat → List Level → WhirState → VerifierProgram (List E)
  | _, [], _ => VerifierProgram.fail
  | index, ⟨level, foldGrindingBits⟩ :: rest, s => do
    let (alphas, claim) ← foldRounds foldGrindingBits level.fold s.claim
    let s := { s with claim := claim, alphas := s.alphas ++ alphas }
    let mu := logN - s.alphas.length
    let depth := mu + level.logInvRate
    -- An opened row's lanes in `eqKernel` order: level 0's leaf, its `2^ℓ_0` words (every lane is
    -- committed, so no zero lane follows them); a deeper level's regrouped.
    let lanesOf : List K → List E := fun row ↦
      if index = 0 then row.map ofK else extRow row
    match rest with
    | [] => do
      -- The final level.
      let folded ← VerifierProgram.readScalars (2 ^ mu)
      VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let words ← VerifierProgram.queryOpenings index queries
      VerifierProgram.require ((List.zip queries words).all fun (query, row) ↦
        foldRow (lanesOf row) alphas = novelEval folded (subspaceAt mu (K.ofBits query)))
      let (tail, claim) ← sumcheck s.claim 3 (List.replicate mu none)
      let point := s.alphas ++ tail
      let weight := s.glued.foldl
        (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart))
        (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
      VerifierProgram.require (weight * multilinearEval folded tail = claim)
      return s.alphas
    | ⟨next, _⟩ :: _ => do
      -- A level before the last: the next commitment, its out-of-domain sample, then the queries
      -- and `λ`, one message under one grind.
      VerifierProgram.readCommitment (levelHeight mu next) (3 * 2 ^ next.fold)
      let oodPoint ← VerifierProgram.sampleChallenges mu
      let oodValue ← VerifierProgram.readScalar
      VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let lam ← VerifierProgram.sampleChallenge
      let queryWeights := powers lam queries.length
      let words ← VerifierProgram.queryOpenings index queries
      let batched := sumE (List.zipWith (fun row queryWeight ↦
        queryWeight * foldRow (lanesOf row) alphas) words queryWeights)
      let s := glueLevel s lam mu oodPoint oodValue queries queryWeights batched
      whirLevels logN laneFolds evaluateBasis (index + 1) rest s

/-- **The verifier's program of the opening** on `levels` of the claim `(point, value)` on `2^n`
words, the root of level `0` being commitment `0`: the target `value` and the weight
`eq(point, ·)`. It returns the fold challenges, those of level `0` first. -/
def verifyWhir (levels : List Level) (n : Nat) (point : List E) (value : E) :
    VerifierProgram (List E) :=
  whirLevels n ((levels.head?.map (·.whir.fold)).getD 0) (fun x ↦ eqEval point x) 0 levels
    ⟨value, [], []⟩

/-! ## The claim and its bytes -/

/-- **A claim** on `2^n` committed words: their multilinear extension takes `value` at `point`. The
commitment is given separately. -/
structure PcsClaim (n : Nat) where
  point : Vector E n
  value : E

/-- The bytes of a commitment: the root. -/
def _root_.LeanPcs.Commitment.bytes (commitment : Commitment) : Bytes :=
  digestBytes commitment.root

export _root_.LeanPcs (Commitment.bytes)

/-- **The bytes of a claim**: the header `[version, n]` of one byte each, then the commitment, the
point and the value, `66 + 24 n` bytes. -/
def claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) : Bytes :=
  [version.toUInt8, shape.n.toUInt8] ++ commitment.bytes ++
    claim.point.toList.flatMap elementBytes ++ elementBytes claim.value

/-- The bytes of a claim are upstream's. -/
theorem claimBytes_eq_encode (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    claimBytes shape commitment claim =
      (⟨commitment, claim.point.toList, claim.value⟩ : _root_.LeanPcs.Claim).encode := by
  simp [claimBytes, _root_.LeanPcs.Claim.encode, Commitment.bytes]

/-- **The claim that `bytes` encode** at the rate exponent `logInvRate`: the valid shape, the
commitment and the claim whose `claimBytes` are `bytes`, if there are any. -/
def decodeClaim (logInvRate : Nat) (bytes : Bytes) :
    Option ((shape : Shape) × Commitment × PcsClaim shape.n) := do
  let _ :: n :: rest := bytes | none
  let shape : Shape := ⟨n.toNat, logInvRate⟩
  let (root, rest) ← takeBytes 40 rest
  let element := fun k ↦ elementOfBytes ((rest.drop (24 * k)).take 24)
  let commitment : Commitment := ⟨digestOfBytes root⟩
  let claim : PcsClaim shape.n := ⟨Vector.ofFn fun j ↦ element j, element shape.n⟩
  guard (shape.Valid ∧ claimBytes shape commitment claim = bytes)
  pure ⟨shape, commitment, claim⟩

/-! ## The verifier -/

section Verify

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The sponge's seed of an opening**, over `π`, as the stock `spongeSeedWith`: `π` of the stock
seed input (`seedInput`) from the SHAKE256-320 hash of the claim's bytes, its first four words the
IV and its fifth the first word of the public input, the others zero. -/
def claimSeedWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    M KeccakState := do
  let digest ← shake256_320With π (claimBytes shape commitment claim)
  π (seedInput #v[digest[0], digest[1], digest[2], digest[3]] #v[digest[4], 0, 0, 0])

/-- The seed of an opening is upstream's. -/
theorem claimSeedWith_eq (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    claimSeedWith π shape commitment claim =
      _root_.LeanPcs.claimSeedWith π ⟨commitment, claim.point.toList, claim.value⟩ := by
  rw [claimSeedWith, claimBytes_eq_encode]
  rfl

/-- **The fold challenges of an accepted opening** of `claim` on `commitment` at a shape, over
`π`, those of level `0` first, or none if the opening is rejected. It rejects a shape with no
levels, and otherwise runs `verifyWhir` from `claimSeedWith`, the root of level `0` as commitment
`0`, its leaves of `2^(ℓ_0)` words. Every byte of the proof must be read. -/
def verifyFoldsWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : M (Option (List E)) :=
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let seed ← claimSeedWith π shape commitment claim
    let program := verifyWhir levels shape.n claim.point.toList claim.value
    let roots := [(commitment.root, levelHeight shape.n first.whir, shape.lanes)]
    match ← run π program ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
    | some (folds, s) => pure (if s.proof.isEmpty then some folds else none)
    | none => pure none
  | _ => pure none

/-- **The verifier of an opening** of `claim` on `commitment` at a shape, over `π`: whether the
opening is accepted (`verifyFoldsWith`). -/
def verifyWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : M Bool := do
  pure (← verifyFoldsWith π shape commitment claim proof).isSome

/-- **The verifier on bytes**, over `π`: it decodes the claim at the rate exponent `logInvRate`
(`decodeClaim`) and verifies the opening `proof` of it. The bytes do not hold the rate exponent. -/
def verifyBytesWith (logInvRate : Nat) (bytes proof : Bytes) : M Bool :=
  match decodeClaim logInvRate bytes with
  | none => pure false
  | some ⟨shape, commitment, claim⟩ => verifyWith π shape commitment claim proof

end Verify

/-! ## The zero-knowledge layout

Data of `2^n` words is committed inside a table of `2^(n+2)` words, `64` lanes of `2^(n-4)` cells,
whose other words are uniform in `K`. The data lies in the lanes of even index, in the half of
their cells whose top bit is one. A claim on the data at a point `p` is the claim on the table at
`Zk.point p`, and its opening is an ordinary opening.

Such an opening hides the data beyond the claim's value if `p` hides it (`Zk.hides`) and no fold
challenge of level `0` lies in `K`. The honest prover gives no opening when a fold challenge does
or `p` does not hide the data (`Prover.Zk`). -/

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

end Spec.LeanPcs

end
