module

public import Test.Fast.Field
public import Test.Fast.Par
public import Test.Fast.Sum
public import Test.Fast.Mle
public import Fast.Keccak
public import Spec.Evm.Run
public import Spec.Chacha
public import Spec.Frame.Oracle
public import Spec.Schemes.LeanPcsProver
public import Spec.Verifier.RingSwitch
public import Spec.Membership.Domain
import Fast.Copy

/-!
# The statement compiled with the fast forms: the frame, the EVM, ChaCha12 and leanPCS

The statement (`Spec/`) is compiled with `K`'s bit-by-bit product and the Keccak round as loops. Here every definition
of the modules below that reaches one of them is copied, callee-first, and compiled with the fast forms: `K`'s and `E`'s
products and inverses on `mulK` (`Test/Fast/Field.lean`) and Keccak's (`Fast/Keccak.lean`). Each copy `f.fast` has
`f`'s value, the kernel checks `f = f.fast`, and a `@[csimp]` lemma compiles `f` as `f.fast` where this module is
imported (`Fast/Copy.lean`). The modules after this one (`Pi1`, `Membership`, `Pi2`) copy the rest; every runner
(`Test/`) imports the one it needs.

The prover's long loops are copied by hand, between the two copying commands, with their maps computed by tasks
(`Test/Fast/Par.lean`), each with its `@[csimp]` lemma: the transform's layers, the codewords' lanes, the Merkle tree's
leaves and levels, the folds of the sumcheck and the tables of WHIR.
-/

@[expose] public section

fast_copy_modules Spec holding Spec.Membership.layer LeanPcs.WhirProver.stackCodes LeanPcs.WhirProver.levelCodes
  LeanPcs.WhirProver.foldPairsA LeanPcs.WhirProver.stackTableA LeanPcs.WhirProver.eqTable LeanPcs.Prover.buildTreeM
  LeanPcs.Prover.levelsM LeanPcs.Prover.commit LeanPcs.Prover.Committed.claimAt LeanPcs.WhirProver.glueTablesA
  LeanPcs.WhirProver.queryTableA LeanPcs.WhirProver.tensorA LeanPcs.WhirProver.mleA
      LeanPcs.Protocol.Verifier.multilinearEval

namespace Test.Fast

open Spec.Field LeanPcs.WhirProver LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs

/-- `Spec.Membership.layer`, its entries computed by tasks. -/
def layerPar {M : Type} [Spec.Membership.Scalable M] (forward : Bool) (offsetDigits : List K) (k : Nat)
    (a : Array M) : Array M :=
  let half := 2 ^ k
  let lambdas : Array K := parOfFn (n := a.size / (2 * half) + 1) fun j ↦
    offsetDigits.getD k 0 + Spec.Membership.point (2 * j.val)
  parOfFn (n := a.size) fun p ↦
    let r := p.val % (2 * half)
    let base := p.val - r + r % half
    let lo := a.getD base default
    let hi := a.getD (base + half) default
    let lam := lambdas.getD (p.val / (2 * half)) 0
    if forward then
      if r < half then lo + Spec.Membership.Scalable.scale lam hi
      else lo + Spec.Membership.Scalable.scale lam hi + hi
    else
      if r < half then lo + Spec.Membership.Scalable.scale lam (lo + hi) else lo + hi

@[csimp] theorem layer_eq : @Spec.Membership.layer = @layerPar := by
  funext M _ forward offsetDigits k a
  simp only [Spec.Membership.layer, layerPar, parOfFn_eq]

/-- `stackCodes`, a task a lane. -/
def stackCodesPar (μ R : Nat) (stack : Array K) : Array (Array K) :=
  let κ := μ - 6
  let tws := nttTwiddles (κ + R) κ
  parOfFnEach (n := 64) fun u ↦
    ntt tws κ R (Array.ofFn (n := 2 ^ κ) fun v ↦ stack.getD (v.val + 2 ^ κ * u.val) 0)

@[csimp] theorem stackCodes_eq : @stackCodes = @stackCodesPar := by
  funext μ R stack
  simp only [stackCodes, stackCodesPar, parOfFnEach_eq]

/-- `levelCodes`, a task a lane and limb. -/
def levelCodesPar (κ k R : Nat) (g : Array E) : Array (Array K) :=
  let tws := nttTwiddles (κ + R) κ
  parOfFnEach (n := 3 * 2 ^ k) fun jl ↦
    ntt tws κ R (Array.ofFn (n := 2 ^ κ) fun v ↦
      (g.getD (jl.val / 3 + 2 ^ k * v.val) 0).limb ⟨jl.val % 3, Nat.mod_lt _ (by decide)⟩)

@[csimp] theorem levelCodes_eq : @levelCodes = @levelCodesPar := by
  funext κ k R g
  simp only [levelCodes, levelCodesPar, parOfFnEach_eq]

/-- `foldPairsA`, its entries computed by tasks. -/
def foldPairsAPar (r : E) (t : Array E) : Array E :=
  parOfFn (n := t.size / 2) fun i ↦ t[2 * i.1]'(by omega) * (1 + r) + t[2 * i.1 + 1]'(by omega) * r

@[csimp] theorem foldPairsA_eq : @foldPairsA = @foldPairsAPar := by
  funext r t
  simp only [foldPairsA, foldPairsAPar, parOfFn_eq]

/-- `mleA`, compiled after `foldPairsA`'s copy. -/
def mleAPar (t : Array E) (point : List E) : E := (point.foldl (fun cur r ↦ foldPairsA r cur) t).getD 0 0

@[csimp] theorem mleA_eq : @mleA = @mleAPar := rfl

/-- `multilinearEval` on the list's array (`mleA`). -/
def multilinearEvalA (l point : List E) : E := mleA l.toArray point

@[csimp] theorem multilinearEval_eq : @multilinearEval = @multilinearEvalA := by
  funext l point
  exact multilinearEval_eq_mleA l point

/-- `stackTableA`, its entries computed by tasks. -/
def stackTableAPar (μ : Nat) (stack : Array K) : Array E :=
  parOfFn (n := 2 ^ μ) fun i ↦ ofK (stack.getD (i.val / 2 ^ 6 + 2 ^ (μ - 6) * (i.val % 2 ^ 6)) 0)

@[csimp] theorem stackTableA_eq : @stackTableA = @stackTableAPar := by
  funext μ stack
  simp only [stackTableA, stackTableAPar, parOfFn_eq]

/-- `eqTable`, each step's two maps computed by tasks. -/
def eqTablePar (point : List E) : Array E :=
  point.foldl (fun out r ↦ parMap (· * (1 + r)) out ++ parMap (· * r) out) #[1]

@[csimp] theorem eqTable_eq : @LeanPcs.WhirProver.eqTable = @eqTablePar := by
  funext point
  simp only [LeanPcs.WhirProver.eqTable, eqTablePar, parMap_eq]

/-- `LeanPcs.Prover.levelsM`, each level's parents computed by tasks (`parMapM`). -/
def levelsMPar {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState) :
    Nat → Array Digest320 → M (List (Array Digest320))
  | 0, level => pure [level]
  | k + 1, level => do
    let parents ← parMapM (fun j ↦
      hashPairWith π (level.getD (2 * j) default) (level.getD (2 * j + 1) default)) (Array.range (2 ^ k))
    let rest ← levelsMPar π k parents
    pure (level :: rest)

@[csimp] theorem levelsM_eq : @LeanPcs.Prover.levelsM = @levelsMPar := by
  funext M _ π k level
  induction k generalizing level with
  | zero => rfl
  | succ k ih => simp only [LeanPcs.Prover.levelsM, levelsMPar, parMapM_eq, ih]

/-- `LeanPcs.Prover.buildTreeM`, the leaves computed by tasks (`parMapM`). -/
def buildTreeMPar {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState) (height : Nat) (word : Word) :
    M LeanPcs.Prover.Tree := do
  let leaves ← parMapM (fun x ↦ hashLeafWith π (word x)) (Array.range (2 ^ height))
  let levels ← LeanPcs.Prover.levelsM π height leaves
  pure ⟨height, word, levels.toArray⟩

@[csimp] theorem buildTreeM_eq : @LeanPcs.Prover.buildTreeM = @buildTreeMPar := by
  funext M _ π height word
  simp only [LeanPcs.Prover.buildTreeM, buildTreeMPar, parMapM_eq]

/-- `glueTablesA`, its sums computed by tasks. -/
def glueTablesAPar (lam : E) (W : Array E) (Ts : List (Array E)) : Array E :=
  (Ts.foldl (fun (acc : Array E × E) T ↦
    let s := acc.2 * lam
    (parZipWith (fun a b ↦ a + s * b) acc.1 T, s)) (W, 1)).1

@[csimp] theorem glueTablesA_eq : @glueTablesA = @glueTablesAPar := by
  funext lam W Ts
  simp only [glueTablesA, glueTablesAPar, parZipWith_eq]

/-- `tensorA`, each step's products computed by tasks. -/
def tensorAPar (ws : List K) : Array K := ws.foldl (fun v w ↦ v ++ parMap (· * w) v) #[1]

@[csimp] theorem tensorA_eq : @tensorA = @tensorAPar := by
  funext ws
  simp only [tensorA, tensorAPar, parMap_eq]

/-- `queryTableA`, its sums computed by tasks. -/
def queryTableAPar (m : Nat) (queries : List Nat) (queryWeights : List E) : Array E :=
  (List.zip queryWeights queries).foldl (fun acc wq ↦
      let t := tensorA ((List.range m).map fun c ↦ hatAt c wq.2)
      parZipWith (fun a b ↦ a + wq.1 * ofK b) acc t)
    (Array.replicate (2 ^ m) 0)

@[csimp] theorem queryTableA_eq : @queryTableA = @queryTableAPar := by
  funext m queries queryWeights
  simp only [queryTableA, queryTableAPar, parZipWith_eq]

theorem toArray_map_ofK {n : Nat} (v : Vector K n) : (v.toList.map ofK).toArray = v.toArray.map ofK := by
  apply Array.ext'
  simp [Vector.toList]

/-- `foldPairsA r (t.map ofK)` read off `K`'s words: no table of `E` the size of `t`. -/
def foldPairsK (r : E) (t : Array K) : Array E :=
  parOfFn (n := t.size / 2) fun i ↦ ofK (t[2 * i.1]'(by omega)) * (1 + r) + ofK (t[2 * i.1 + 1]'(by omega)) * r

theorem foldPairsA_map_ofK (r : E) (t : Array K) : foldPairsA r (t.map ofK) = foldPairsK r t := by
  rw [foldPairsK, parOfFn_eq]
  apply Array.ext
  · simp [foldPairsA]
  · intro i _ _
    simp [foldPairsA]

/-- `mleA` of a table over `K`, its first fold read off the words (`foldPairsK`). -/
def mleKA (t : Array K) : List E → E
  | [] => (t.map ofK).getD 0 0
  | r :: point => mleA (foldPairsK r t) point

theorem mleA_map_ofK (t : Array K) (point : List E) : mleA (t.map ofK) point = mleKA t point := by
  cases point with
  | nil => rfl
  | cons r point => simp only [mleKA, mleA, List.foldl_cons, foldPairsA_map_ofK]

@[csimp] theorem mleK_eq : @mleK = @mleKA := by
  funext t point
  exact mleA_map_ofK t point

/-- `LeanPcs.Prover.Committed.claimAt`, the multilinear extension on the words' array (`mleKA`). -/
def claimAtPar {shape : LeanPcs.Shape} (committed : LeanPcs.Prover.Committed shape) (point : Vector E shape.n) :
    LeanPcs.PcsClaim shape.n :=
  ⟨point, mleKA committed.words.toArray point.toList⟩

@[csimp] theorem claimAt_eq : @LeanPcs.Prover.Committed.claimAt = @claimAtPar := by
  funext shape committed point
  simp only [LeanPcs.Prover.Committed.claimAt, claimAtPar, multilinearEval_eq_mleA, toArray_map_ofK, mleA_map_ofK]

/-- `LeanPcs.Prover.commit`, the out-of-domain value on the words' array (`mleA`). -/
def commitPar {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState) (shape : LeanPcs.Shape)
    (words : Vector K (2 ^ shape.n)) : M (Option (LeanPcs.Prover.Committed shape)) := do
  let some (first :: _) := ladder shape.n shape.logInvRate | pure none
  let tree ← LeanPcs.Prover.buildTreeM π (levelHeight shape.n first.whir)
    (stackWordFast shape.n shape.logInvRate words.toArray)
  let oodPoint ← oodPointWith π shape tree.root
  let oodValue := mleKA words.toArray oodPoint
  return some ⟨words, ⟨tree.root, oodValue⟩, tree⟩

@[csimp] theorem commit_eq : @LeanPcs.Prover.commit = @commitPar := by
  funext M _ π shape words
  simp only [LeanPcs.Prover.commit, commitPar, multilinearEval_eq_mleA, toArray_map_ofK, mleA_map_ofK]
  cases ladder shape.n shape.logInvRate with
  | none => rfl
  | some l => cases l <;> rfl

end Test.Fast

/-- info: 'Test.Fast.layer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.layer_eq

/-- info: 'Test.Fast.stackCodes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.stackCodes_eq

/-- info: 'Test.Fast.levelCodes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.levelCodes_eq

/-- info: 'Test.Fast.foldPairsA_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.foldPairsA_eq

/-- info: 'Test.Fast.eqTable_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.eqTable_eq

/-- info: 'Test.Fast.levelsM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.levelsM_eq

/-- info: 'Test.Fast.buildTreeM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.buildTreeM_eq

/-- info: 'Test.Fast.commit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.commit_eq

/-- info: 'Test.Fast.claimAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.claimAt_eq

/-- info: 'Test.Fast.glueTablesA_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.glueTablesA_eq

/-- info: 'Test.Fast.queryTableA_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.queryTableA_eq

/-- info: 'Test.Fast.multilinearEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.multilinearEval_eq

fast_copy_modules_complete Spec

/-- info: 'Test.Fast.mleK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.mleK_eq
