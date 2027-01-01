module

public import Security.Frame
public import Spec.Verifier.Lib

/-! # The fixed-program π1

A witness is the complete stock proof, including its opening. The circuit has one public input.
The operations of π1 are the fields of `Protocol`. The hypotheses of the top theorem fix them to the specification's.
-/

@[expose] public section

namespace Security.Pi1

open Spec LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.KeccakHash
open LeanVM (bytecodeWords decEqFinFunction bitLength log2Ceil)
open LeanVM.Protocol (Digest256)

/-- π1's public input, 32 bytes. -/
abbrev Input := Vector UInt8 32
/-- A leanPCS claim's bytes and the bytes of its opening. -/
abbrev Opening := Bytes × Bytes
/-- A leanPCS commitment. -/
abbrev Root := Spec.LeanPcs.Commitment
/-- A permutation of the Keccak state in the random-permutation model. -/
abbrev Perm := KeccakState → Rpm.Comp KeccakState

/-- The public input as the stock verifier's digest, four little-endian 64-bit words. -/
def digest (i : Input) : Digest256 :=
  Vector.ofFn fun j ↦ littleEndianLane i.toList j.val

/-- The stock execution verifier reads both ends of the same proof and consumes every byte. -/
def acceptsU (p : LeanIsaProgram) (i : Input) (u : Bytes) : Bool :=
  Id.run (LeanVM.Protocol.Verifier.verifyWith keccakPerm (bytecodeWords p) (digest i) u)

/-- π1's statement, which holds if the stock verifier accepts some proof for the program `p` at the input `i`. -/
def Relation (p : LeanIsaProgram) (i : Input) : Prop := ∃ u, acceptsU p i u = true

/-- An execution of a program, its memory and its number of steps. -/
structure Execution where
  /-- The base-2 logarithm of the number of memory cells. -/
  logMemory : Nat
  memory : MemoryImage logMemory
  /-- The number of steps of the run. -/
  steps : Nat

/-- The memory's first two words hold the public input and the machine halts in its final state. -/
def ValidExecution (p : LeanIsaProgram) (i : Input) (e : Execution) : Prop :=
  minLogMem ≤ e.logMemory ∧ e.logMemory ≤ maxLogMem ∧
  e.memory.read (LeanVM.Parameters.addressOfIndex 0) = some (LeanVM.Protocol.KeccakHash.digestHalves (digest i)).1 ∧
  e.memory.read (LeanVM.Parameters.addressOfIndex 1) = some (LeanVM.Protocol.KeccakHash.digestHalves (digest i)).2 ∧
  run p e.memory e.steps ⟨1, 1⟩ = some (Registers.final p)

/-- The capacity of π1: the base-2 logarithm of the largest stack of the stock proofs that π1's circuit replays.
Upstream admits each stack up to `LeanVM.Parameters.Whir.maxLogStack`. -/
abbrev Capacity := Nat

/-- The proof `u` announces sizes and a rate that the stock verifier admits, with a stack of at most `2^cap`
elements. -/
def fits (p : LeanIsaProgram) (cap : Capacity) (u : Bytes) : Bool :=
  match LeanVM.Protocol.Verifier.announcedLayoutAndRate (bytecodeWords p) u with
  | some (layout, _) => decide (layout.stackLog ≤ cap)
  | none => false

/-- What the serializer and the fixed-bytecode term must establish together for one cell witness. -/
def Deferred (p : LeanIsaProgram) (i : Input) (u : Bytes) (c : LeanVM.Protocol.Verifier.BytecodeClaim) : Prop :=
  let code := bytecodeWords p
  LeanVM.Protocol.Verifier.verifyDeferred code (LeanVM.Protocol.Verifier.fiatShamirIv code) (digest i) c u = true ∧
    2 ^ c.bytecodePoint.length = code.length ∧
    LeanVM.Protocol.Verifier.multilinearEval (code.map LeanVM.Parameters.ofK) c.bytecodePoint = c.bytecodeValue

/-- π1's circuit is correct for the program `p` and the capacity `cap`, in both directions. -/
structure CircuitCorrect {Cells : Type} (p : LeanIsaProgram) (cap : Capacity)
    (satisfied : Input → Cells → Prop) (serialize : Cells → Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)) :
        Prop where
  /-- A satisfied cell witness serializes to a stock proof and a bytecode claim for which `Deferred` holds. -/
  deferred : ∀ i w, satisfied i w → ∃ u c, serialize w = some (u,c) ∧ Deferred p i u c
  /-- An accepted stock proof within the capacity is the serialization of a satisfied cell witness. -/
  replay : ∀ i u, acceptsU p i u = true → fits p cap u = true →
    ∃ w c, satisfied i w ∧ serialize w = some (u,c)

/-- π1's proof, its stream and three leanPCS openings. -/
structure Proof where
  /-- The bytes that π1's reading reads. -/
  stream : Bytes
  /-- The three claims with their leanPCS openings. -/
  openings : Vector Opening 3

/-- An adversary's proof of π1 with its public input. -/
structure Attempt extends Proof where
  input : Input

/-- The scalar verifier and the recording interpreted by π2 have distinct soundness obligations. -/
inductive Reading where
  | verifier | recorded

/-- Public operations of one deployment. The prover's two oracles are its transcript and its PCS.
The fixed table contains the bytecode block in Boolean evaluation order. -/
structure Protocol where
  /-- The fixed program of the stock proofs. -/
  program : LeanIsaProgram
  /-- The capacity of the stock proofs that π1's circuit replays. -/
  capacity : Capacity
  /-- The leanPCS shape of the fixed table `F`. -/
  fixedShape : Spec.LeanPcs.Shape
  /-- The words of the fixed table `F`. -/
  fixedWords : Vector LeanVM.Parameters.K (2 ^ fixedShape.n)
  /-- The type of the cell witnesses of π1's circuit. -/
  Cells : Type
  /-- π1's circuit holds at a public input and a cell witness. -/
  satisfied : Input → Cells → Prop
  /-- The stock proof and the bytecode claim that a cell witness holds, or none. -/
  serialize : Cells → Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)
  /-- π1's IV over a permutation, from the program's IV, the capacity and the root of `F`. -/
  ivWith : {n : Type → Type} → [Monad n] → (KeccakState → n KeccakState) →
    Digest256 → Capacity → Root → n Bytes
  /-- π1's reading over a permutation, from the IV, the root of `F`, the input and the stream to three claims or none.
  -/
  reduce : {n : Type → Type} → [Monad n] → Reading → (KeccakState → n KeccakState) →
    Bytes → Root → Input → Bytes → n (Option (Vector Bytes 3))
  /-- π1's prover over the transcript's and leanPCS's permutations, from the IV, the root of `F`, the input and the
  stock proof. -/
  prove : Perm → Perm → Bytes → Root → Input → Bytes → Rpm.Comp (Option Proof)

/-- The program's Fiat-Shamir IV (`LeanVM.Protocol.Verifier.fiatShamirIv`). -/
def Protocol.programIv (m : Protocol) := LeanVM.Protocol.Verifier.fiatShamirIv (bytecodeWords m.program)

/-- π1's IV at the root `f` of `F`, at Keccak-f[1600]. -/
def Protocol.iv (m : Protocol) (f : Root) : Bytes :=
  Id.run (m.ivWith keccakPerm m.programIv m.capacity f)

/-- π1's reading `r` over `fs` at the IV of the root, down to its three claims or none. -/
def Protocol.claimsWith {n : Type → Type} [Monad n] (m : Protocol) (r : Reading)
    (fs : KeccakState → n KeccakState) (root : Root) (i : Input) (stream : Bytes) := do
  let iv ← m.ivWith fs m.programIv m.capacity root
  m.reduce r fs iv root i stream

/-- π1's honest proof of the stock proof `u`, the transcript over `fs` and leanPCS over the random permutation. -/
def Protocol.honest (m : Protocol) (fs : Perm) (root : Root) (i : Input) (u : Bytes) := do
  let iv ← m.ivWith fs m.programIv m.capacity root
  m.prove fs Rpm.queryPermutation iv root i u

/-- The honest commitment of the fixed table `F` in the model, with its calls. -/
def Protocol.setup (m : Protocol) := Frame.honestCommitment m.fixedShape m.fixedWords

/-- π1's straight-line extractor, from the root of `F`, the input, the stream and the log to a stock proof or none. -/
abbrev Extractor := Root → Input → Bytes → Rpm.Log → Option Bytes
/-- An input and a stock proof, the choice of the adversary in the completeness game. -/
abbrev Choice := Input × Bytes
/-- The stock system's straight-line extractor, from the input, the log and the stock proof to an execution or none. -/
abbrev StockExtractor := Input → Rpm.Log → Bytes → Option Execution

/-- π1's verdict on an attempt in the reading `r` over `fs`. The reading gives three well-formed claims, the attempt
opens these claims in order, and leanPCS's verifier accepts each opening. -/
def checked (m : Protocol) (r : Reading) (fs : Perm) (root : Root) (a : Attempt) : Rpm.Comp Bool := do
  let some claims ← m.claimsWith r fs root a.input a.stream | return false
  if a.openings.toList.map Prod.fst != claims.toList || !claims.toList.all Spec.Frame.wellFormed then
    return false
  let verdicts ← a.openings.toList.mapM fun (c, o) ↦
    Spec.LeanPcs.verifyBytesWith Rpm.queryPermutation c o
  return verdicts.all id

/-- The extracted proof is some `u` that the stock verifier accepts at the input `i`. -/
def Extracts (m : Protocol) (i : Input) (proof : Option Bytes) : Prop :=
  ∃ u, proof = some u ∧ acceptsU m.program i u = true

/-- An extracted proof that the stock verifier accepts gives π1's statement. -/
theorem relation_of_extracts {m : Protocol} {i : Input} {u : Option Bytes}
    (h : Extracts m i u) : Relation m.program i := by
  obtain ⟨proof, _, accepted⟩ := h
  exact ⟨proof, accepted⟩

/-- At each argument, the adversary `a` makes at most `q` calls of the permutation on every path. -/
abbrev Budget {α β : Type} (a : α → Rpm.Comp β) (q : Nat) :=
  ∀ x, (a x).QueryCostAtMost Rpm.permutationCallCost q

/-- The probability that the outcome of `game` is in `event`, against the lazily sampled permutation. -/
noncomputable def probability {α : Type} (game : Rpm.Comp α) (event : α → Prop) :=
  Rpm.Pr (Rpm.run game) event

/-- The fixed-program instance of upstream's random-permutation game. -/
def StockKnowledgeSoundness (p : LeanIsaProgram) (stock : StockExtractor) : Prop :=
  ∀ (a : Rpm.Comp Choice) q, a.QueryCostAtMost Rpm.permutationCallCost q →
    let game := do
      let ((i,u), log) ← Frame.recorded a
      let ok ← LeanVM.Protocol.Verifier.verifyWith Rpm.queryPermutation (bytecodeWords p) (digest i) u
      pure (ok, i, stock i log u)
    probability game (fun (ok, i, e) ↦ ok = true ∧ ¬ ∃ x, e = some x ∧ ValidExecution p i x) ≤
      ((q : Rat) + 2 ^ 14) / 2 ^ 128 + ((q : Rat) + 2 ^ 14) ^ 2 / 2 ^ 255

/-- π1's knowledge-soundness game in the reading `r`. On an accepted attempt it gives the input and the extractor's
output on the logs of the setup and of the adversary, and `none` otherwise. -/
def soundGame (m : Protocol) (r : Reading) (extract : Extractor) (a : Root → Rpm.Comp Attempt) :
    Rpm.Comp (Option (Input × Option Bytes)) := do
  let (some f, setupLog) ← m.setup | return none
  let (attempt, log) ← Frame.recorded (a f)
  if ← checked m r Rpm.queryPermutation f attempt then
    return some (attempt.input, extract f attempt.input attempt.stream (setupLog ++ log))
  return none

/-- π1's knowledge-soundness target at `Q` calls, `(Q + 2^41) / 2^163 + (Q + 2^41) / 2^157 + (Q + 2^41)² / 2^313`,
155.99 bits as `−log₂ sup min(1, ε)/T`. -/
def ksBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 41) / 2 ^ 163 + ((Q : Rat) + 2 ^ 41) / 2 ^ 157 + ((Q : Rat) + 2 ^ 41) ^ 2 / 2 ^ 313

/-- π1's completeness target at `Q` calls,
`(Q + 2^34) / 2^160 + (Q + 2^34)² / 2^316 + 3 · Security.LeanPcs.completenessBound (Q + 2^33)`. -/
def completenessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 34) / 2 ^ 160 + ((Q : Rat) + 2 ^ 34) ^ 2 / 2 ^ 316 +
    3 * Security.LeanPcs.completenessBound (Q + 2 ^ 33)

/-- The release target of each reading of π1, `ksBound` for both. -/
def soundBudget (_ : Reading) : Nat → Rat := ksBound

/-- π1's knowledge soundness in the reading `r`. An accepted attempt whose extracted proof is not a stock proof that
the stock verifier accepts has probability at most `soundBudget r q`. -/
def KnowledgeSoundness (m : Protocol) (r : Reading) (extract : Extractor) : Prop :=
  ∀ a q, Budget a q → probability (soundGame m r extract a)
    (fun out ↦ ∃ i proof, out = some (i, proof) ∧ ¬ Extracts m i proof) ≤ soundBudget r q

/-- The stock proof of the choice is accepted at its input and is within π1's capacity. -/
def InScope (m : Protocol) (c : Choice) : Prop :=
  acceptsU m.program c.1 c.2 = true ∧ fits m.program m.capacity c.2 = true

/-- π1's completeness game. The adversary chooses an input and a stock proof at the root of `F`, and both readings
check π1's honest proof of it. -/
def honestGame (m : Protocol) (a : Root → Rpm.Comp Choice) : Rpm.Comp (Choice × Bool) := do
  let (some f, _) ← m.setup | return (← a default, false)
  let c ← a f
  let some proof ← m.honest Rpm.queryPermutation f c.1 c.2 | return (c, false)
  let attempt : Attempt := ⟨proof, c.1⟩
  let native ← checked m .verifier Rpm.queryPermutation f attempt
  let recorded ← checked m .recorded Rpm.queryPermutation f attempt
  return (c, native && recorded)

/-- π1's completeness. A choice in scope without an honest proof that both readings accept has probability at most
`completenessBound q`. -/
def Completeness (m : Protocol) : Prop :=
  ∀ a q, Budget a q → probability (honestGame m a)
    (fun (c, ok) ↦ InScope m c ∧ ok = false) ≤ completenessBound q

end Security.Pi1
end
