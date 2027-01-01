module

public import Middle.Proof.KnowledgeBus
public import Middle.Proof.WitnessSetup
public import VerifierCircuit.Proof.ComposeBytecode
public import VerifierCircuit.Proof.ComposeStock
public import LeanPcs.Protocol.Keccak.Multilinear
import LeanPcs.Protocol.Whir.Complete.Tables
import LeanPcs.Protocol.EndToEnd.Front.RingWeight
public import Middle.Proof.KnowledgeRounds

/-!
# The pieces of M's link

A deferred bytecode claim that holds gives an accepted stock proof (`acceptsU_of_deferred`). The setup at a root of `F`
differs from the setup at another root only in the layout's root (`setupAt_layout`), which neither the bus
(`tailOf_fixed`) nor the extracted witness (`lost_fixed`) reads. A claim that holds is the stack's row value at the
point (`multilinearEval_eq_rowValue`).
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof.Knowledge

open Spec Spec.Field Spec.Middle Middle.Statement Finset Security.Middle
open LeanPCS.Spec.VerifierCircuit (Circuit)

section Stock

open Spec.Keccak Spec.Verifier Spec.Verifier.Compile VerifierCircuit.Proof
open LeanPCS.Spec.LeanIsa (bytecodeWords LeanIsaProgram)

/-- **A deferred bytecode claim that holds gives an accepted proof.** -/
theorem acceptsU_of_deferred {p : LeanIsaProgram} {i : Input} {u : Spec.Bytes} {cl : BytecodeClaim}
    (h : Deferred p i u cl) : acceptsU p i u = true := by
  obtain ⟨hd, -, hval⟩ := h
  change (match stockRun (verifyExecution (claimedBytecodeValue cl) (bytecodeWords p) (digest i))
      (initialStock (bytecodeWords p) (digest i) u) with
    | some (_, s) => s.proof.isEmpty | none => false) = true at hd
  change (match stockRun (verifyExecution computedBytecodeValue (bytecodeWords p) (digest i))
      (initialStock (bytecodeWords p) (digest i) u) with
    | some (_, s) => s.proof.isEmpty | none => false) = true
  rw [stock_execution_split] at hd ⊢
  cases f : stockRun (stockFront (bytecodeWords p) (digest i)) (initialStock (bytecodeWords p) (digest i) u) with
  | none => simp [f] at hd
  | some pair =>
    obtain ⟨b, mid⟩ := pair
    obtain ⟨hcode, -⟩ := stockFront_bytecode p (digest i) f
    cases g : stockRun b.opening mid with
    | none => simp [f, g] at hd
    | some q =>
      obtain ⟨⟨⟩, last⟩ := q
      by_cases hc : b.claim.bytecodePoint = cl.bytecodePoint ∧ b.claim.bytecodeValue = cl.bytecodeValue
      · simp only [f, g, Option.bind_some] at hd ⊢
        simpa [claimedBytecodeValue, computedBytecodeValue, VerifierProgram.require, stockRun, run, hc, hcode,
          hval] using hd
      · simp [f, g, claimedBytecodeValue, VerifierProgram.require, stockRun, run, hc] at hd

end Stock

/-! ## The setup at a root of `F` -/

variable (c : Circuit) (bytecode : List UInt64) (shape : Bytes)

/-- The setup at the root `root` of `F`. -/
def setupAt (root : Root) : Setup := setupOf c bytecode shape (Spec.LeanPcs.digestBytes root.root)

/- Unification must not unfold the copy blocks, which are the same in the two layouts. -/
attribute [local irreducible] copyLists in
/-- The setup at another root differs only in the layout's root. -/
theorem setupAt_layout (root root' : Root) : (setupAt c bytecode shape root').layout =
    { (setupAt c bytecode shape root).layout with fixed := Spec.LeanPcs.digestBytes root'.root } := by
  unfold setupAt setupOf layoutOf
  rfl

theorem setupAt_fixed (root root' : Root) :
    (setupAt c bytecode shape root').fixed = (setupAt c bytecode shape root).fixed :=
  rfl

theorem setupAt_eq {root : Root} {s : Setup}
    (h : Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s) :
    s = setupAt c bytecode shape root :=
  (setup_new c bytecode h).2.2.2

variable {c bytecode shape}

/-- The bus does not read the layout's root. -/
theorem runPure_bus_fixed (L : Layout) (x : Bytes) (ports : List E) (draws : Draws E) :
    runPure (bus { L with fixed := x } ports draws) = runPure (bus L ports draws) := by
  obtain ⟨b, h1, h2⟩ := bus_same (m₁ := Id) (m₂ := Id) L x ports draws
  rw [h1, h2]

/-- **The tail does not read the layout's root.** -/
theorem tailOf_fixed {s s' : Setup} {x : Bytes} (h : s'.layout = { s.layout with fixed := x }) (ports : List E)
    (W : ℕ → ℕ → K) (draws : List E) : tailOf s' ports W draws = tailOf s ports W draws := by
  unfold tailOf
  rw [h]
  dsimp only
  rw [runPure_bus_fixed]
  rfl

/-- The extracted witness does not read the layout's root. -/
theorem witnessOf_fixed (L : Layout) (x : Bytes) : witnessOf c { L with fixed := x } = witnessOf c L := rfl

/-- **Lost does not read the layout's root.** -/
theorem lost_fixed {s s' : Setup} {x : Bytes} (h : s'.layout = { s.layout with fixed := x }) (hf : s'.fixed = s.fixed)
    (st : Bytes) (w1 : Option Pi2.Chain.Words) (vals : List E) : Lost c s' st w1 vals ↔ Lost c s st w1 vals := by
  unfold Lost BytecodeTrue portsAt baseWords
  rw [h, hf, witnessOf_fixed]

/-! ## A claim that holds -/

theorem eqAt_eq_eqAt : ∀ (r : List E) (i : ℕ), LeanPcs.Protocol.KeccakGkr.eqAt r i = Keccak.eqAt r i
  | [], i => by rw [LeanPcs.Protocol.KeccakGkr.eqAt_nil, eqAt_nil]
  | x :: r, i => by
    rw [LeanPcs.Protocol.KeccakGkr.eqAt_cons, eqAt_eq_eqAt r, show i = i % 2 + 2 * (i / 2) by omega,
      eqAt_cons x r _ _ (Nat.mod_lt _ (by norm_num))]
    simp only [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2),
      Nat.mod_div_self, zero_add]

/-- **A claim that holds is the stack's row value at the point.** -/
theorem multilinearEval_eq_rowValue (t p : List E) (ht : t.length = 2 ^ p.length) :
    Spec.Verifier.multilinearEval t p = rowValue (fun i ↦ t.getD i 0) p := by
  rw [LeanPcs.Protocol.Whir.Complete.multilinearEval_eq_sum p.length t p ht rfl, rowValue]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [LeanPcs.Protocol.Whir.Complete.eqEval_comm, LeanPcs.Protocol.EndToEnd.Front.eqEval_boolPoint_eqAt,
    eqAt_eq_eqAt, mul_comm]

end Middle.Proof.Knowledge

end
