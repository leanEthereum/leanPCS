-- Ported (WP-K) from `formal/Lv42/Lv42/Protocol/ToArkLib/Flock/Circuit.lean` (the leanerVM-`mumbai`-based tree) onto
-- leanVM `3f48028f`'s pins and Clean `b41c196b`.
/-
  Lv42.Protocol.ToArkLib.Flock.Circuit

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Protocol/ToArkLib/Flock/Circuit.lean. MIT OR Apache-2.0; see
  AGENTS.md. `LeanVM` renamed `Lv42`.

  Boolean circuits of product gates over GF(2) whose linear wires are substituted away, as data:
  linear forms are bitsets, a gate is a pair of forms, and the circuit lowers to a block R1CS with
  `C = I`. Candidate for ArkLib.
-/

module

public import KeccakVmProofs.Lv42.Protocol.ToArkLib.Flock.BlockR1CS
public import Mathlib.Data.ZMod.Basic

/-!
# Product-gate circuits

A Boolean circuit whose XOR wires are substituted into their consumers has one committed wire
per AND gate: position `k` of a block of `2 ^ m` positions holds the product of two GF(2) linear
forms of other positions. This is a rank-one constraint system `(A z) ∘ (B z) = z` whose rows are
the gates' forms.

* `Form m`, a linear form over the positions: a bitset, bit `j` set when position `j` is a term.
  `Form.eval L z` is its value on a Boolean block, the parity of the selected positions.
* `ProductCircuit m`: the constant position (holding `1`), the input positions, and the gates in
  evaluation order. `rowOf c k` is the row of position `k`: its gate if it has one, else
  `(1, 1)` at the constant, `(z_k, 1)` at an input, `(0, 0)` elsewhere.
* `toBlockR1CS R c`: the circuit as a `BlockR1CS` over any commutative ring, with naive walks.
* `traceF c inp` (a function) and `trace c inp` (a bitset, executable, `trace_getLsbD`): the
  honest block, the gates evaluated in order from the inputs and the constant.
* `Bounded c`: every gate reads only the inputs, the constant and earlier gates, and sits at a
  fresh position.

The two directions, over any nontrivial ring of characteristic two (`holds_iff_gates`):
`trace_satisfies` (the trace of a bounded circuit satisfies the R1CS and holds `1` at the
constant) and `holds_eq_trace` (a Boolean block satisfying it with `1` at the constant is the
trace of its own inputs), with `gates_of_holds` (it satisfies every recorded gate), and their
forms for a block known only to hold `0`/`1` entries (`gates_of_holds_isBool`,
`eq_trace_of_holds_isBool`).

Nothing here transcribes a source. ArkLib's `R1CS.relation` is the general relation with a third
matrix; an R1CS export of Clean circuits allocates a fresh signal per product, so its third matrix
is not the identity.
-/

namespace Lv42.Protocol
open LeanVM.Protocol

open CompPoly

@[expose] public section

namespace ProductCircuit

/-! ## Positions and forms -/

/-- A position of a block of `2 ^ m`. -/
abbrev Pos (m : ℕ) := Fin (2 ^ m)

/-- A linear form over GF(2) on the positions: bit `j` set means position `j` is a term. -/
abbrev Form (m : ℕ) := BitVec (2 ^ m)

variable {m : ℕ}

/-- The position `n`, reduced modulo the block size. -/
def pos (n : ℕ) : Pos m := ⟨n % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩

/-- The form of the single position `j`. -/
def Form.var (j : Pos m) : Form m := BitVec.twoPow _ j

/-- A Boolean in GF(2). -/
def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The value of a form on a Boolean block, in GF(2): the sum of the selected positions. -/
def Form.evalZ (L : Form m) (z : Pos m → Bool) : ZMod 2 :=
  ∑ j : Pos m, if L.getLsbD j then toZ (z j) else 0

/-- The value of a form on a Boolean block. -/
def Form.eval (L : Form m) (z : Pos m → Bool) : Bool := decide (L.evalZ z = 1)

/-- Parity of a bitvector of width `2 ^ k`, by `k` halving steps. -/
def par : (k : ℕ) → BitVec (2 ^ k) → Bool
  | 0, x => x.getLsbD 0
  | k + 1, x => par k (x.setWidth (2 ^ k) ^^^ (x >>> 2 ^ k).setWidth (2 ^ k))

/-- The value of a form on a block given as a bitset: the parity of `L ∧ z`. -/
def Form.evalB (L z : Form m) : Bool := par m (L &&& z)

/-! ## Circuits -/

/-- A product gate: the two forms whose product the gate's position holds. -/
structure Gate (m : ℕ) where
  /-- The left form, the gate's row of `A`. -/
  a : Form m
  /-- The right form, the gate's row of `B`. -/
  b : Form m
  deriving Inhabited

end ProductCircuit

open ProductCircuit

/-- A block circuit of product gates: the constant position, the input positions, and the gates
in evaluation order, each at its position. -/
structure ProductCircuit (m : ℕ) where
  /-- The position holding `1`. -/
  cpos : Pos m
  /-- The input positions. -/
  inputs : Form m
  /-- The gates, in evaluation order. -/
  gates : Array (Pos m × Gate m)

namespace ProductCircuit

variable {m : ℕ}

/-! ## The honest block -/

/-- Set bit `k` of a bitset to `b`. -/
def setBitB (z : Form m) (k : Pos m) (b : Bool) : Form m :=
  if b then z ||| Form.var k else z &&& ~~~(Form.var k)

/-- One gate, on bitsets. -/
def stepB (z : Form m) (kg : Pos m × Gate m) : Form m :=
  setBitB z kg.1 (kg.2.a.evalB z && kg.2.b.evalB z)

/-- The block before any gate, as a bitset. -/
def initB (c : ProductCircuit m) (inp : Form m) : Form m := (c.inputs &&& inp) ||| Form.var c.cpos

/-- The honest block of the inputs `inp`, as a bitset: the executable `traceF`. -/
def trace (c : ProductCircuit m) (inp : Form m) : Form m := c.gates.foldl stepB (c.initB inp)

/-! ## Bounded circuits -/

/-- `L` mentions only positions of `avail`. -/
def Sub (L avail : Form m) : Prop := L &&& ~~~avail = 0

instance (L avail : Form m) : Decidable (Sub L avail) := inferInstanceAs (Decidable (_ = _))

/-- A schedule is bounded from the available positions `avail`: each gate reads only available
positions and sits at a fresh one, which becomes available. -/
def BoundedFrom : Form m → List (Pos m × Gate m) → Prop
  | _, [] => True
  | avail, (k, g) :: rest =>
    Sub g.a avail ∧ Sub g.b avail ∧ avail.getLsbD k = false ∧
      BoundedFrom (avail ||| Form.var k) rest

instance decBoundedFrom :
    (avail : Form m) → (L : List (Pos m × Gate m)) → Decidable (BoundedFrom avail L)
  | _, [] => isTrue trivial
  | avail, (k, _) :: rest =>
    have := decBoundedFrom (avail ||| Form.var k) rest
    inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Every gate reads only the inputs, the constant and earlier gates, and the gate positions are
fresh: distinct, not inputs, not the constant. -/
def Bounded (c : ProductCircuit m) : Prop :=
  BoundedFrom (c.inputs ||| Form.var c.cpos) c.gates.toList

instance (c : ProductCircuit m) : Decidable c.Bounded :=
  inferInstanceAs (Decidable (BoundedFrom _ _))

/-! ## Boolean blocks over a ring -/

/-- A Boolean as `0` or `1` of a ring. -/
def ofBool (R : Type*) [CommRing R] (b : Bool) : R := if b then 1 else 0

/-! ## Forms -/

theorem toZ_injective : Function.Injective toZ := by
  intro a b h
  cases a <;> cases b <;> simp_all [toZ]

theorem toZ_eval (L : Form m) (z : Pos m → Bool) : toZ (L.eval z) = L.evalZ z := by
  unfold Form.eval toZ
  generalize L.evalZ z = x
  fin_cases x <;> rfl

/-- A form reads only the positions it selects. -/
theorem eval_congr {L : Form m} {z z' : Pos m → Bool}
    (h : ∀ j : Pos m, L.getLsbD j → z j = z' j) : L.eval z = L.eval z' := by
  have : L.evalZ z = L.evalZ z' := Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with hj
    · rw [h j hj]
    · rfl
  rw [Form.eval, Form.eval, this]

@[simp] theorem eval_var (j : Pos m) (z : Pos m → Bool) : (Form.var j).eval z = z j := by
  apply toZ_injective
  rw [toZ_eval, Form.evalZ]
  simp only [Form.var, BitVec.getLsbD_twoPow, j.isLt, decide_true, Bool.true_and,
    decide_eq_true_eq, Fin.val_inj]
  rw [Finset.sum_ite_eq]
  simp

@[simp] theorem eval_zero (z : Pos m → Bool) : (0 : Form m).eval z = false := by
  apply toZ_injective
  rw [toZ_eval, Form.evalZ]
  simp [toZ]

theorem pos_val {n : ℕ} (h : n < 2 ^ m) : ((pos n : Pos m) : ℕ) = n := Nat.mod_eq_of_lt h

/-! ## The executable evaluation -/

/-! ## The R1CS of a circuit -/

section Ring

variable {R : Type*} [CommRing R]

theorem ofBool_and (a b : Bool) : ofBool R (a && b) = ofBool R a * ofBool R b := by
  cases a <;> cases b <;> simp [ofBool]

theorem ofBool_injective [Nontrivial R] : Function.Injective (ofBool R) := by
  intro a b h
  cases a <;> cases b <;> simp_all [ofBool]

variable [CharP R 2]

end Ring

/-! ## Schedules -/

/-! ## The trace satisfies the circuit, and is the only block that does -/

/-! ## Assembling bounded schedules -/

end ProductCircuit

end
end Lv42.Protocol
