module

public import Spec.Pi1.Verifier
public import Pi1.Proof.Parts.Tail

/-!
# The bus's weights on the stacks

A form of the bus is a constant and a coefficient on each read. A read is a column of a stack at a point, and its
value is the column's words against the point's weight. So a form puts a weight on each word of each stack
(`formWeight`). `Bus.weights` gives each stack's weight at the point `r` of the joint sumcheck, with each stack
extended by zero.

* **`WeightsEq`** says that on `E` `Bus.weights` is the multilinear extension at `r` of each stack's `formWeight`, if
  the reads fit `r` (`ReadsFit`).
* **`CombineEq`** says that on `E` the form of `Bus.combine` has the value of the `ρ` batch of the pairs' extensions
  and the bytecode's read (`formValue`), at any words of the stacks.
-/

@[expose] public section

namespace Pi1.Statement

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The weight that a point puts on word `i` of its column. -/
def pointWeight : Point E → ℕ → E
  | .eq p, i => eqAt p i
  | .sum, _ => 1

/-- **The weight of a form on word `x` of stack `g`.** Each read of a column of stack `g` puts its coefficient times
its point's weight on the column's words. -/
def formWeight (bus : Bus E) (form : Aff E) (g x : ℕ) : E :=
  (form.terms.map fun (j, k) ↦
    let read := bus.reads[j]!
    if read.column.stack = g ∧ read.column.offset ≤ x ∧ x < read.column.offset + 2 ^ read.column.vars then
      k * pointWeight (bus.points.getD read.point .sum) (x - read.column.offset)
    else 0).sum

/-- **The reads of a form fit the point `r`.** Each read's column is in a stack `g < 3`, aligned to its size inside the
first `2^|r|` words, and its point gives one coordinate to each variable of the column. -/
def ReadsFit (bus : Bus E) (form : Aff E) (r : List E) : Prop :=
  ∀ jk ∈ form.terms, jk.1 < bus.reads.size ∧ bus.reads[jk.1]!.point < bus.points.size ∧
    bus.reads[jk.1]!.column.stack < 3 ∧ 2 ^ bus.reads[jk.1]!.column.vars ∣ bus.reads[jk.1]!.column.offset ∧
    bus.reads[jk.1]!.column.offset + 2 ^ bus.reads[jk.1]!.column.vars ≤ 2 ^ r.length ∧
    ∀ p, bus.points.getD bus.reads[jk.1]!.point .sum = .eq p → p.length = bus.reads[jk.1]!.column.vars

/-- **The verifier's stack weights are the form's weights at `r`.** On `E`, `Bus.weights` gives for each stack the
multilinear extension of `formWeight` at `r`. -/
def WeightsEq : Prop :=
  ∀ {m : Type → Type} [Monad m] [LawfulMonad m] (bus : Bus E) (form : Aff E) (r : List E), ReadsFit bus form r →
    (Bus.weights bus form r : Spec.Transcript.ChannelM m (List E)) =
      pure ((List.range 3).map fun g ↦ rowValue (formWeight bus form g) r)

/-- The value of read `j` at the stacks `S`, its column's words against its point's weight. -/
def readValue (bus : Bus E) (S : ℕ → ℕ → E) (j : ℕ) : E :=
  let read := bus.reads[j]!
  ∑ i ∈ range (2 ^ read.column.vars),
    pointWeight (bus.points.getD read.point .sum) i * S read.column.stack (read.column.offset + i)

/-- **The value of a form** at the stacks `S`. -/
def formValue (bus : Bus E) (form : Aff E) (S : ℕ → ℕ → E) : E :=
  form.constant + (form.terms.map fun (j, k) ↦ k * readValue bus S j).sum

/-- The value of pair `s`'s left form (`side = 0`) or right form at the stacks `S`, and `0` past the last pair. -/
def pairForm (bus : Bus E) (S : ℕ → ℕ → E) (side s : ℕ) : E :=
  match bus.pairs[s]? with
  | some (x, y) => formValue bus (if side = 0 then x else y) S
  | none => 0

/-- **The combined form is the batch of the pairs.** If the bus has at most `2^7` pairs that read only its own reads
at its own points,
then on `E` `Bus.combine` adds the bytecode's read and gives a form whose value at any stacks is
`ρ X̃(r_b, 0) + ρ² X̃(r_b, 1) + ρ³ (a_0 Ỹ(r_b, 0) + a_1 Ỹ(r_b, 1)) + ρ⁴ bc(p_bc)`. -/
def CombineEq : Prop :=
  ∀ {m : Type → Type} [Monad m] [LawfulMonad m] (bus : Bus E) (rb a : List E) (rho : E) (bytecode : Column)
    (point : List E) (S : ℕ → ℕ → E), bus.pairs.size ≤ 2 ^ 7 → rb.length = 6 →
    (∀ p ∈ bus.pairs.toList, ∀ jk ∈ p.1.terms ++ p.2.terms,
      jk.1 < bus.reads.size ∧ bus.reads[jk.1]!.point < bus.points.size) →
    ∃ form : Aff E, ∃ bus' : Bus E,
      (Bus.combine bus rb a rho bytecode point : Spec.Transcript.ChannelM m (Aff E × Bus E)) = pure (form, bus') ∧
      bus' = ⟨bus.points.push (.eq point), bus.reads.push ⟨bytecode, bus.points.size⟩, bus.pairs⟩ ∧
      formValue bus' form S =
        rho * Tail.pairValue (pairForm bus S 0) rb 0 + rho ^ 2 * Tail.pairValue (pairForm bus S 0) rb 1 +
          rho ^ 3 * (a.getD 0 0 * Tail.pairValue (pairForm bus S 1) rb 0 +
            a.getD 1 0 * Tail.pairValue (pairForm bus S 1) rb 1) +
          rho ^ 4 * ∑ i ∈ range (2 ^ bytecode.vars), eqAt point i * S bytecode.stack (bytecode.offset + i)

end Pi1.Statement

end
