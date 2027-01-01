module

public import Pi2.Complete.Witness.Reads

/-!
# π2's honest witness: its ports' fingerprints

A port's fingerprint (`portFormula` of its limbs) is its public term's value (`Layout.Circuit.portValue`) when its limbs
are the public scalars it names (`fp_statement`, `fp_claimHash`) or zero (`fp_zero`).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Complete

open Spec.Field Spec.Pi2 Pi2.Circuit
open Pi2.Sound (lin3_eval lin4_eval lin5_eval)

section Fingerprints

theorem formula_linear_eval (l : Lin) (cell gammas : Nat → E) :
    (Formula.linear l).eval cell gammas = l.eval cell gammas :=
  rfl

theorem portFormula_three : portFormula (List.range 3) =
    Formula.linear ⟨[(Coeff.one, 0), (Coeff.e yE, 1), (Coeff.e (yE * yE), 2)], none⟩ := rfl

theorem portFormula_four : portFormula (List.range 4) =
    Formula.linear ⟨[(Coeff.one, 0), (Coeff.e yE, 1), (Coeff.gammaPow 1, 2), (⟨yE, 1⟩, 3)], none⟩ := rfl

theorem portFormula_five : portFormula (List.range 5) =
    Formula.linear ⟨[(Coeff.one, 0), (Coeff.e yE, 1), (Coeff.e (yE * yE), 2), (Coeff.gammaPow 1, 3), (⟨yE, 1⟩, 4)],
      none⟩ := rfl

variable {L : Layout.Circuit} {w : Nat → K} {scalars : List E} {J : Nat} (roots : Nat) (gammas : Nat → E)

theorem portValue_statement : L.portValue roots .statement =
    ⟨[(Coeff.one, 0), (Coeff.e yE, 1), (Coeff.gammaPow 1, 2), (⟨yE, 1⟩, 3)], none⟩ := rfl

theorem portValue_claimHash (i : Nat) : L.portValue roots (.claimHash i) =
    ⟨[(Coeff.one, 4 + 5 * i), (Coeff.e yE, 4 + 5 * i + 1), (Coeff.e (yE * yE), 4 + 5 * i + 2),
      (Coeff.gammaPow 1, 4 + 5 * i + 3), (⟨yE, 1⟩, 4 + 5 * i + 4)], none⟩ := rfl

/-- The statement port's fingerprint is its public term's value when its limbs are right. -/
theorem fp_statement (hs : (L.ports.getD J default).source = .statement)
    (h : ∀ l < 4, at! scalars.toArray l = kE (portLimb L w J l)) :
    (portFormula (List.range (L.ports.getD J default).source.limbs)).eval (fun x ↦ kE (portLimb L w J x)) gammas =
      (L.portValue roots (L.ports.getD J default).source).eval (at! scalars.toArray) gammas := by
  rw [hs, show Layout.Source.statement.limbs = 4 from rfl, portFormula_four, portValue_statement, formula_linear_eval,
    lin4_eval, lin4_eval, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- A claim hash port's fingerprint is its public term's value when its limbs are right. -/
theorem fp_claimHash {i : Nat} (hs : (L.ports.getD J default).source = .claimHash i)
    (h : ∀ l < 5, at! scalars.toArray (4 + 5 * i + l) = kE (portLimb L w J l)) :
    (portFormula (List.range (L.ports.getD J default).source.limbs)).eval (fun x ↦ kE (portLimb L w J x)) gammas =
      (L.portValue roots (L.ports.getD J default).source).eval (at! scalars.toArray) gammas := by
  rw [hs, show (Layout.Source.claimHash i).limbs = 5 from rfl, portFormula_five, portValue_claimHash,
    formula_linear_eval, lin5_eval, lin5_eval, ← h 0 (by decide), ← h 1 (by decide), ← h 2 (by decide),
    ← h 3 (by decide), ← h 4 (by decide)]
  rfl

/-- A zero or padding port's fingerprint is its public value when its limbs are zero. -/
theorem fp_zero (hs : (L.ports.getD J default).source = .zero ∨ (L.ports.getD J default).source = .pad)
    (h : ∀ l < 3, portLimb L w J l = 0) :
    (portFormula (List.range (L.ports.getD J default).source.limbs)).eval (fun x ↦ kE (portLimb L w J x)) gammas =
      (L.portValue roots (L.ports.getD J default).source).eval (at! scalars.toArray) gammas := by
  have hz : (portFormula (List.range 3)).eval (fun x ↦ kE (portLimb L w J x)) gammas = 0 := by
    rw [portFormula_three, formula_linear_eval, lin3_eval, h 0 (by decide), h 1 (by decide), h 2 (by decide)]
    show _ * (ofK 0 + yE * ofK 0 + yE * yE * ofK 0) = (0 : E)
    simp [show ofK (0 : K) = 0 from rfl]
  rcases hs with hs | hs <;> rw [hs] <;> exact hz.trans rfl

end Fingerprints

end Pi2.Complete

end
