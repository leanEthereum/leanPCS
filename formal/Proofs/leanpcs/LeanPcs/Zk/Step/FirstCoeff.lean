module

public import LeanPcs.Zk.Step.BadSplit
public import LeanPcs.Zk.FirstMessage
import LeanVM.Prover.Mle

/-!
# A value that shifts of the secret move is uniform

What the uniformity of the first round message (`LeanPcs.Zk.Masked.Step.FirstCoeff`) reads that is not of the
layout.

* `prEvent_and_eq_some_le_of_shift` (from `sum_prEvent_and_eq_some_le`): a value that shifts of the secret move
  by every element of a finite group, the law and an event kept, takes each value with probability at most
  the event's over the order of the group.
* `tableMoves_eq_send_send`: the prover's first two moves on a table: it sends the constant coefficient of the
  first round polynomial of level `0`, then its coefficient of `X²`.
-/

@[expose] public section

open Spec.LeanPcs.Zk

namespace LeanPcs.Zk

open LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Word)
open LeanVM.Prover (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## A value that shifts of the secret move is uniform -/

section Shift

variable {Ω G : Type}

/-- **The values of a function split an event**: summed over the values, the probabilities of an
event with each value of a partial function are at most the event's. -/
theorem sum_prEvent_and_eq_some_le [Fintype G] (μ : ProbComp Ω) (R : Ω → Prop)
    (F : Ω → Option G) :
    ∑ g : G, Pr{let ω ← μ}[R ω ∧ F ω = some g] ≤ Pr{let ω ← μ}[R ω] := by
  classical
  calc ∑ g : G, Pr{let ω ← μ}[R ω ∧ F ω = some g]
      = ∑ g : G, ∑' ω, if R ω ∧ F ω = some g then Pr{let y ← μ}[y = ω] else 0 :=
        Finset.sum_congr rfl fun g _ ↦ prEvent_eq_tsum_ite μ _
    _ = ∑' ω, ∑ g : G, if R ω ∧ F ω = some g then Pr{let y ← μ}[y = ω] else 0 :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' ω, if R ω then Pr{let y ← μ}[y = ω] else 0 := by
        refine tsum_le_tsum fun ω ↦ ?_
        by_cases hR : R ω
        · simp only [hR, true_and, ↓reduceIte]
          cases F ω with
          | none => simp
          | some x => simp
        · simp [hR]
    _ = Pr{let ω ← μ}[R ω] := (prEvent_eq_tsum_ite μ R).symm

/-- **A value that shifts of the secret move is uniform.** Let `F` be a partial function of the
secret with values in a finite group. If for each `c` of the group a map of the secrets keeps
their law and the event `R`, and adds `c` to `F`, then `R` holds with `F` at a given value with
probability at most that of `R` over the order of the group. -/
theorem prEvent_and_eq_some_le_of_shift [AddGroup G] [Fintype G] (μ : ProbComp Ω) (R : Ω → Prop)
    (F : Ω → Option G)
    (hshift : ∀ c : G, ∃ m : Ω → Ω, m <$> μ =ᵈ μ ∧
      ∀ ω, (R ω ↔ R (m ω)) ∧ F (m ω) = (F ω).map (· + c))
    (g : G) :
    Pr{let ω ← μ}[R ω ∧ F ω = some g] ≤ (Fintype.card G : ℝ≥0∞)⁻¹ * Pr{let ω ← μ}[R ω] := by
  have heq : ∀ g' : G,
      Pr{let ω ← μ}[R ω ∧ F ω = some g'] = Pr{let ω ← μ}[R ω ∧ F ω = some g] := fun g' ↦ by
    obtain ⟨m, hm, hmR⟩ := hshift (-g' + g)
    refine (prEvent_congr μ _ _ fun ω ↦ ?_).trans
      ((prEvent_map μ m fun ω ↦ R ω ∧ F ω = some g).symm.trans (hm.prEvent_eq _))
    rw [(hmR ω).2, ← (hmR ω).1]
    refine and_congr_right fun _ ↦ ?_
    cases F ω with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨by rintro rfl; exact add_neg_cancel_left x g,
        fun h ↦ add_right_cancel (h.trans (add_neg_cancel_left g' g).symm)⟩
  have hsum := sum_prEvent_and_eq_some_le μ R F
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (ENNReal.mul_le_iff_le_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)).mp hsum

end Shift

/-! ## The coefficients the strategy sends first -/

/-- The message of a round of the product sumcheck: its constant coefficient, then its coefficient
of `X²`. -/
theorem wire_prodRound (st : Array E × Array E) :
    wire none (prodRound st) = [(prodRound st).headD 0, (prodRound st).getD 2 0] := by
  obtain ⟨a, b, c, h⟩ := List.length_eq_three.mp (LeanVM.Prover.length_prodRound st)
  rw [h]
  rfl

/-- **The prover's first two moves on a table**: it sends the constant coefficient of the first
round polynomial of level `0`, then its coefficient of `X²`. -/
theorem tableMoves_eq_send_send {m logInvRate : Nat} (first : Spec.LeanPcs.Level)
    (rest : List Spec.LeanPcs.Level) (hfold : first.whir.fold = LeanVM.Parameters.Whir.initialFold)
    (point : List E) (table : Vector K (2 ^ m)) :
    ∃ k : Unit → Rpm.Free (Move Word) Move.Answer Unit,
      tableMoves (first :: rest) m logInvRate point table =
        .query (.send ((prodRound (level0Fold point table [])).headD 0)) fun (_ : Unit) ↦
          .query (.send ((prodRound (level0Fold point table [])).getD 2 0)) k := by
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  obtain rfl : fold = LeanVM.Parameters.Whir.initialFold := hfold
  have hw := wire_prodRound (level0Fold point table [])
  unfold tableMoves Spec.LeanPcs.Prover.proveWhir Spec.LeanPcs.Prover.levelsA
  simp only [LeanVM.Parameters.Whir.initialFold, Spec.LeanPcs.Prover.groundFoldRounds]
  rw [show (LeanVM.Prover.basisTableA m [1] [.ood point 0], LeanVM.Prover.stackTableA m table.toArray) =
    level0Fold point table [] from rfl, hw]
  exact ⟨_, rfl⟩

end LeanPcs.Zk

end
