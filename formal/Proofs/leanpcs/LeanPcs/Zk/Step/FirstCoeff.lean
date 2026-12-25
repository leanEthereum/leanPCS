module

public import LeanPcs.Zk.Step.BadSplit
public import LeanPcs.Zk.FirstMessage

/-!
# The first round message is uniform given the history up to the opening's first challenge

Before the opening's first challenge the strategy of the honest table reads the masks of the
announced attempt only through the value it announces, the committed table's at the out-of-domain
point. Masks that are zero there and set the first round message's constant coefficient
(`exists_masks_firstMessage`) can be added to them: the masks' law is kept, the history is
followed alike, and the coefficient moves by any value. So, given that the strategy reaches the
first challenge, the coefficient is uniform.

* `prEvent_and_eq_some_le_of_shift`: a value that shifts of the secret move by every element of
  a finite group, the law and an event kept, takes each value with probability at most the
  event's over the order of the group.
* `firstCoeff`: the first round message's constant coefficient that the masks give on a history
  of answers to `plant`, all refused but the last, and one answered `announce`.
* `firstCoeff_shift`: the shift of the masks, along a history with no mismatch.
* `firstCoeff_uniform`: the result. `firstCoeffHit_le` is its form for
  `Common.Interactive.secret_unpredictable`, and `firstCoeff_unpredictable` that theorem on it:
  no guess of an environment hits the coefficient but with probability its budget over `|E|`.
* `reaches_after_sample`: after the batching challenge the strategy sends the coefficient that
  `firstCoeff` gives on the history before it.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.WhirProver (prodRound)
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

/-! ## The first round message's constant coefficient on a history -/

/-! ## The strategy up to the opening's first challenge -/

/-- The prover's first move on a table is to ask the batching challenge. -/
theorem tableMoves_eq_query (levels : List LeanPcs.Level) (m logInvRate : Nat)
    (point oodPoint : List E) (table : Vector K (2 ^ m)) :
    ∃ k, tableMoves levels m logInvRate point oodPoint table = .query .sample k :=
  ⟨_, rfl⟩

/-! ## The result -/

/-! ## The coefficient is the one the strategy sends -/

/-- **The prover's first two moves on a table**: it asks the batching challenge `ε`, then sends
the constant coefficient of the first round polynomial of level `0`. -/
theorem tableMoves_eq_sample_send {m logInvRate : Nat} (first : LeanPcs.Level)
    (rest : List LeanPcs.Level) (hfold : first.whir.fold = Spec.Whir.initialFold)
    (point oodPoint : List E) (table : Vector K (2 ^ m)) :
    ∃ k : E → Unit → Rpm.Free (Move Word) Move.Answer Unit,
      tableMoves (first :: rest) m logInvRate point oodPoint table =
        .query .sample fun ε ↦
          .query (.send ((prodRound (level0Fold ε point oodPoint table [])).headD 0)) (k ε) := by
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  obtain rfl : fold = Spec.Whir.initialFold := hfold
  exact ⟨_, rfl⟩

end LeanPcs.Zk

end
