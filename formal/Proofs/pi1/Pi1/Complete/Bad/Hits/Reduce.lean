-- New here: the degenerate challenges' bound from the binding of the bus draw to the honest trace.
module

public import Pi1.Complete.Bad.Hits.Sets

/-!
# What the run's edges say of the honest draws

On an outcome of the experiment against the lazily sampled permutation, the statements a degenerate choice's bad edge
comes from (their use: `Pi1.Complete.Final`):

* **`PointQueried Col`**: the honest point draw's `t` is the first challenge of an edge's output whose input keeps
  the capacity of an older edge's output (the last block of the point message's sponge chain), unless the edges
  hold a collision;
* **`BusBound bind Col`**: the honest bus draw's `[c, β]` are the first two challenges of an edge's output whose input
  is the block of a `120`-byte message, and the older edges bind it at the deployment to a trace with the honest
  trace's degenerate `β`s (`bind`), unless the edges hold a collision (`SomeBad (Col deployment)`);
* **`PulledSmall`**: the honest trace has fewer than `2^30` pulled tuples, and `tDigits ≤ 26`, at the deployed
  shapes.

A bad edge's count may grow with the edges (`SparseLen (Col d) (· * k)`), so its charge is quadratic: `badBoundCol k Q =
badBound Q + (Q + 2^34)² · k / 2^1599` (**`fresh_le_badBoundCol`**).
-/

@[expose] public section

set_option exponentiation.threshold 2048

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM.Semantics LeanPcs.Complete
open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open scoped ENNReal

/-- **An edge in the edges**, with the edges older than it, is bad if it is in the set. -/
theorem someBad_of_split {B : EdgeBad} {x y : KeccakState} {E' : PermutationEdges KeccakState} :
    ∀ (A : PermutationEdges KeccakState), B E' x y → SomeBad B (A ++ (x, y) :: E')
  | [], h => Or.inl h
  | (_, _) :: A, h => Or.inr (someBad_of_split A h)

/-- A bad edge of a smaller set is one of a larger set. -/
theorem SomeBad.mono {B C : EdgeBad} (h : ∀ E x y, B E x y → C E x y) :
    ∀ {F : PermutationEdges KeccakState}, SomeBad B F → SomeBad C F
  | [], hF => hF
  | (_, _) :: _, hF => hF.imp (h _ _ _) (SomeBad.mono h)

/-- **The honest point draw is an edge's**: its `t` is the first challenge of an edge's output whose input keeps
the capacity of an older edge's output (the last call of the point message's sponge, twelve blocks), unless the
edges hold a collision (`SomeBad (Col deployment)`: e.g. the chain's last input reached before the call before it,
by an inverse call or a capacity hit). -/
def PointQueried (Col : Deployment → EdgeBad) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : CompletenessAdversary) (Q : Nat),
    Within adversary Q → Q < 2 ^ 200 → ∀ r ∈ support (simI deployment adversary),
      r.1.choice.Valid deployment → ∀ t, pointAt (gOf r.2) deployment r.1.choice = some t →
        SomeBad (Col deployment) r.2 ∨
          ∃ A x y E', r.2 = A ++ (x, y) :: E' ∧ (∃ e ∈ E', capOf x = capOf e.2) ∧ chalsOfState 1 y = [t]

/-- **The honest bus draw is bound to the honest trace**: its `[c, β]` are the first two challenges of an edge's
output whose input is the block of a `120`-byte message the older edges bind at the deployment to a trace with the
honest trace's degenerate `β`s, unless the edges hold a collision. -/
def BusBound (bind : Deployment → PermutationEdges KeccakState → Spec.Bytes → Option Trace) (Col : Deployment → EdgeBad) :
    Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : CompletenessAdversary) (Q : Nat),
    Within adversary Q → Q < 2 ^ 200 → ∀ r ∈ support (simI deployment adversary),
      r.1.choice.Valid deployment → ∀ trace bus, busAt (gOf r.2) deployment r.1.choice = some (trace, bus) →
        SomeBad (Col deployment) r.2 ∨ ∃ A x y E', r.2 = A ++ (x, y) :: E' ∧ x = blockOf (blockData 120 x) ∧
          (∃ trace', bind deployment E' (blockData 120 x) = some trace' ∧
            betaPairs trace' deployment.program = betaPairs trace deployment.program) ∧
          chalsOfState 2 y = [bus.getD 0 0, bus.getD 1 0]

/-- **The honest trace is small** at the deployed shapes: fewer than `2^30` pulled tuples, and `tDigits ≤ 26`. -/
def PulledSmall : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → Core.tDigits deployment.shape ≤ 26 ∧
    ∀ choice : CompletenessChoice, choice.Valid deployment → ∀ trace, traceAt deployment choice = some trace →
      (Core.pulledTuples trace deployment.program).length + 1 ≤ 2 ^ 30

/-- **A degenerate choice leaves a bad edge**, the bad edges of the deployment. -/
def HitsD (Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop)
    (B : Deployment → EdgeBad) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : CompletenessAdversary) (Q : Nat),
    Within adversary Q → Q < 2 ^ 200 → ∀ r ∈ support (simI deployment adversary),
      r.1.choice.Valid deployment → Bad (gOf r.2) deployment r.1.choice → SomeBad (B deployment) r.2

/-- The bus draw's trace is the honest trace. -/
theorem busAt_trace {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}
    {trace : Trace} {bus : List E} (h : busAt g deployment choice = some (trace, bus)) :
    traceAt deployment choice = some trace := by
  unfold busAt at h
  cases ht : traceAt deployment choice with
  | none => simp [ht] at h
  | some trace' =>
    simp only [ht, Option.bind_eq_bind, Option.bind_some] at h
    cases hs : startAt g deployment choice trace' with
    | none => simp [hs] at h
    | some s =>
      simp only [hs, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1]

/-- **The degenerate challenges' bound with collisions**: `badBound Q` and the collisions' quadratic charge. -/
def badBoundCol (k : ℕ) (Q : Nat) : ℚ := badBound Q + ((Q : ℚ) + 2 ^ 34) ^ 2 * k / 2 ^ 1599

/-- The fresh edges' bound with collisions at `Q + C` calls is `badBoundCol k Q`. -/
theorem fresh_le_badBoundCol {Q C k : ℕ} (hC : C ≤ 2 ^ 34) :
    ((Q + C : ℕ) : ℝ≥0∞) * (((2 ^ 1439 + (0 + (Q + C)) * k : ℕ) : ℝ≥0∞) / 2 ^ 1599) ≤
      ENNReal.ofReal (badBoundCol k Q) := by
  have h1 := fresh_le_badBound (Q := Q) (C := C) (b := 2 ^ 1439) le_rfl hC
  have hQC : ((Q + C : ℕ) : ℝ≥0∞) ≤ ((Q + 2 ^ 34 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.add_le_add_left hC Q
  rw [show ((2 ^ 1439 + (0 + (Q + C)) * k : ℕ) : ℝ≥0∞) =
      ((2 ^ 1439 : ℕ) : ℝ≥0∞) + (((0 + (Q + C)) * k : ℕ) : ℝ≥0∞) from Nat.cast_add _ _, ENNReal.add_div, mul_add]
  unfold badBoundCol
  have h0 : (0 : ℝ) ≤ ((badBound Q : ℚ) : ℝ) := by unfold badBound; positivity
  have h0' : (0 : ℝ) ≤ ((((Q : ℚ) + 2 ^ 34) ^ 2 * k / 2 ^ 1599 : ℚ) : ℝ) := by positivity
  rw [Rat.cast_add, ENNReal.ofReal_add h0 h0']
  refine add_le_add (by simpa using h1) ?_
  have e : ((((((Q : ℚ) + 2 ^ 34) ^ 2 * k / 2 ^ 1599 : ℚ)) : ℝ)) =
      ((Q + 2 ^ 34 : ℕ) : ℝ) * (((Q + 2 ^ 34 : ℕ) * k : ℕ) / 2 ^ 1599 : ℝ) := by push_cast; ring
  rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  refine mul_le_mul' hQC (ENNReal.div_le_div_right ?_ _)
  rw [zero_add]
  exact_mod_cast Nat.mul_le_mul_right k (Nat.add_le_add_left hC Q)

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.fresh_le_badBoundCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.fresh_le_badBoundCol
