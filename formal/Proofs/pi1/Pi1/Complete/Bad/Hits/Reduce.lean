-- New here: the degenerate challenges' bound from the binding of the bus draw to the honest trace.
module

public import Pi1.Complete.Bad.Hits.Sets

/-!
# The degenerate challenges' bound from the binding

On an outcome of the experiment against the lazily sampled permutation, a choice in scope with degenerate challenges
at the final edges' function leaves a bad edge (`hits_of_binding`), given what the run's edges say of the honest
draws:

* **`PointQueried Col`**: the honest point draw's `t` is the first challenge of an edge's output whose input keeps
  the capacity of an older edge's output (the last block of the point message's sponge chain), unless the edges
  hold a collision;
* **`BusBound bind Col`**: the honest bus draw's `[c, β]` are the first two challenges of an edge's output whose input
  is the block of a `120`-byte message, and the older edges bind its root to the honest trace (`bind`), unless the
  edges hold a collision (`SomeBad (Col deployment)`: the binding argument's events, e.g. two of `C1`'s trees with one
  root, a root drawn after the bus draw, a capacity reached by an inverse call);
* **`PulledSmall`**: the honest trace has fewer than `2^30` pulled tuples, and `tDigits ≤ 26`, at the deployed
  shapes.

The collisions' count, and the point draw's (`L · 2^1088`), grow with the edges (`SparseLen (Col d) (· * k)`), so
their charge is quadratic: **`badBound_of_binding`**: `BadBound (Degenerate Core.BadT) (badBoundCol (k + 2^1088))`,
`badBoundCol k Q = badBound Q + (Q + 2^34)² · k / 2^1599`.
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
output whose input is the block of a `120`-byte message whose root the older edges bind to the honest trace, unless
the edges hold a collision. -/
def BusBound (bind : PermutationEdges KeccakState → Spec.Bytes → Option Trace) (Col : Deployment → EdgeBad) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : CompletenessAdversary) (Q : Nat),
    Within adversary Q → Q < 2 ^ 200 → ∀ r ∈ support (simI deployment adversary),
      r.1.choice.Valid deployment → ∀ trace bus, busAt (gOf r.2) deployment r.1.choice = some (trace, bus) →
        SomeBad (Col deployment) r.2 ∨ ∃ A x y E', r.2 = A ++ (x, y) :: E' ∧ x = blockOf (blockData 120 x) ∧
          (∃ trace', bind E' (blockData 120 x) = some trace' ∧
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

/-- **The degenerate challenges leave a bad edge**: a `β` or `t` edge, or a collision. -/
theorem hits_of_binding {bind : PermutationEdges KeccakState → Spec.Bytes → Option Trace}
    {Col : Deployment → EdgeBad} (hbus : BusBound bind Col) (hpt : PointQueried Col) (hsmall : PulledSmall) :
    HitsD (Degenerate Core.BadT) fun d E x y ↦ BetaTEdge bind d E x y ∨ Col d E x y := by
  intro deployment hd adversary Q hQ hQs r hr hv hbad
  obtain ⟨hT, hP⟩ := hsmall deployment hd
  rcases hbad with ⟨trace, bus, hb, hB⟩ | ⟨t, ht, hBt⟩
  · rcases hbus deployment hd adversary Q hQ hQs r hr hv trace bus hb with hc | ⟨A, x, y, E', hr2, hx, hbind, hy⟩
    · exact SomeBad.mono (fun _ _ _ h ↦ Or.inr h) hc
    · obtain ⟨trace', hbind, hbeq⟩ := hbind
      rw [hr2]
      refine someBad_of_split A (Or.inl (Or.inl ⟨hx, trace', hbind, ?_⟩))
      rw [hy, hbeq]
      exact mem_betaPairs (hP r.1.choice hv trace (busAt_trace hb)) hB
  · rcases hpt deployment hd adversary Q hQ hQs r hr hv t ht with hc | ⟨A, x, y, E', hr2, hx, hy⟩
    · exact SomeBad.mono (fun _ _ _ h ↦ Or.inr h) hc
    rw [hr2]
    refine someBad_of_split A (Or.inl (Or.inr ⟨hx, ?_⟩))
    rw [hy]
    exact mem_tPoints hT hBt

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

/-- **The degenerate challenges' bound from the binding**: the bus draw bound to the honest trace up to collisions
whose count grows by `k` an edge, the point draw queried, the honest trace small, and the experiment's calls at most
`Q + C`, `C ≤ 2^34`. -/
theorem badBound_of_binding {bind : PermutationEdges KeccakState → Spec.Bytes → Option Trace}
    {Col : Deployment → EdgeBad} {k C : ℕ} (hcol : ∀ d, SparseLen (Col d) fun L ↦ L * k) (hC : C ≤ 2 ^ 34)
    (hcost : ExpCost C) (hbus : BusBound bind Col) (hpt : PointQueried Col) (hsmall : PulledSmall) :
    BadBound (Degenerate Core.BadT) (badBoundCol (k + 2 ^ 1088)) := by
  intro deployment hd adversary Q hQ hQs
  refine le_trans ?_ (fresh_le_badBoundCol (Q := Q) (k := k + 2 ^ 1088) hC)
  refine le_trans (LeanPcs.Zk.prEvent_mono_of_support _ _ _ fun r hr h ↦
    hits_of_binding hbus hpt hsmall deployment hd adversary Q hQ hQs r hr h.1 h.2) ?_
  have hB : SparseLen (fun E x y ↦ BetaTEdge bind deployment E x y ∨ Col deployment E x y)
      fun L ↦ 2 ^ 1439 + L * (k + 2 ^ 1088) :=
    ((sparse_betaT bind deployment).or (hcol deployment)).mono fun L ↦ le_of_eq (by ring)
  have hmono : Monotone fun L ↦ 2 ^ 1439 + L * (k + 2 ^ 1088) :=
    fun a b h ↦ Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  refine Pr_someBad_le_len hB hmono _ (hcost deployment hd adversary Q hQ) [] ?_ (fun h ↦ h)
  have : (2 : ℕ) ^ 200 + 2 ^ 34 < 2 ^ 255 := by norm_num
  simp only [List.length_nil, zero_add]
  omega

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.hits_of_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.hits_of_binding

/-- info: 'Pi1.Complete.Bad.badBound_of_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.badBound_of_binding
