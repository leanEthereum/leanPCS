module

public import LeanPcs.Zk.Step.RunIdealSeed
public import LeanPcs.Zk.Step.RunIdealOpening
public import LeanPcs.Zk.Step.RunIdealDriver
public import LeanPcs.Zk.Step.RunIdealPlant

/-!
# The run against the ideal opening: events, traces and terms

What the comparison of the Merkle-lazy run on the honest table with the ideal opening (`run_le_ideal`,
`LeanPcs.Zk.Masked.Step.RunIdeal`) reads that is not of the layout.

* `prEvent_pure_of_not`, `prEvent_bind_le_add2`: events after draws.
* `map_runTrace_query`: traces.
* `announce_mem_attempt`: the histories of the strategy.
* `attErr`: the error of the opening after `plant`.
* `fresh_terms_le`, `fresh_tail`: the terms of the steps are within the freshness term.
-/

open LeanPCS

@[expose] public section

open Security

namespace LeanPcs.Zk

open Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier LeanPcs.Protocol.Rpm
open LeanPCS.Spec.Prover (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events after draws -/

/-- An event that does not hold has probability zero. -/
theorem prEvent_pure_of_not {P : Prop} (h : ¬P) : Pr{let b ← (pure P : ProbComp Prop)}[b] = 0 := by
  have h0 := prEvent_eq_zero_of_forall_mem_support (pure P : ProbComp Prop) (fun b ↦ b)
    fun a ha ↦ by
      simp only [support_pure, Set.mem_singleton_iff] at ha
      subst ha
      exact h
  simpa only [id_map'] using h0

/-! ## Traces -/

section Trace

variable {Q σ α β : Type} {A : Q → Type}

/-- A function of the run with its trace, after the first move. -/
theorem map_runTrace_query (env : (q : Q) → StateT σ ProbComp (A q)) (q : Q)
    (k : A q → Rpm.Free Q A α) (s : σ) (ev : Rpm.Free.Trace Q A σ × α → β) :
    ev <$> (Rpm.Free.query q k).runTrace env s =
      (env q).run s >>= fun z ↦
        (fun y ↦ ev (⟨q, z⟩ :: y.1, y.2)) <$> (k z.1).runTrace env z.2 := by
  rw [Rpm.Free.runTrace_query, map_bind]
  simp only [Functor.map_map]

end Trace

/-! ## The histories of the strategy -/

section Shape

variable {n : Nat}

/-- The answer to `announce` in a history of one answer to `announce` and moves of the script. -/
theorem announce_mem_attempt {x : Vector E n × E} {r : Option (Vector E n × E)} {hh : History}
    (h : (⟨.announce, some x⟩ : (q : GMove n) × q.Answer) ∈
      (⟨.announce, r⟩ : (q : GMove n) × q.Answer) :: liftHistory hh) :
    r = some x := by
  rcases List.mem_cons.mp h with he | he
  · exact (eq_of_heq (Sigma.mk.inj he).2).symm
  · obtain ⟨y, -, hy⟩ := List.mem_map.mp he
    exact nomatch (Sigma.mk.inj hy).1

end Shape

/-! ## The opening -/

/-- **The error of the opening after `plant`** from states of size `N`, for a distinguisher that
chooses its point in at most `Q₂` calls: the terms of `announce_step_proved` and
`opening_step_proved`. -/
noncomputable def attErr (N Q₂ : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (announceErr N Q₂) +
    (ENNReal.ofReal (openErr (N + Q₂ + openCost)) + ENNReal.ofReal grindError)

/-! ## The masks drawn -/

/-- A pointwise split of an event computed after a draw into two survives the draw. -/
theorem prEvent_bind_le_add2 {α : Type} (mx : ProbComp α) (f g k : α → ProbComp Prop)
    (h : ∀ a, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b] + Pr{let b ← k a}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] + Pr{let b ← mx >>= k}[b] := by
  have h' := prEvent_bind_le_add_of_forall_le mx f g k (fun b ↦ b) (fun b ↦ b) (fun b ↦ b)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

/-! ## The terms -/

theorem invErr_nonneg (N M : Nat) : 0 ≤ invErr N M := by unfold invErr; positivity

theorem plantErr_nonneg (N : Nat) : 0 ≤ plantErr N := invErr_nonneg _ _

theorem announceErr_nonneg (N Q₂ : Nat) : 0 ≤ announceErr N Q₂ := invErr_nonneg _ _

theorem hitErr_nonneg (N Q₂ : Nat) : 0 ≤ hitErr N Q₂ := by unfold hitErr; positivity

theorem openErr_nonneg (N : Nat) : 0 ≤ openErr N := by unfold openErr; positivity

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 600 in
/-- The terms of the steps are within the freshness term, as an inequality of real numbers. -/
theorem fresh_terms_real (q q₁ q₂ : ℝ) (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (hq : q₁ + q₂ ≤ q)
    (hs : q + 2 ^ 34 ≤ 2 ^ 191) :
    (q₁ + q₂ + 2 ^ 34) / 2 ^ 192 +
      ((q₂ + 2 ^ 10) / 2 ^ 192 +
        (q₂ + 2 ^ 10) * (2 * (q₁ + 2 ^ 32) + 2 * (q₂ + 2 ^ 10) + 3) / 2 ^ 512) +
      (q₁ + 2 ^ 32 + q₂ + 2 ^ 10 + 2 ^ 40) / 2 ^ 380 +
      (2 ^ 32 / 2 ^ 192 + 2 ^ 32 * (2 * q₁ + 2 * 2 ^ 32 + 3) / 2 ^ 512) +
      (q / 2 ^ 192 + q * (2 * q + 3) / 2 ^ 512) ≤
    (q + 2 ^ 34) / 2 ^ 191 + (q + 2 ^ 36) / 2 ^ 309 + q₂ / 2 ^ 192 := by
  have hq0 : 0 ≤ q := le_trans (add_nonneg h₁ h₂) hq
  have hB : (q₂ + 2 ^ 10) * (2 * (q₁ + 2 ^ 32) + 2 * (q₂ + 2 ^ 10) + 3) / 2 ^ 512 ≤
      (q₂ + 2 ^ 10) * 2 ^ 193 / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have hD : q * (2 * q + 3) / 2 ^ 512 ≤ q * 2 ^ 193 / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hq0) (by positivity)
  have hE : (2 : ℝ) ^ 32 * (2 * q₁ + 2 * 2 ^ 32 + 3) / 2 ^ 512 ≤ 2 ^ 32 * 2 ^ 193 / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  linarith

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 600 in
/-- **The terms of the steps are within the freshness term**, for a distinguisher of at most `Q`
calls, `Q₁` of them in its choice and `Q₂` for its point, where the first part of the freshness
term is below one. -/
theorem fresh_terms_le {Q Q₁ Q₂ : Nat} (hQ : Q₁ + Q₂ ≤ Q) (hsmall : Q + 2 ^ 34 ≤ 2 ^ 191) :
    hitErr Q₁ Q₂ + (announceErr (Q₁ + plantCost) Q₂ + openErr (Q₁ + plantCost + Q₂ + openCost)) +
      plantErr Q₁ + ((Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512) ≤
    freshError Q + (Q₂ : ℝ) / 2 ^ 192 := by
  have hq : (Q₁ : ℝ) + Q₂ ≤ Q := by exact_mod_cast hQ
  have hs : (Q : ℝ) + 2 ^ 34 ≤ 2 ^ 191 := by exact_mod_cast hsmall
  have h := fresh_terms_real Q Q₁ Q₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq hs
  simp only [hitErr, announceErr, invErr, openErr, plantErr, freshError, plantCost, openCost]
  push_cast
  linarith

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 600 in
/-- **The part of the freshness term that the distinguisher's choice pays**, `tail`, and the rest,
which is not negative and holds the terms of the steps, where the first part of the freshness
term is below one. -/
theorem fresh_tail {Q : Nat} (hsmall : Q + 2 ^ 34 ≤ 2 ^ 191) :
    ∃ tail : ℝ, 0 ≤ tail ∧ 0 ≤ freshError Q - tail ∧
      (∀ Q₁ Q₂ : Nat, Q₁ + Q₂ ≤ Q →
        hitErr Q₁ Q₂ + (announceErr (Q₁ + plantCost) Q₂ +
            openErr (Q₁ + plantCost + Q₂ + openCost)) + plantErr Q₁ ≤
        freshError Q - tail + (Q₂ : ℝ) / 2 ^ 192) ∧
      ENNReal.ofReal tail =
        ENNReal.ofReal ((Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512) := by
  refine ⟨(Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512, by positivity, ?_,
    fun Q₁ Q₂ hQ ↦ ?_, rfl⟩
  · have h := fresh_terms_le (Q := Q) (Q₁ := 0) (Q₂ := 0) (Nat.zero_le _) hsmall
    have h1 := hitErr_nonneg 0 0
    have h2 := announceErr_nonneg (0 + plantCost) 0
    have h4 := openErr_nonneg (0 + plantCost + 0 + openCost)
    have h5 := plantErr_nonneg 0
    have h7 : ((0 : ℕ) : ℝ) / 2 ^ 192 = 0 := by simp
    linarith
  · have h := fresh_terms_le hQ hsmall
    linarith

end LeanPcs.Zk

end
