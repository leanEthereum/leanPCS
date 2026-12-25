module

public import LeanPcs.Zk.Step.RunIdealSample
public import LeanPcs.Zk.Step.RunIdealOpening
public import LeanPcs.Zk.Step.RunIdealDriver
public import LeanPcs.Zk.Step.RunIdealPlant

/-!
# The run against the ideal opening

`run_le_ideal`: in the Merkle-lazy run on the honest table, after the choice of a distinguisher
of at most `Q` calls, the history has a mismatch, or the challenges of its opening are in a set
`B`, or a proof of work of the opening finds no nonce, with probability at most that of a view of
the challenges of the ideal opening (`StopView`) being in `B`, plus the freshness term and the
term of the proofs of work. It is assembled here from the steps of `RunIdealSteps.lean`:

* `evTail_of_follows`: on a history that the strategy follows, a mismatch or an opening whose
  challenges are in `B` is an event of the answers in order (`EvTail`).
* `attempt_le`: after an accepted answer to `plant`, with no edge that holds the first round
  message (`Hit`), the opening is bad with probability at most that of the ideal challenges at
  the best point and batching challenge, from `announce_step`, `sample_step`, `opening_step`.
* `strategy_le`: the attempts in turn, each `plant` against a uniform point (`plant_step`), give
  the out-of-domain point of the ideal commitment (`idealPoint`).
* `runHas_le`: the masks drawn; an edge holds the first round message rarely (`hit_le`).
* `run_le_ideal`: the distinguisher's choice (`choice_step`), and the terms (`fresh_terms_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open LeanPcs.WhirProver (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events after draws -/

/-- An event computed after a draw is bounded by an event of the draw plus a bound that holds
outside it. -/
theorem prEvent_bind_le_bad {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) (p : α → Prop)
    {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, ¬p a → Pr{let b ← f a}[b] ≤ ε) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let a ← mx}[p a] + ε := by
  have h' := prEvent_bind_le_prEvent_add_of_support mx f p (fun b ↦ b) (ε := ε)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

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

/-- A step of a trace that satisfies a predicate satisfies every weaker one. -/
theorem trace_any_mono :
    ∀ (T : Rpm.Free.Trace Q A σ) {H H' : Rpm.Free.Transcript Q A → (q : Q) → σ → A q → σ → Prop}
      (_ : ∀ τ q s r s', H τ q s r s' → H' τ q s r s') (s : σ),
      Rpm.Free.Trace.Any H s T → Rpm.Free.Trace.Any H' s T
  | [], _, _, _, _, h => h.elim
  | x :: T, H, H', hH, s, h => by
    rw [Rpm.Free.Trace.any_cons_iff] at h ⊢
    rcases h with h | h
    · exact .inl (hH _ _ _ _ _ h)
    · exact .inr (trace_any_mono T (fun τ ↦ hH (⟨x.1, x.2.1⟩ :: τ)) _ h)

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

variable {n : Nat} {data : Vector K (2 ^ n)} {B : Vector E n → List E → Level0Coins → Prop}

/-- An opening of a history after an answer to `plant`, its challenges in `B`, is one of the
history. -/
theorem openedIn_of_cons_plant {z : List E × List E} {τ : GHistory n}
    (h : OpenedIn B (⟨.plant, z⟩ :: τ)) : OpenedIn B τ := by
  obtain ⟨o, p, v, z', hmem, hB⟩ := h
  rcases List.mem_cons.mp hmem with he | he
  · exact nomatch (Sigma.mk.inj he).1
  · exact ⟨o, p, v, z', he, hB⟩

/-- The answer to `plant` in a history of one, an answer to `announce` and moves of the
script. -/
theorem plant_mem_attempt {z₀ z : List E × List E} {o : E}
    {r : Option (Vector E n × E × List E)} {hh : History}
    (h : (⟨.plant, z₀⟩ : (q : GMove n) × q.Answer) ∈
      (⟨.plant, z⟩ : (q : GMove n) × q.Answer) :: ⟨.announce o, r⟩ :: liftHistory hh) :
    z₀ = z := by
  rcases List.mem_cons.mp h with he | he
  · exact eq_of_heq (Sigma.mk.inj he).2
  · rcases List.mem_cons.mp he with he | he
    · exact nomatch (Sigma.mk.inj he).1
    · obtain ⟨y, -, hy⟩ := List.mem_map.mp he
      exact nomatch (Sigma.mk.inj hy).1

/-- The answer to `announce` in such a history. -/
theorem announce_mem_attempt {z : List E × List E} {o o' : E} {x : Vector E n × E × List E}
    {r : Option (Vector E n × E × List E)} {hh : History}
    (h : (⟨.announce o', some x⟩ : (q : GMove n) × q.Answer) ∈
      (⟨.plant, z⟩ : (q : GMove n) × q.Answer) :: ⟨.announce o, r⟩ :: liftHistory hh) :
    r = some x := by
  rcases List.mem_cons.mp h with he | he
  · exact nomatch (Sigma.mk.inj he).1
  · rcases List.mem_cons.mp he with he | he
    · exact (eq_of_heq (Sigma.mk.inj he).2).symm
    · obtain ⟨y, -, hy⟩ := List.mem_map.mp he
      exact nomatch (Sigma.mk.inj hy).1

end Shape

/-! ## One attempt -/

/-- **The error of an attempt** from states of size `N`, for a distinguisher that chooses its
point in at most `Q₂` calls: the terms of `announce_step`, `sample_step` and `opening_step`. -/
noncomputable def attErr (N Q₂ : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (announceErr N Q₂) + (ENNReal.ofReal (invErr (N + Q₂ + openCost) 1) +
    (ENNReal.ofReal (openErr (N + Q₂ + openCost + 1)) + ENNReal.ofReal grindError))

section Attempt

variable {choice : ZeroKnowledgeChoice} (hvalid : ZkValid choice.n choice.logInvRate)
  (B : Vector E choice.n → List E → Level0Coins → Prop) (G : List E → ProbComp Prop)
  {Nmax Q₂ : Nat}
  (hcalls : ∀ commitment,
    Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂)
  (hmax : ∀ (z : List E) (p : Vector E choice.n) (ε : E), Zk.hides p = true →
    Pr{let b ← idealCoins choice.logInvRate
        (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] ≤ Pr{let b ← G z}[b])

end Attempt

/-! ## The attempts in turn -/

/-- **The errors of the attempts' `plant`s**, `k` attempts from states of size `N`: that of the
first, and those of the next ones as often as a uniform point is refused. -/
noncomputable def pErr (n : Nat) : Nat → Nat → ℝ≥0∞
  | 0, _ => 0
  | k + 1, N => ENNReal.ofReal (plantErr N) +
      Pr{let u ← $ᵗ (Fin (n + 2) → E)}[¬((List.ofFn u).all fun x ↦ !inK x) = true] *
        pErr n k (N + plantCost)

/-- The out-of-domain point of the ideal commitment with one attempt more, then an event. -/
theorem idealPoint_succ_bind (m k : Nat) (g : (Fin m → E) → ProbComp Prop) :
    idealPoint m (k + 1) >>= g =
      ($ᵗ (Fin m → E)) >>= fun w ↦
        if ((List.ofFn w).all fun x ↦ !inK x) = true then g w else idealPoint m k >>= g := by
  rw [idealPoint, bind_assoc]
  refine bind_congr fun w ↦ ?_
  split_ifs
  · rw [pure_bind]
  · rfl

section Strategy

variable {choice : ZeroKnowledgeChoice} (hvalid : ZkValid choice.n choice.logInvRate)
  (B : Vector E choice.n → List E → Level0Coins → Prop) (G : List E → ProbComp Prop)
  {Nmax Q₂ : Nat}
  (hcalls : ∀ commitment,
    Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂)
  (hmax : ∀ (z : List E) (p : Vector E choice.n) (ε : E), Zk.hides p = true →
    Pr{let b ← idealCoins choice.logInvRate
        (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] ≤ Pr{let b ← G z}[b])

end Strategy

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

theorem plantErr_nonneg (N : Nat) : 0 ≤ plantErr N :=
  add_nonneg (by positivity) (invErr_nonneg _ _)

theorem announceErr_nonneg (N Q₂ : Nat) : 0 ≤ announceErr N Q₂ :=
  add_nonneg (by positivity) (invErr_nonneg _ _)

theorem hitErr_nonneg (N Q₂ : Nat) : 0 ≤ hitErr N Q₂ := by unfold hitErr; positivity

theorem openErr_nonneg (N : Nat) : 0 ≤ openErr N := by unfold openErr; positivity

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 600 in
/-- The terms of the steps are within the freshness term, as an inequality of real numbers. -/
theorem fresh_terms_real (q q₁ q₂ : ℝ) (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (hq : q₁ + q₂ ≤ q)
    (hs : q + 2 ^ 34 ≤ 2 ^ 191) :
    (q₁ + q₂ + 2 ^ 34) / 2 ^ 192 +
      (q₂ * 32 / 2 ^ 600 + ((q₂ + 2 ^ 10) / 2 ^ 192 +
        (q₂ + 2 ^ 10) * (2 * (q₁ + 2 * 2 ^ 32) + 2 * (q₂ + 2 ^ 10) + 3) / 2 ^ 512)) +
      (1 / 2 ^ 192 + 1 * (2 * (q₁ + 2 * 2 ^ 32 + q₂ + 2 ^ 10) + 2 * 1 + 3) / 2 ^ 512) +
      (q₁ + 2 * 2 ^ 32 + q₂ + 2 ^ 10 + 1 + 2 ^ 40) / 2 ^ 380 +
      ((q₁ + 2 ^ 32) / 2 ^ 315 + (2 ^ 32 / 2 ^ 192 +
        2 ^ 32 * (2 * q₁ + 2 * 2 ^ 32 + 3) / 2 ^ 512)) +
      32 / 2 ^ 128 * ((q₁ + 2 ^ 32 + 2 ^ 32) / 2 ^ 315 + (2 ^ 32 / 2 ^ 192 +
        2 ^ 32 * (2 * (q₁ + 2 ^ 32) + 2 * 2 ^ 32 + 3) / 2 ^ 512)) +
      (q / 2 ^ 192 + q * (2 * q + 3) / 2 ^ 512) ≤
    (q + 2 ^ 34) / 2 ^ 191 + (q + 2 ^ 36) / 2 ^ 309 + q₂ / 2 ^ 192 := by
  have hq0 : 0 ≤ q := le_trans (add_nonneg h₁ h₂) hq
  have hB : (q₂ + 2 ^ 10) * (2 * (q₁ + 2 * 2 ^ 32) + 2 * (q₂ + 2 ^ 10) + 3) / 2 ^ 512 ≤
      (q₂ + 2 ^ 10) * 2 ^ 193 / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have hD : q * (2 * q + 3) / 2 ^ 512 ≤ q * 2 ^ 193 / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hq0) (by positivity)
  linarith

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 600 in
/-- **The terms of the steps are within the freshness term**, for a distinguisher of at most `Q`
calls, `Q₁` of them in its choice and `Q₂` for its point, where the first part of the freshness
term is below one. -/
theorem fresh_terms_le {Q Q₁ Q₂ : Nat} (hQ : Q₁ + Q₂ ≤ Q) (hsmall : Q + 2 ^ 34 ≤ 2 ^ 191) :
    hitErr Q₁ Q₂ + (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
        invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
        openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
      (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) +
      ((Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512) ≤
    freshError Q + (Q₂ : ℝ) / 2 ^ 192 := by
  have hq : (Q₁ : ℝ) + Q₂ ≤ Q := by exact_mod_cast hQ
  have hs : (Q : ℝ) + 2 ^ 34 ≤ 2 ^ 191 := by exact_mod_cast hsmall
  have h := fresh_terms_real Q Q₁ Q₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq hs
  simp only [hitErr, announceErr, invErr, openErr, plantErr, freshError, zkAttempts, plantCost,
    openCost]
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
        hitErr Q₁ Q₂ + (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
            invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
            openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
          (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) ≤
        freshError Q - tail + (Q₂ : ℝ) / 2 ^ 192) ∧
      ENNReal.ofReal tail =
        ENNReal.ofReal ((Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512) := by
  refine ⟨(Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512, by positivity, ?_,
    fun Q₁ Q₂ hQ ↦ ?_, rfl⟩
  · have h := fresh_terms_le (Q := Q) (Q₁ := 0) (Q₂ := 0) (Nat.zero_le _) hsmall
    have h1 := hitErr_nonneg 0 0
    have h2 := announceErr_nonneg (0 + zkAttempts * plantCost) 0
    have h3 := invErr_nonneg (0 + zkAttempts * plantCost + 0 + openCost) 1
    have h4 := openErr_nonneg (0 + zkAttempts * plantCost + 0 + openCost + 1)
    have h5 := plantErr_nonneg 0
    have h6 : 0 ≤ (32 : ℝ) / 2 ^ 128 * plantErr (0 + plantCost) :=
      mul_nonneg (by positivity) (plantErr_nonneg _)
    have h7 : ((0 : ℕ) : ℝ) / 2 ^ 192 = 0 := by simp
    linarith
  · have h := fresh_terms_le hQ hsmall
    linarith

/-! ## The run and the ideal opening -/

end LeanPcs.Zk

end
