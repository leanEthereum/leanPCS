module

public import LeanPcs.Complete.Levels
public import LeanVM.Protocol.Verifier.Cost
public import LeanPcs.Protocol.Compile.Rom.Bridge
public import LeanPcs.Protocol.WithHash
public import LeanVM.Protocol.Compile.Cost

/-!
# The cost of the verifier's program

The cost, in the cost calculus (`VerifierProgram.Costs`), of leanPCS's `verifyWhir`: the levels'
rounds, each a round polynomial, a proof of work and a challenge (`costs_foldRounds`), then the
levels' commitments, samples and openings (`costs_whirLevels`). On every valid shape the levels
are admitted and `pcsCost` is at most `2^20` at height `36` (`pcsCheck`, `pcsCheck_of_valid`).

The calculus bounds a commitment's leaves by `64` words; leanPCS's later levels commit leaves of
`3 · 2^5 = 96` words. `RCosts W` is the same calculus with leaves of at most `W` words
(`RCosts.ofCosts` lifts `Costs` to it).
-/

@[expose] public section

namespace LeanPcs.Complete

open Spec.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier LeanPcs.Protocol.Compile LeanVM.Protocol
  Compile

/-! ## The calculus with leaves of `W` words -/

/-- **`VerifierProgram.Costs` with leaves of at most `W` words**: every commitment of `p` has height
at most `height` and leaves of at most `W` words, every run of `p` costs at most `n` quarters, and
every value `p` returns satisfies `Q`. -/
def RCosts (W height : ℕ) {α : Type} : VerifierProgram α → ℕ → (α → Prop) → Prop
  | .ret a, _, Q => Q a
  | .fail, _, _ => True
  | .read k, n, Q => 1 ≤ n ∧ ∀ x, RCosts W height (k x) (n - 1) Q
  | .sample k, n, Q => 4 ≤ n ∧ ∀ c, RCosts W height (k c) (n - 4) Q
  | .grind _ k, n, Q => 5 ≤ n ∧ RCosts W height k (n - 5) Q
  | .commit h w k, n, Q => h ≤ height ∧ w ≤ W ∧ 2 ≤ n ∧ RCosts W height k (n - 2) Q
  | .query _ ps k, n, Q => VerifierProgram.openCost height ps.length ≤ n ∧
      ∀ rows, RCosts W height (k rows) (n - VerifierProgram.openCost height ps.length) Q

/-- `RCosts` without a postcondition. -/
def RCostLE (W height : ℕ) {α : Type} (p : VerifierProgram α) (n : ℕ) : Prop :=
  RCosts W height p n fun _ ↦ True

namespace RCosts

variable {W height : ℕ} {α β : Type}

/-- **`Costs` are costs with leaves of `W ≥ 64` words.** -/
theorem ofCosts (hW : 64 ≤ W) {p : VerifierProgram α} {n : ℕ} {Q : α → Prop}
    (h : VerifierProgram.Costs height p n Q) : RCosts W height p n Q := by
  induction p generalizing n with
  | ret a => exact h
  | fail => trivial
  | read k ih => exact ⟨h.1, fun x ↦ ih x (h.2 x)⟩
  | sample k ih => exact ⟨h.1, fun x ↦ ih x (h.2 x)⟩
  | grind b k ih => exact ⟨h.1, ih h.2⟩
  | commit ht w k ih =>
    obtain ⟨hht, hw, hn, hk⟩ := h
    exact ⟨hht, hw.trans hW, hn, ih hk⟩
  | query i ps k ih => exact ⟨h.1, fun r ↦ ih r (h.2 r)⟩

/-- Monotonicity in the budget and the postcondition. -/
theorem mono {p : VerifierProgram α} {n m : ℕ} {Q R : α → Prop} (h : RCosts W height p n Q)
    (hnm : n ≤ m) (hQR : ∀ a, Q a → R a) : RCosts W height p m R := by
  induction p generalizing n m with
  | ret a => exact hQR a h
  | fail => trivial
  | read k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | sample k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | grind b k ih => exact ⟨by have := h.1; omega, ih h.2 (by omega)⟩
  | commit ht w k ih =>
    obtain ⟨hht, hw, hn, hk⟩ := h
    exact ⟨hht, hw, by omega, ih hk (by omega)⟩
  | query i ps k ih => exact ⟨by have := h.1; omega, fun r ↦ ih r (h.2 r) (by omega)⟩

/-- **Sequencing**: the costs add, the continuation charged only at the values the first part
returns. -/
theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} {n m : ℕ} {Q : α → Prop}
    {R : β → Prop} (hp : RCosts W height p n Q) (hf : ∀ a, Q a → RCosts W height (f a) m R) :
    RCosts W height (p.bind f) (n + m) R := by
  induction p generalizing n with
  | ret a => exact (hf a hp).mono (by omega) fun _ h ↦ h
  | fail => trivial
  | read k ih =>
    refine ⟨by have := hp.1; omega, fun x ↦ ?_⟩
    have := ih x (hp.2 x)
    rwa [show n - 1 + m = n + m - 1 by have := hp.1; omega] at this
  | sample k ih =>
    refine ⟨by have := hp.1; omega, fun x ↦ ?_⟩
    have := ih x (hp.2 x)
    rwa [show n - 4 + m = n + m - 4 by have := hp.1; omega] at this
  | grind b k ih =>
    refine ⟨by have := hp.1; omega, ?_⟩
    have := ih hp.2
    rwa [show n - 5 + m = n + m - 5 by have := hp.1; omega] at this
  | commit ht w k ih =>
    obtain ⟨hht, hw, hn, hk⟩ := hp
    refine ⟨hht, hw, by omega, ?_⟩
    have := ih hk
    rwa [show n - 2 + m = n + m - 2 by omega] at this
  | query i ps k ih =>
    refine ⟨by have := hp.1; omega, fun r ↦ ?_⟩
    have := ih r (hp.2 r)
    rwa [show n - VerifierProgram.openCost height ps.length + m =
      n + m - VerifierProgram.openCost height ps.length by have := hp.1; omega] at this

/-- Sequencing against a fixed budget: the first part spends `a` of `n`, the continuation the
rest. -/
theorem seq {p : VerifierProgram α} {f : α → VerifierProgram β} {a n : ℕ} {Q : α → Prop}
    {R : β → Prop} (hp : RCosts W height p a Q) (hf : ∀ x, Q x → RCosts W height (f x) (n - a) R)
    (ha : a ≤ n) : RCosts W height (p >>= f) n R :=
  (bind hp hf).mono (by omega) fun _ h ↦ h

/-- A commitment of height at most `height` and leaves of at most `W` words costs `2`. -/
theorem commitP {ht w : ℕ} (hht : ht ≤ height) (hw : w ≤ W) :
    RCosts W height (VerifierProgram.readCommitment ht w) 2 fun _ ↦ True :=
  ⟨hht, hw, le_rfl, trivial⟩

end RCosts

/-! ## The fold rounds -/

/-- **The fold rounds of a level cost `11` each**: a round polynomial (`2`), a proof of work
(`5`) and a challenge (`4`); they return one challenge each. -/
theorem costs_foldRounds {height : ℕ} (bits : ℕ) :
    ∀ (rounds : ℕ) (claim : E), VerifierProgram.Costs height (foldRounds bits rounds claim)
      (11 * rounds) fun r ↦ r.1.length = rounds
  | 0, _ => rfl
  | rounds + 1, claim => by
    refine VerifierProgram.Costs.seq (a := 2) (costs_sumcheckRoundPoly 3 claim none)
      (fun msg _ ↦ VerifierProgram.Costs.seq (a := 5) (VerifierProgram.Costs.grindP bits)
        (fun _ _ ↦ VerifierProgram.Costs.seq (a := 4) VerifierProgram.Costs.sampleE
          (fun c _ ↦ VerifierProgram.Costs.seq (costs_foldRounds bits rounds _)
            (fun r hr ↦ ?_) ?_) ?_) ?_) ?_
    · obtain ⟨point, final⟩ := r
      show (c :: point).length = rounds + 1
      simpa using hr
    all_goals simp only [Nat.mul_succ]; omega

/-! ## The levels -/

/-- The cost of the levels from a message of `μ` variables: per level its fold rounds, and, on a
level before the last, the commitment, the out-of-domain point and its value, the proof of work,
the query positions, the batching challenge and the openings at `height`; on the last level the
folded polynomial, the proof of work, the query positions, the openings and the tail sumcheck. -/
def pcsCost (height : ℕ) : ℕ → List Level → ℕ
  | _, [] => 0
  | μ, [level] =>
    level.whir.fold * 11 + 2 ^ (μ - level.whir.fold) + 5 +
      4 * queryRounds (μ - level.whir.fold + level.whir.logInvRate) level.whir.queries +
      VerifierProgram.openCost height level.whir.queries + (μ - level.whir.fold) * roundCost 3
  | μ, level :: next :: rest =>
    level.whir.fold * 11 + 2 + 4 * (μ - level.whir.fold) + 1 + 5 +
      4 * queryRounds (μ - level.whir.fold + level.whir.logInvRate) level.whir.queries +
      4 + VerifierProgram.openCost height level.whir.queries +
      pcsCost height (μ - level.whir.fold) (next :: rest)

/-- Every commitment the levels read from a message of `μ` variables has height at most `height`
and rows of at most `96` words. -/
def pcsHeightsLE (height : ℕ) : ℕ → List Level → Bool
  | _, [] => true
  | _, [_] => true
  | μ, level :: next :: rest =>
    decide (μ - level.whir.fold - next.whir.fold + next.whir.logInvRate ≤ height) &&
      decide (3 * 2 ^ next.whir.fold ≤ 96) &&
      pcsHeightsLE height (μ - level.whir.fold) (next :: rest)

/-- Every query position of the levels has between `1` and `64` bits. -/
def pcsDepthsLE : ℕ → List Level → Bool
  | _, [] => true
  | μ, level :: rest =>
    decide (1 ≤ μ - level.whir.fold + level.whir.logInvRate ∧
      μ - level.whir.fold + level.whir.logInvRate ≤ 64) &&
      pcsDepthsLE (μ - level.whir.fold) rest

section Whir

variable {height : ℕ}

/-- **The levels cost `pcsCost`**, when their commitments have height at most `height` and their
query positions at most `64` bits. -/
theorem costs_whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (levels : List Level) (index : ℕ) (s : WhirState) (μ : ℕ),
      logN - s.alphas.length = μ → pcsHeightsLE height μ levels = true →
      pcsDepthsLE μ levels = true →
      RCosts 96 height (Spec.LeanPcs.whirLevels logN laneFolds evaluateBasis index levels s)
        (pcsCost height μ levels) fun _ ↦ True
  | [], _, _, _, _, _, _ => trivial
  | ⟨level, bits⟩ :: [], index, s, μ, hμ, _, hD => by
    simp only [pcsDepthsLE, Bool.and_eq_true, decide_eq_true_eq] at hD
    have hr3 : roundCost 3 = 6 := rfl
    simp only [pcsCost]
    generalize hP : 2 ^ (μ - level.fold) = P
    refine RCosts.seq (RCosts.ofCosts (by norm_num) (costs_foldRounds bits level.fold s.claim))
      (fun r hr ↦ ?_) (by omega)
    obtain ⟨alphas, claim⟩ := r
    simp only at hr
    have hm : logN - (s.alphas ++ alphas).length = μ - level.fold := by
      rw [List.length_append, hr]; omega
    refine RCosts.seq (RCosts.ofCosts (by norm_num) (VerifierProgram.Costs.readN _)) (fun _ _ ↦
      RCosts.seq (RCosts.ofCosts (by norm_num) (VerifierProgram.Costs.grindP _)) (fun _ _ ↦
          RCosts.seq
        (RCosts.ofCosts (by norm_num) (costs_sampleQueries _ level.queries (by rw [hm]; exact hD.1)))
            (fun queries hq ↦ ?_)
          ?_) ?_) ?_
    · have hqm := openCost_mono (height := height) hq
      refine RCosts.seq (RCosts.ofCosts (by norm_num) (VerifierProgram.Costs.queryP index queries)) (fun words _ ↦
        RCosts.seq (RCosts.ofCosts (by norm_num) (VerifierProgram.Costs.require (n := 0) _)) (fun _ _ ↦
          RCosts.seq (RCosts.ofCosts (by norm_num) (costs_sumcheck 3 _ _)) (fun r _ ↦ ?_) ?_)
            (Nat.zero_le _)) ?_
      · obtain ⟨tail, claim⟩ := r
        refine RCosts.seq (RCosts.ofCosts (by norm_num) (VerifierProgram.Costs.require (n := 0) _))
          (fun _ _ ↦ ?_) (Nat.zero_le _)
        exact (RCosts.ofCosts (by norm_num) (VerifierProgram.Costs.pure0 _)).mono (Nat.zero_le _) fun _ _ ↦ trivial
      all_goals simp only [hm, hP, hr3, List.length_replicate]
      all_goals omega
    all_goals simp only [hm, hP, hr3]
    all_goals omega
  | ⟨level, bits⟩ :: next :: rest, index, s, μ, hμ, hH, hD => by
    simp only [pcsHeightsLE, Bool.and_eq_true, decide_eq_true_eq] at hH
    rw [pcsDepthsLE, Bool.and_eq_true, decide_eq_true_eq] at hD
    simp only [pcsCost]
    refine RCosts.seq (RCosts.ofCosts (by norm_num) (costs_foldRounds bits level.fold s.claim))
      (fun r hr ↦ ?_) (by omega)
    obtain ⟨alphas, claim⟩ := r
    simp only at hr
    have hm : logN - (s.alphas ++ alphas).length = μ - level.fold := by
      rw [List.length_append, hr]; omega
    refine RCosts.seq (RCosts.commitP (by rw [hm]; exact hH.1.1) hH.1.2) (fun _ _ ↦
      RCosts.seq (RCosts.ofCosts (by norm_num) (VerifierProgram.Costs.sampleN _)) (fun _ _ ↦
      RCosts.seq (RCosts.ofCosts (by norm_num) VerifierProgram.Costs.readE) (fun _ _ ↦
      RCosts.seq (RCosts.ofCosts (by norm_num) (VerifierProgram.Costs.grindP _)) (fun _ _ ↦
      RCosts.seq
        (RCosts.ofCosts (by norm_num) (costs_sampleQueries _ level.queries (by rw [hm]; exact hD.1)))
            (fun queries hq ↦ ?_)
          ?_) ?_) ?_) ?_) ?_
    · have hqm := openCost_mono (height := height) hq
      refine RCosts.seq (RCosts.ofCosts (by norm_num) VerifierProgram.Costs.sampleE) (fun lam _ ↦
        RCosts.seq (RCosts.ofCosts (by norm_num) (VerifierProgram.Costs.queryP index queries)) (fun words _ ↦
          (costs_whirLevels logN laneFolds evaluateBasis (next :: rest) (index + 1) _
            (μ - level.fold) (by rw [glueLevel_alphas]; exact hm) hH.2 hD.2).mono ?_
            fun _ h ↦ h) ?_) ?_
      all_goals simp only [hm]
      all_goals omega
    all_goals (try simp only [hm])
    all_goals omega

end Whir

/-! ## The levels of a valid shape -/

/-- Whether the levels of `(n, logInvRate)` are admitted at height `36` and cost at most `2^20`
quarters. -/
def pcsCheck (n logInvRate : ℕ) : Bool :=
  match Spec.LeanPcs.ladder n logInvRate with
  | some levels =>
    pcsHeightsLE 36 n levels && pcsDepthsLE n levels && decide (pcsCost 36 n levels ≤ 2 ^ 20)
  | none => false

/-- **The levels of every valid shape are admitted and cost at most `2^20`.** -/
theorem pcsCheck_of_valid {shape : Shape} (h : shape.Valid) :
    pcsCheck shape.n shape.logInvRate = true := by
  have key : ∀ n < maxVariables + 1, ∀ r < 5, Shape.Valid ⟨n, r⟩ → pcsCheck n r = true := by
    decide +kernel
  exact key shape.n (Nat.lt_succ_of_le h.2.1) shape.logInvRate (Nat.lt_succ_of_le h.2.2.2) h

end LeanPcs.Complete

end
