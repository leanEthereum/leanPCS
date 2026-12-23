-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs): the hybrids (the first `j` proofs real, the rest simulated, all in the simulator's
-- model) and the distinguisher cut at its `i`-th request in the relation.
import ZK5End.MultiFree

/-!
# The hybrids and the cut

* **`realProve r`**: uniform `Coins5` and the deployed prover's proof of `r.1` from `r.2` (no relation check).
* **`hybRun j X n`**: `X` run in the simulator's model, its `n`-th request in the relation onwards counted: a
  request in the relation numbered `< j` answered by the deployed prover (`liftSim (realProve r)`), the others by
  `simulator5`; outside the relation `none`. **`real_eq_hyb`**: the real experiment is `hybRun k` (at most `k`
  requests); **`ideal_eq_hyb`**: the ideal one is `hybRun 0`; **`hybRun_ge`**: past `j` the hybrid is the ideal
  world's answers (`trueMulti`).
* **`cut m X`**: `X` run as a computation of the model up to its `m`-th request in the relation (the earlier ones
  answered by the deployed prover), returning its verdict if it stops first, or that request and its continuation.
  **`hybRun_cut`**: the hybrid is `cut` then the request's answer then the rest. **`cut_supp`**: a returned request is
  in the relation and its continuations keep the cost bounds.
* **`capRPO n X`**: `X` stopped (`false`) when its next call would exceed `n` calls of `π`, `π⁻¹`
  (**`capRPO_eq`**: no change within the budget; **`qca_capRPO`**: always within it).
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **The deployed prover's answer to a request**, the relation not checked. -/
def realProve (r : Statement × Secret) : OracleComp RandomPermutationOracles (Option Proof5) := do
  let coins ← sampleCoins5
  proveWithPcs5 queryPermutation (realPcs queryPermutation nonceFuel) nonceFuel circuit5 r.1 (cells5 r.2)
    (RunCoins.ofCoins5 coins)

open Classical in
theorem pcsAnswer_eq (r : Statement × Secret) :
    pcsAnswer (realPcs queryPermutation nonceFuel) r = if Relation r.1 r.2 then realProve r else pure none := rfl

/-! ### The hybrids -/

open Classical in
/-- **The hybrid**: the requests in the relation numbered `< j` (from `n`) answered by the deployed prover, the
others by the simulator, every call by the simulator's oracle. -/
def hybRun {α : Type} (j : ℕ) (X : OracleComp MultiSpec α) : ℕ → StateT SimState ProbComp α :=
  OracleComp.construct (C := fun _ ↦ ℕ → StateT SimState ProbComp α)
    (fun a _ ↦ pure a)
    (fun t _ rec n ↦ match t with
      | .inl q => progOracle q >>= fun u ↦ rec u n
      | .inr r => if Relation r.1 r.2 then
          (if n < j then liftSim (realProve r) else simulator5 r.1) >>= fun p ↦ rec p (n + 1)
        else rec none n)
    X

theorem hybRun_pure {α : Type} (j : ℕ) (a : α) (n : ℕ) : hybRun j (pure a : OracleComp MultiSpec α) n = pure a := rfl

theorem hybRun_inl {α : Type} (j : ℕ) (q : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range q → OracleComp MultiSpec α) (n : ℕ) :
    hybRun j (liftM (MultiSpec.query (.inl q)) >>= k) n = progOracle q >>= fun u ↦ hybRun j (k u) n := rfl

open Classical in
theorem hybRun_inr {α : Type} (j : ℕ) (r : Statement × Secret) (k : Option Proof5 → OracleComp MultiSpec α)
    (n : ℕ) :
    hybRun j (liftM (MultiSpec.query (.inr r)) >>= k) n = if Relation r.1 r.2 then
      (if n < j then liftSim (realProve r) else simulator5 r.1) >>= (fun p ↦ hybRun j (k p) n.succ)
    else hybRun j (k none) n := rfl

/-- **Past `j`, the hybrid is the ideal world's answers.** -/
theorem hybRun_ge {α : Type} (j : ℕ) (X : OracleComp MultiSpec α) :
    ∀ n, j ≤ n → hybRun j X n = simulateQ trueMulti X := by
  induction X using OracleComp.inductionOn with
  | pure a => intro n _; rfl
  | query_bind t k ih =>
    intro n hn
    rcases t with q | r
    · rw [hybRun_inl]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      exact bind_congr fun u ↦ ih u n hn
    · rw [hybRun_inr]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      show _ = (if Relation r.1 r.2 then simulator5 r.1 else pure none) >>= _
      split
      · rw [if_neg (by omega)]
        exact bind_congr fun p ↦ ih p (n + 1) (by omega)
      · rw [pure_bind]
        exact ih none n hn

/-- **The ideal experiment is the hybrid with no real proof.** -/
theorem ideal_eq_hyb (A : MultiAdv5) :
    idealExperiment5Multi simS₀ simulator5 progOracle A = (hybRun 0 A 0).run' simS₀ := by
  rw [hybRun_ge 0 A 0 le_rfl]
  rfl

/-- **The real experiment is the hybrid with every proof real** (at most `k` requests). -/
theorem liftSim_real_eq_hyb {α : Type} (j : ℕ) (X : OracleComp MultiSpec α) :
    ∀ (n k : ℕ), QueryCostAtMost X reqCost k → n + k ≤ j →
      liftSim (simulateQ (realImpl (realPcs queryPermutation nonceFuel)) X) = hybRun j X n := by
  induction X using OracleComp.inductionOn with
  | pure a => intro n k _ _; simp [liftSim, hybRun_pure]
  | query_bind t k ih =>
    intro n K hK hn
    rw [isWeightBound_query_bind_iff] at hK
    rcases t with q | r
    · rw [hybRun_inl]
      simp only [liftSim, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      have e : simulateQ progOracle (realImpl (realPcs queryPermutation nonceFuel) (.inl q)) = progOracle q := by
        simp [realImpl]
      rw [e]
      refine bind_congr fun u ↦ ?_
      exact ih u n K (by simpa [reqCost] using hK.2 u) hn
    · rw [hybRun_inr]
      have hK1 : 1 ≤ K := by simpa [reqCost] using hK.1
      simp only [liftSim, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      show simulateQ progOracle (pcsAnswer _ r) >>= _ = _
      rw [pcsAnswer_eq]
      split
      · rw [if_pos (by omega)]
        refine bind_congr fun p ↦ ?_
        exact ih p (n + 1) (K - 1) (by simpa [reqCost] using hK.2 p) (by omega)
      · rw [simulateQ_pure, pure_bind]
        exact ih none n (K - 1) (by simpa [reqCost] using hK.2 none) (by omega)

theorem real_eq_hyb (A : MultiAdv5) (k : ℕ) (hk : QueryCostAtMost A reqCost k) :
    realExperiment5Multi A = (hybRun k A 0).run' simS₀ := by
  unfold realExperiment5Multi pcsExperiment5Multi
  rw [V5z.StepWT.runWithRandomPermutation_eq]
  exact congrArg (fun x ↦ StateT.run' x simS₀) (liftSim_real_eq_hyb k A 0 k hk (by omega))

/-! ### The cut -/

/-- What the cut returns: the verdict, or a request and its continuation. -/
abbrev CutOut (α : Type) : Type := α ⊕ ((Statement × Secret) × (Option Proof5 → OracleComp MultiSpec α))

open Classical in
/-- **The distinguisher up to its `m`-th request in the relation**, the earlier ones answered by the deployed
prover, as a computation of the model. -/
def cutW {α : Type} (ans : Statement × Secret → OracleComp RandomPermutationOracles (Option Proof5))
    (X : OracleComp MultiSpec α) : ℕ → OracleComp RandomPermutationOracles (CutOut α) :=
  OracleComp.construct (C := fun _ ↦ ℕ → OracleComp RandomPermutationOracles (CutOut α))
    (fun a _ ↦ pure (.inl a))
    (fun t k rec m ↦ match t with
      | .inl q => liftM (RandomPermutationOracles.query q) >>= fun u ↦ rec u m
      | .inr r => if Relation r.1 r.2 then
          (match m with
            | 0 => pure (.inr (r, k))
            | m + 1 => ans r >>= fun p ↦ rec p m)
        else rec none m)
    X

/-- The cut with the deployed prover's answers. -/
abbrev cut {α : Type} (X : OracleComp MultiSpec α) (m : ℕ) : OracleComp RandomPermutationOracles (CutOut α) :=
  cutW realProve X m

theorem cut_pure {α : Type} (a : α) (m : ℕ) : cut (pure a : OracleComp MultiSpec α) m = pure (.inl a) := rfl

theorem cut_inl {α : Type} (q : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range q → OracleComp MultiSpec α) (m : ℕ) :
    cut (liftM (MultiSpec.query (.inl q)) >>= k) m =
      liftM (RandomPermutationOracles.query q) >>= fun u ↦ cut (k u) m := rfl

open Classical in
theorem cut_inr {α : Type} (r : Statement × Secret) (k : Option Proof5 → OracleComp MultiSpec α) (m : ℕ) :
    cut (liftM (MultiSpec.query (.inr r)) >>= k) m = if Relation r.1 r.2 then
      (match m with
        | 0 => pure (.inr (r, k))
        | m + 1 => realProve r >>= fun p ↦ cut (k p) m)
    else cut (k none) m := rfl

/-- The hybrid's tail after the cut: the verdict, or the request's answer (real if numbered `< j`) and the
continuation. -/
def hybTail {α : Type} (j c : ℕ) : CutOut α → StateT SimState ProbComp α
  | .inl a => pure a
  | .inr (r, k) => (if c < j then liftSim (realProve r) else simulator5 r.1) >>= fun p ↦ hybRun j (k p) (c + 1)

/-- **The hybrid is the cut, then the cut request's answer, then the rest.** -/
theorem hybRun_cut {α : Type} (j : ℕ) (X : OracleComp MultiSpec α) :
    ∀ m n, n + m < j + 1 → hybRun j X n = liftSim (cut X m) >>= hybTail j (n + m) := by
  induction X using OracleComp.inductionOn with
  | pure a => intro m n _; simp [hybRun_pure, cut_pure, liftSim, hybTail]
  | query_bind t k ih =>
    intro m n hmn
    rcases t with q | r
    · rw [hybRun_inl, cut_inl]
      simp only [liftSim, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        bind_assoc]
      exact bind_congr fun u ↦ ih u m n hmn
    · rw [hybRun_inr, cut_inr]
      split
      · rcases m with _ | m
        · simp [liftSim, hybTail]
        · rw [if_pos (by omega)]
          simp only [liftSim, simulateQ_bind, bind_assoc]
          refine bind_congr fun p ↦ ?_
          rw [ih p m (n + 1) (by omega), show n + 1 + m = n + (m + 1) by omega]
          rfl
      · exact ih none m n hmn

/-- **The cut's returned requests are in the relation, and their continuations keep the cost bounds.** -/
theorem cut_supp {α : Type} (X : OracleComp MultiSpec α) :
    ∀ (m Q K : ℕ), QueryCostAtMost X piCost Q → QueryCostAtMost X reqCost K →
      ∀ c ∈ support (cut X m), ∀ r k, c = .inr (r, k) →
        Relation r.1 r.2 ∧ ∀ p, QueryCostAtMost (k p) piCost Q ∧ QueryCostAtMost (k p) reqCost K := by
  induction X using OracleComp.inductionOn with
  | pure a => intro m Q K _ _ c hc r k hck; simp [cut_pure] at hc; subst hc; cases hck
  | query_bind t k ih =>
    intro m Q K hQ hK c hc r k' hck
    rw [isWeightBound_query_bind_iff] at hQ hK
    rcases t with q | r₀
    · rw [cut_inl, mem_support_bind_iff] at hc
      obtain ⟨u, -, hu⟩ := hc
      have hQ' : QueryCostAtMost (k u) piCost Q := (hQ.2 u).mono (Nat.sub_le _ _)
      have hK' : QueryCostAtMost (k u) reqCost K := (hK.2 u).mono (Nat.sub_le _ _)
      exact ih u m Q K hQ' hK' c hu r k' hck
    · rw [cut_inr] at hc
      by_cases hrel : Relation r₀.1 r₀.2
      · rw [if_pos hrel] at hc
        rcases m with _ | m
        · simp only [support_pure, Set.mem_singleton_iff] at hc
          subst hc
          cases hck
          exact ⟨hrel, fun p ↦ ⟨(hQ.2 p).mono (Nat.sub_le _ _), (hK.2 p).mono (Nat.sub_le _ _)⟩⟩
        · simp only [support_bind, Set.mem_iUnion, exists_prop] at hc
          obtain ⟨p, -, hp⟩ := hc
          exact ih p m Q K ((hQ.2 p).mono (Nat.sub_le _ _)) ((hK.2 p).mono (Nat.sub_le _ _)) c hp r k' hck
      · rw [if_neg hrel] at hc
        exact ih none m Q K ((hQ.2 none).mono (Nat.sub_le _ _)) ((hK.2 none).mono (Nat.sub_le _ _)) c hc r k' hck

theorem qca_cut_step {β : Type} {C m Q : ℕ} (X : OracleComp RandomPermutationOracles (Option Proof5))
    (hX : QueryCostAtMost X permutationCallCost C) (f : Option Proof5 → OracleComp RandomPermutationOracles β)
    (hf : ∀ p, QueryCostAtMost (f p) permutationCallCost (Q + m * C)) :
    QueryCostAtMost (X >>= f) permutationCallCost (Q + (m + 1) * C) := by
  refine (hX.bind hf).mono ?_
  have : (m + 1) * C = m * C + C := Nat.add_one_mul m C
  omega

/-- **The cut's calls**: the distinguisher's, and at most `m` real proofs. -/
theorem qca_cutW {α : Type} {C : ℕ} (ans : Statement × Secret → OracleComp RandomPermutationOracles (Option Proof5))
    (hC : ∀ r, QueryCostAtMost (ans r) permutationCallCost C) (X : OracleComp MultiSpec α) :
    ∀ (m Q : ℕ), QueryCostAtMost X piCost Q → QueryCostAtMost (cutW ans X m) permutationCallCost (Q + m * C) := by
  induction X using OracleComp.inductionOn with
  | pure a => intro m Q _; show QueryCostAtMost (pure _) _ _; exact isWeightBound_pure _ _ _
  | query_bind t k ih =>
    intro m Q hQ
    rw [isWeightBound_query_bind_iff] at hQ
    rcases t with q | r
    · show QueryCostAtMost (liftM (RandomPermutationOracles.query q) >>= fun u ↦ cutW ans (k u) m) _ _
      rw [isWeightBound_query_bind_iff]
      have hq : permutationCallCost q = piCost (.inl q) := by rcases q with _ | _ <;> rfl
      refine ⟨by rw [hq]; omega, fun u ↦ ?_⟩
      have := ih u m (Q - piCost (.inl q)) (hQ.2 u)
      refine this.mono ?_
      rw [hq]; omega
    · show QueryCostAtMost (if Relation r.1 r.2 then (match m with
          | 0 => pure (.inr (r, k))
          | m + 1 => ans r >>= fun p ↦ cutW ans (k p) m) else cutW ans (k none) m) _ _
      have hQ' : ∀ p, QueryCostAtMost (k p) piCost Q := fun p ↦ by simpa [piCost] using hQ.2 p
      split
      · rcases m with _ | m
        · exact isWeightBound_pure _ _ _
        · exact qca_cut_step (ans r) (hC r) (fun p ↦ cutW ans (k p) m) (fun p ↦ ih p m Q (hQ' p))
      · exact ih none m Q (hQ' none)

/-! ### A budget on calls -/

/-- **`X` stopped at its budget**: a call whose cost exceeds the budget left answers `false` instead. -/
def capRPO (X : OracleComp RandomPermutationOracles Bool) : ℕ → OracleComp RandomPermutationOracles Bool :=
  OracleComp.construct (C := fun _ ↦ ℕ → OracleComp RandomPermutationOracles Bool)
    (fun b _ ↦ pure b)
    (fun t _ rec n ↦ if permutationCallCost t ≤ n then
      liftM (RandomPermutationOracles.query t) >>= fun u ↦ rec u (n - permutationCallCost t) else pure false)
    X

theorem capRPO_eq (X : OracleComp RandomPermutationOracles Bool) :
    ∀ n, QueryCostAtMost X permutationCallCost n → capRPO X n = X := by
  induction X using OracleComp.inductionOn with
  | pure b => intro n _; rfl
  | query_bind t k ih =>
    intro n hn
    rw [isWeightBound_query_bind_iff] at hn
    show (if permutationCallCost t ≤ n then _ else _) = _
    rw [if_pos hn.1]
    exact bind_congr fun u ↦ ih u _ (hn.2 u)

theorem qca_capRPO (X : OracleComp RandomPermutationOracles Bool) :
    ∀ n, QueryCostAtMost (capRPO X n) permutationCallCost n := by
  induction X using OracleComp.inductionOn with
  | pure b => intro n; exact isWeightBound_pure _ _ _
  | query_bind t k ih =>
    intro n
    show QueryCostAtMost (if permutationCallCost t ≤ n then _ else _) _ _
    split
    · rw [isWeightBound_query_bind_iff]
      exact ⟨‹_›, fun u ↦ ih u _⟩
    · exact isWeightBound_pure _ _ _

end

end V5z.Multi
