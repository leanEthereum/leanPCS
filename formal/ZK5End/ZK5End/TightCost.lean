-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, the reductions' calls, tight): the honest WHIR prover's calls counted operation by operation
-- instead of mumbai's quarters. Adapted from leanerVM `mumbai` (6175f1a0, MIT OR Apache-2.0):
-- `LeanVM/Protocol/Compile/Cost.lean`'s `Prog.Costs` calculus and `LeanVM/Protocol/Verifier/Cost.lean`'s WHIR
-- costs (`costs_foldRounds` … `costs_verifyStackedOpening`, `ladder_cost`), and from
-- `E2ECompleteness/PcsCost.lean`'s `cost_runFromWithHash`, `cost_proveClaimWithH`.
import ZK5End.StepWTCost

/-!
# The honest opening's calls, tight

`E2ECompleteness.Pcs.Cost.cost_proveClaimWithH` bounds the prover's runner by mumbai's quarters (`Prog.Costs`:
a read `1`, a sample `4`, a proof of work `5`, a commitment `2`), each quarter charged the worst operation's
blocks (`blockFactor h fuel = 13 · 2^h + 2 fuel + 2`): `qpo n ≈ 40481 · 14 · 2^26 ≈ 2^45.1`. Here each operation
is charged its own blocks:

* **`PCosts G p n Q`**: every run of `p` costs at most `n` blocks with a read `1` (an absorption), a sample `1` (a
  squeeze), a proof of work `G` (`2 fuel + 2`: the search and the step), a commitment of height `h`
  `tc h = 13 · 2^h + 2` (the tree of leaves of at most `12` blocks and the root's two absorptions), an opening `0`
  (the prover hashes nothing to open).
* **`whirCostP G μ levels`**: the WHIR levels' cost in `PCosts G` (`costsP_whirLevels`), following
  `Verifier/Cost.lean`'s `whirCost`.
* **`cost_runFromWithHashP`**: the runner on a program of `PCosts (2 fuel + 2)` cost `n` makes at most `n`
  blocks.
* **`cost_proveClaimWithH_tight`**, **`queryCost_proveClaimWith_tight`**: an opening of a claim of at most `v`
  coordinates makes at most `blk v + 1 + 2 + v + (1 + (2 + W))` calls, `W` bounding `whirCostP` over the ladders of
  at most `v` variables.
* **`qpoT v`** at the deployed sizes, decided: `qpoT 24 = qpoT 26 = 335,946,069` (`< 2^28.33`), `qpoT 28 =
  402,964,330` (`< 2^28.59`); five or six proofs of work of `2^26 + 2` blocks, the rest the level trees.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Rpm (hashBlocks)
open LeanVM.Prover (Tree Script)
open PcsQuotient PcsQuotient5 V5zCore
open E2ECompleteness.Pcs.Cost

set_option autoImplicit false

namespace V5z.TightCost

/-! ## The calculus -/

/-- **A commitment's blocks**: a tree of `2^h` leaves of at most `12` blocks and fewer nodes, then two
absorptions. -/
def tc (h : ℕ) : ℕ := 13 * 2 ^ h + 2

section Calculus

variable {α β : Type}

/-- **The prover's cost of a program**, in blocks: a read `1`, a sample `1`, a proof of work `G`, a commitment of
height `h` `tc h`, an opening `0`; every value returned satisfies `Q`. -/
def PCosts (G : ℕ) : Prog α → ℕ → (α → Prop) → Prop
  | .ret a, _, Q => Q a
  | .fail, _, _ => True
  | .read k, n, Q => 1 ≤ n ∧ ∀ x, PCosts G (k x) (n - 1) Q
  | .sample k, n, Q => 1 ≤ n ∧ ∀ c, PCosts G (k c) (n - 1) Q
  | .grind _ k, n, Q => G ≤ n ∧ PCosts G k (n - G) Q
  | .commit h _ k, n, Q => tc h ≤ n ∧ PCosts G k (n - tc h) Q
  | .query _ _ k, n, Q => ∀ rows, PCosts G (k rows) n Q

namespace PCosts

variable {G : ℕ}

theorem mono {p : Prog α} {n m : ℕ} {Q R : α → Prop} (h : PCosts G p n Q) (hnm : n ≤ m)
    (hQR : ∀ a, Q a → R a) : PCosts G p m R := by
  induction p generalizing n m with
  | ret a => exact hQR a h
  | fail => trivial
  | read k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | sample k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | grind b k ih => exact ⟨by have := h.1; omega, ih h.2 (by omega)⟩
  | commit ht w k ih => exact ⟨by have := h.1; omega, ih h.2 (by omega)⟩
  | query i ps k ih => exact fun r ↦ ih r (h r) hnm

theorem bind {p : Prog α} {f : α → Prog β} {n m : ℕ} {Q : α → Prop} {R : β → Prop}
    (hp : PCosts G p n Q) (hf : ∀ a, Q a → PCosts G (f a) m R) :
    PCosts G (p.bind f) (n + m) R := by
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
    rwa [show n - 1 + m = n + m - 1 by have := hp.1; omega] at this
  | grind b k ih =>
    refine ⟨by have := hp.1; omega, ?_⟩
    have := ih hp.2
    rwa [show n - G + m = n + m - G by have := hp.1; omega] at this
  | commit ht w k ih =>
    refine ⟨by have := hp.1; omega, ?_⟩
    have := ih hp.2
    rwa [show n - tc ht + m = n + m - tc ht by have := hp.1; omega] at this
  | query i ps k ih => exact fun r ↦ ih r (hp r)

theorem seq {p : Prog α} {f : α → Prog β} {a n : ℕ} {Q : α → Prop} {R : β → Prop}
    (hp : PCosts G p a Q) (hf : ∀ x, Q x → PCosts G (f x) (n - a) R) (ha : a ≤ n) :
    PCosts G (p >>= f) n R :=
  (bind hp hf).mono (by omega) fun _ h ↦ h

theorem ite {c : Prop} [Decidable c] {p q : Prog α} {n : ℕ} {Q : α → Prop}
    (hp : c → PCosts G p n Q) (hq : ¬ c → PCosts G q n Q) :
    PCosts G (if c then p else q) n Q := by
  split
  · exact hp ‹_›
  · exact hq ‹_›

theorem pure0 (a : α) : PCosts G (pure a : Prog α) 0 fun _ ↦ True := trivial

theorem readE : PCosts G Prog.readScalar 1 fun _ ↦ True := ⟨le_rfl, fun _ ↦ trivial⟩

theorem sampleE : PCosts G Prog.sampleChallenge 1 fun _ ↦ True := ⟨le_rfl, fun _ ↦ trivial⟩

theorem readN : ∀ n, PCosts G (Prog.readScalars n) n fun xs ↦ xs.length = n
  | 0 => rfl
  | n + 1 => by
    have h := bind (G := G) readE fun x (_ : True) ↦
      bind (m := 0) (readN n) fun xs (hxs : xs.length = n) ↦
        (show PCosts G (Prog.ret (x :: xs)) 0 fun ys ↦ ys.length = n + 1 by
          show (x :: xs).length = n + 1
          simp [hxs])
    exact h.mono (by omega) fun _ h ↦ h

theorem sampleN : ∀ n, PCosts G (Prog.sampleChallenges n) n fun xs ↦ xs.length = n
  | 0 => rfl
  | n + 1 => by
    have h := bind (G := G) sampleE fun x (_ : True) ↦
      bind (m := 0) (sampleN n) fun xs (hxs : xs.length = n) ↦
        (show PCosts G (Prog.ret (x :: xs)) 0 fun ys ↦ ys.length = n + 1 by
          show (x :: xs).length = n + 1
          simp [hxs])
    exact h.mono (by omega) fun _ h ↦ h

theorem grindP (bits : ℕ) : PCosts G (Prog.grindProofOfWork bits) G fun _ ↦ True :=
  ⟨le_rfl, by rw [Nat.sub_self]; trivial⟩

theorem commitP {ht H : ℕ} (w : ℕ) (hH : ht = H) :
    PCosts G (Prog.readCommitment ht w) (tc H) fun _ ↦ True := by
  subst hH
  exact ⟨le_rfl, trivial⟩

theorem queryP (i : ℕ) (ps : List ℕ) : PCosts G (Prog.queryOpenings i ps) 0 fun _ ↦ True :=
  fun _ ↦ trivial

theorem require (c : Prop) [Decidable c] {n : ℕ} : PCosts G (Prog.require c) n fun _ ↦ c := by
  unfold Prog.require
  split
  · exact ‹c›
  · trivial

theorem liftOption (o : Option α) (n : ℕ) : PCosts G (Verifier.liftOption o) n fun a ↦ o = some a := by
  cases o
  · trivial
  · rfl

/-- A round polynomial of `count` coefficients reads `count - 1` of them (at least one). -/
theorem sumcheckRoundPoly (count : ℕ) (claim : E) :
    PCosts G (Verifier.sumcheckRoundPoly count claim none) (max count 2 - 1) fun _ ↦ True := by
  refine seq readE (fun _ _ ↦ seq (readN _) (fun _ _ ↦ trivial) ?_) ?_ <;> omega

end PCosts

end Calculus

/-! ## WHIR -/

open Verifier in
/-- **The WHIR levels' blocks** from a message of `μ` variables, following `whirLevels` (`Verifier/Cost.lean`'s
`whirCost` with the prover's weights): per level its folds (`3` each), the residual or the next commitment (`tc`
of its height), its out-of-domain point and claim, the proof of work `G`, the query squeezes, the batching
challenge and the enforced claim, and on the final level the tail rounds. -/
def whirCostP (G : ℕ) : ℕ → List Whir.Level → ℕ
  | _, [] => 0
  | μ, [level] =>
    3 * level.fold + 2 ^ (μ - level.fold) + G +
      queryRounds (μ - level.fold + level.logInvRate) level.queries + 1 + 2 + 3 * (μ - level.fold)
  | μ, level :: next :: rest =>
    3 * level.fold + (tc (μ - level.fold - next.fold + next.logInvRate) + (μ - level.fold) + 1 + 2) + G +
      queryRounds (μ - level.fold + level.logInvRate) level.queries + 1 + 2 +
        whirCostP G (μ - level.fold) (next :: rest)

section Whir

variable {G : ℕ}

theorem costsP_foldRounds : ∀ (n : ℕ) (s : WhirStateT) (levelFolds : List E),
    PCosts G (foldRoundsT n s levelFolds) (3 * n) fun r ↦ r.1.folds.length = s.folds.length + n
  | 0, _, _ => rfl
  | n + 1, s, levelFolds => by
    refine PCosts.seq PCosts.sampleE (fun c _ ↦ PCosts.seq
      (PCosts.sumcheckRoundPoly 3 _) (fun _ _ ↦
        (costsP_foldRounds n _ _).mono ?_ fun r hr ↦ ?_) ?_) ?_
    · simp only [show max 3 2 = 3 from rfl]; omega
    · rw [hr, List.length_append, List.length_singleton]; omega
    · simp only [show max 3 2 = 3 from rfl]; omega
    · omega

theorem costsP_tailRounds : ∀ (n : ℕ) (target : E) (quad : List E),
    PCosts G (tailRoundsT n target quad) (3 * n) fun _ ↦ True
  | 0, _, _ => trivial
  | n + 1, _, quad => by
    refine PCosts.seq PCosts.sampleE (fun c _ ↦ PCosts.ite (fun _ ↦ trivial)
      fun _ ↦ PCosts.seq (PCosts.sumcheckRoundPoly 3 _) (fun _ _ ↦
        PCosts.seq (costsP_tailRounds n _ _) (fun r _ ↦ ?_) ?_) ?_) ?_
    · obtain ⟨rest, target⟩ := r
      trivial
    all_goals (try simp only [show max 3 2 = 3 from rfl])
    all_goals omega

theorem costsP_sampleQueriesAux (depth : ℕ) (hd1 : 1 ≤ depth) (hd : depth ≤ 64) :
    ∀ (fuel remaining : ℕ),
    PCosts G (sampleQueriesAux depth fuel remaining) (queryRounds depth remaining)
      fun qs ↦ qs.length ≤ remaining
  | 0, _ => Nat.zero_le _
  | fuel + 1, remaining => by
    have hper : 3 ≤ 192 / depth := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hq : queryRounds depth remaining = (remaining + 192 / depth - 1) / (192 / depth) := by
      simp [queryRounds, show 192 / depth ≠ 0 by omega]
    refine PCosts.ite (fun _ ↦ Nat.zero_le _) fun hr ↦ PCosts.seq PCosts.sampleE
      (fun c _ ↦ PCosts.seq (costsP_sampleQueriesAux depth hd1 hd fuel _) (fun qs hqs ↦ ?_) ?_)
      ?_
    · show (List.map _ (List.range (min (192 / depth) remaining)) ++ qs).length ≤ remaining
      simp only [List.length_append, List.length_map, List.length_range]
      omega
    · have hq' : queryRounds depth (remaining - min (192 / depth) remaining) =
          (remaining - min (192 / depth) remaining + 192 / depth - 1) / (192 / depth) := by
        simp [queryRounds, show 192 / depth ≠ 0 by omega]
      rw [hq', hq]
      generalize 192 / depth = d at hper ⊢
      have key : (remaining - min d remaining + d - 1) / d + 1 ≤ (remaining + d - 1) / d := by
        rcases le_total d remaining with h | h
        · rw [min_eq_left h, show remaining - d + d - 1 = remaining - 1 by omega]
          rw [show remaining + d - 1 = (remaining - 1) + d * 1 by omega,
            Nat.add_mul_div_left _ _ (by omega)]
        · rw [min_eq_right h, Nat.sub_self, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    · rw [hq]
      have h1 : 1 ≤ (remaining + 192 / depth - 1) / (192 / depth) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega

theorem costsP_sampleQueries (depth count : ℕ) (hd : 1 ≤ depth ∧ depth ≤ 64) :
    PCosts G (sampleQueries depth count) (queryRounds depth count) fun qs ↦ qs.length ≤ count :=
  costsP_sampleQueriesAux depth hd.1 hd.2 count count

/-- **The WHIR levels** from a message of `μ` variables cost `whirCostP`, when their query positions have at most
`64` bits. -/
theorem costsP_whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirStateT) (μ : ℕ),
      logN - s.folds.length = μ → queryDepthsLE μ levels = true →
      PCosts G (whirLevelsT logN laneFolds evaluateBasis index levels s) (whirCostP G μ levels) fun _ ↦ True
  | [], _, _, _, _, _ => trivial
  | [level], index, s, μ, hμ, hD => by
    simp only [queryDepthsLE, Bool.and_eq_true, decide_eq_true_eq] at hD
    simp only [whirCostP]
    generalize hP : 2 ^ (μ - level.fold) = P
    refine PCosts.seq (costsP_foldRounds level.fold s []) (fun r hr ↦ ?_) (by omega)
    obtain ⟨s', levelFolds⟩ := r
    simp only at hr
    have hm : logN - s'.folds.length = μ - level.fold := by rw [hr]; omega
    refine PCosts.seq (PCosts.readN _) (fun _ _ ↦ PCosts.seq (PCosts.pure0 _)
      (fun _ _ ↦ PCosts.seq (PCosts.grindP _) (fun _ _ ↦ PCosts.seq
        (costsP_sampleQueries _ level.queries (by rw [hm]; exact hD.1)) (fun queries hq ↦ ?_)
          ?_) ?_) ?_) ?_
    · refine PCosts.seq PCosts.sampleE (fun lam _ ↦ PCosts.seq
        (PCosts.queryP index queries) (fun words _ ↦ PCosts.seq
          (PCosts.sumcheckRoundPoly 3 _) (fun intro _ ↦ PCosts.seq
            (costsP_tailRounds _ _ _) (fun r _ ↦ ?_) ?_) ?_) ?_) ?_
      · obtain ⟨tailFolds, target⟩ := r
        exact (PCosts.require (n := 0) _).mono (Nat.zero_le _) fun _ _ ↦ trivial
      all_goals (try simp only [hm, hP, show max 3 2 = 3 from rfl])
      all_goals omega
    all_goals (try simp only [hm, hP])
    all_goals omega
  | level :: next :: rest, index, s, μ, hμ, hD => by
    rw [queryDepthsLE, Bool.and_eq_true, decide_eq_true_eq] at hD
    simp only [whirCostP]
    refine PCosts.seq (costsP_foldRounds level.fold s []) (fun r hr ↦ ?_) (by omega)
    obtain ⟨s', levelFolds⟩ := r
    simp only at hr
    have hm : logN - s'.folds.length = μ - level.fold := by rw [hr]; omega
    refine PCosts.seq (PCosts.commitP (H := μ - level.fold - next.fold + next.logInvRate) _
      (by simp only [hm])) (fun _ _ ↦
      PCosts.seq (PCosts.sampleN _) (fun _ _ ↦ PCosts.seq PCosts.readE
        (fun _ _ ↦ PCosts.seq (PCosts.sumcheckRoundPoly 3 _) (fun _ _ ↦
          PCosts.seq (PCosts.pure0 _) (fun _ _ ↦
          PCosts.seq (PCosts.grindP _) (fun _ _ ↦ PCosts.seq
            (costsP_sampleQueries _ level.queries (by rw [hm]; exact hD.1))
              (fun queries hq ↦ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · refine PCosts.seq PCosts.sampleE (fun lam _ ↦ PCosts.seq
        (PCosts.queryP index queries) (fun words _ ↦ PCosts.seq
          (PCosts.sumcheckRoundPoly 3 _) (fun intro _ ↦
            (costsP_whirLevels logN laneFolds evaluateBasis (next :: rest) (index + 1) _
              (μ - level.fold) (by rw [glue_folds]; exact hm) hD.2).mono ?_
              fun _ h ↦ h) ?_) ?_) ?_
      all_goals (try simp only [hm, show max 3 2 = 3 from rfl])
      all_goals omega
    all_goals (try simp only [hm, show max 3 2 = 3 from rfl])
    all_goals omega

/-- **WHIR** on a stack whose every ladder costs at most `W`. -/
theorem costsP_verifyWhir (logN logInvRate : ℕ) (target : E) (evaluateBasis : List E → E)
    (W : ℕ) (hW : ∀ levels, Whir.ladder logN logInvRate = some levels →
      queryDepthsLE logN levels = true ∧ whirCostP G logN levels ≤ W) :
    PCosts G (verifyWhirT logN logInvRate target evaluateBasis) (2 + W) fun _ ↦ True := by
  refine PCosts.seq (PCosts.liftOption _ 0) (fun config hc ↦ PCosts.seq
    (PCosts.sumcheckRoundPoly 3 _) (fun quad _ ↦
      ((costsP_whirLevels logN _ evaluateBasis config 0 _ logN rfl (hW config hc).1).mono
        ((hW config hc).2.trans (by omega)) fun _ h ↦ h)) ?_)
    (Nat.zero_le _)
  simp only [show max 3 2 = 3 from rfl]; omega

/-- **The stacked opening**: the batching challenge and WHIR. -/
theorem costsP_verifyStackedOpening (stackLog logInvRate : ℕ) (claims : List StackClaim)
    (W : ℕ) (hW : ∀ levels, Whir.ladder stackLog logInvRate = some levels →
      queryDepthsLE stackLog levels = true ∧ whirCostP G stackLog levels ≤ W) :
    PCosts G (verifyStackedOpening stackLog logInvRate claims) (1 + (2 + W)) fun _ ↦ True := by
  rw [verifyStackedOpening_eq_target]
  exact PCosts.seq PCosts.sampleE (fun _ _ ↦
    (costsP_verifyWhir _ _ _ _ W hW).mono (by omega) fun _ h ↦ h) (by omega)

end Whir

/-! ## The prover's runner -/

/-- **The prover's runner**, against a program of `PCosts (2 fuel + 2)` cost `n`, from a script whose commitments
have rows of at most `192` words, makes at most `n` block calls. -/
theorem cost_runFromWithHashP (fuel : ℕ) {α β : Type} :
    ∀ (P : Prog α) (S : Option (Script β)) (sp : Sponge) (cs : List Tree) (n : ℕ)
      (Q : α → Prop), PCosts (2 * fuel + 2) P n Q → OWordsLE 192 S →
      QC (LeanVM.Prover.runFromWithHash callKeccak256 callKeccakF1600 fuel P S sp cs) n := by
  intro P
  induction P with
  | ret a => intros; exact qc_pure _ _
  | fail => intros; exact qc_pure _ _
  | read k ih =>
    intro S sp cs n Q hp hS
    simp only [LeanVM.Prover.runFromWithHash]
    refine (qc_absorb _ _ _).bind_le (fun sp' ↦ (ih _ _ _ cs (n - 1) Q (hp.2 _)
      (oWordsLE_afterSend hS)).bind_le (fun _ ↦ qc_pure _ 0) le_rfl) ?_
    have := hp.1
    omega
  | sample k ih =>
    intro S sp cs n Q hp hS
    simp only [LeanVM.Prover.runFromWithHash]
    refine (qc_squeeze _).bind_le (fun r ↦ ih _ _ _ cs (n - 1) Q (hp.2 _)
      (oWordsLE_afterSample _ hS)) ?_
    have := hp.1
    omega
  | grind bits k ih =>
    intro S sp cs n Q hp hS
    simp only [LeanVM.Prover.runFromWithHash]
    refine (qc_findNonceM _ _ _).bind_le (b := 2 + ((n - (2 * fuel + 2)) + 0))
      (fun o ↦ ?_) ?_
    · split
      · exact qc_pure _ _
      · exact (qc_powStepM _ _).bind_le (fun r ↦ (ih _ _ cs (n - (2 * fuel + 2)) Q hp.2
          (oWordsLE_afterGrind hS)).bind_le (fun _ ↦ qc_pure _ 0) le_rfl) le_rfl
    · have := hp.1
      omega
  | commit ht w k ih =>
    intro S sp cs n Q hp hS
    simp only [LeanVM.Prover.runFromWithHash]
    refine (qc_buildTree ht _ 12 fun p ↦ ?_).bind_le (b := 1 + (1 + ((n - tc ht) + 0)))
      (fun tree ↦ (qc_absorb _ _ _).bind_le (fun _ ↦
        (qc_absorb _ _ _).bind_le (fun _ ↦ (ih _ _ _ (n - tc ht) Q hp.2
          (oWordsLE_afterCommit hS)).bind_le (fun _ ↦ qc_pure _ 0) le_rfl) le_rfl) le_rfl) ?_
    · have := length_wordOf_le hS p
      omega
    · have h1 := hp.1
      unfold tc at h1 ⊢
      omega
  | query i ps k ih =>
    intro S sp cs n Q hp hS
    simp only [LeanVM.Prover.runFromWithHash]
    split
    · exact qc_pure _ _
    · exact (ih _ _ _ cs n Q (hp _) (oWordsLE_afterQuery _ hS)).bind_le (fun _ ↦ qc_pure _ 0)
        (by rw [Nat.add_zero])

/-! ## The opening -/

/-- **WHIR's blocks over the ladders of at most `v` variables are at most `W`** (with query positions of at most
`64` bits), at the proof-of-work cost `G`. -/
def WhirLE (G v W : ℕ) : Prop :=
  ∀ μ ≤ v, ∀ levels, Whir.ladder μ logInvRate = some levels →
    queryDepthsLE μ levels = true ∧ whirCostP G μ levels ≤ W

/-- **The prover's opening, tight**: its IV (at most `B` blocks), its seed's permutation, the root's two
absorptions, the out-of-domain point (at most `v` hashes), and the runner on the stacked opening. -/
theorem cost_proveClaimWithH_tight (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment)
    (claim : Claim) (v B W : ℕ) (hv : claim.point.length ≤ v) (hB : 82 + 24 * v < 136 * B)
    (hW : WhirLE (2 * fuel + 2) v W) :
    QC (E2ECompleteness.Pcs.proveClaimWithH callKeccak256 callKeccakF1600 fuel tree table c claim)
      (B + 1 + 2 + v + (1 + (2 + W))) := by
  unfold E2ECompleteness.Pcs.proveClaimWithH
  refine (qc_pcsSpongeWithH c claim B (by omega)).bind_le (fun sp ↦ (qc_absorb _ _ _).bind_le
    (fun sp ↦ (qc_absorb _ _ _).bind_le (fun sp ↦ ((qc_oodPointWithH _ _).mono hv).bind_le
      (fun z ↦ (cost_runFromWithHashP fuel _ _ sp [tree] _ _
        (costsP_verifyStackedOpening _ _ _ W (hW _ hv))
        (wordsLE_pcsOpeningScript _ table z c claim)).bind_le
          (fun _ ↦ qc_pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) (by omega)

/-- **The tight opening's calls** for claims of at most `v` coordinates, WHIR bounded by `W`. -/
def qpoW (v W : ℕ) : ℕ := V5zCore.PlainZkTable.blk v + 1 + 2 + v + (1 + (2 + W))

/-- **An opening of a claim of at most `v` coordinates makes at most `qpoW v W` calls of `π`**, `W` bounding
WHIR's blocks at `nonceFuel`. -/
theorem queryCost_proveClaimWith_tight (tree : Tree) (t : Array K) (c : Commitment) (cl : Claim) (v W : ℕ)
    (hv : cl.point.length ≤ v) (hvb : v ≤ 28) (hW : WhirLE (2 * nonceFuel + 2) v W) :
    Common.QueryCostAtMost (proveClaimWith queryPermutation nonceFuel tree t c cl) permutationCallCost (qpoW v W) := by
  rw [E2ECompleteness.Pcs.proveClaimWith_eqH]
  have e : E2ECompleteness.Pcs.proveClaimWithH (keccak256With queryPermutation) queryPermutation nonceFuel tree
      t c cl = simulateQ V5zCore.PlainZkTable.implR
        (E2ECompleteness.Pcs.proveClaimWithH callKeccak256 callKeccakF1600 nonceFuel tree t c cl) :=
    (E2ECompleteness.Pcs.simulateQ_proveClaimWithH V5zCore.PlainZkTable.implR _ _ _ _ _).symm
  rw [e]
  exact V5z.StepWT.costR (cost_proveClaimWithH_tight nonceFuel tree t c cl v (V5zCore.PlainZkTable.blk v) W hv
    (by unfold V5zCore.PlainZkTable.blk; omega) hW)

end V5z.TightCost

/-- info: 'V5z.TightCost.queryCost_proveClaimWith_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.TightCost.queryCost_proveClaimWith_tight
