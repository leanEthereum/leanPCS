-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `PostLam`): the first lane challenge's input is unpredictable on the answer's fibre. The
-- sponge is leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/LeanVmVerifier.lean`'s `duplexInput`).
import ZK5End.PostLamTail
import ZK5End.RankGood
import ZK5End.PhaseGoodDefs

/-!
# The first lane challenge is fresh on the answer's fibre

After `λ` the sponge waits with `c₀`, `c₂` (the first round's scalars), so the first lane challenge's input
`x0` reads `c₀` back as its challenge (`challengeOf_x0`). On the fibre `{r : t_r(z) = o}` `c₀` takes each value on
`1/|E|` of it (`RankFirstMsg`), so an input `x` of the edges is `x0` for at most `|fib|/|E|` masks.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt V5zCore.PlainZkTable V5zCore.PlainZkTable.CoinsAlt
open scoped ENNReal

set_option autoImplicit false
set_option linter.deprecated false

namespace V5z.StepWT

noncomputable section

theorem challengeOf_duplexInput (y : KeccakState) (a : E) (tg : ℕ) (rest : List (E × ℕ)) :
    challengeOf (duplexInput ⟨y, (a, tg) :: rest⟩) = a := by
  unfold challengeOf duplexInput
  rw [lane_eq' _ 0 (by norm_num), lane_eq' _ 1 (by norm_num), lane_eq' _ 2 (by norm_num)]
  simp [pendingLanes, LeanVM.Parameters.ofLimbs_limb]

/-- **The first scalar sent after `λ` is `c₀`** (the first round's constant coefficient), when WHIR's ladder exists. -/
theorem msgOf_tailS0 (n : ℕ) (hL : (Whir.ladder n logInvRate).isSome) (t : Array K) (c : Commitment) (claim : Claim)
    (q : List E × E × Sponge) :
    Script.msgOf (tailS0 n t c claim q) = firstC0 n q.1 claim.point q.2.1 t := by
  obtain ⟨cfg, hcfg⟩ := Option.isSome_iff_exists.1 hL
  unfold tailS0 pcsOpeningScript
  simp only [hcfg]
  rfl

/-- **The first lane challenge's input reads `c₀` back**: its challenge is `c₀` (reads with an empty queue). -/
theorem challengeOf_x0 (n : ℕ) (hL : (Whir.ladder n logInvRate).isSome) (t : Array K) (c : Commitment)
    (claim : Claim) (q : List E × E × Sponge) (hq : q.2.2.pending = []) :
    challengeOf (x0 n t c claim q) = firstC0 n q.1 claim.point q.2.1 t := by
  unfold x0
  rw [← msgOf_tailS0 n hL t c claim q]
  rcases q with ⟨zo, lam, ⟨st, pend⟩⟩
  simp only at hq
  subst hq
  exact challengeOf_duplexInput st _ dsObserve _

/-! ### The simulator's `π` with no programmed edge -/

/-- **`tailAfter` under a monad morphism.** -/
theorem tailAfter_isHom {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    {φ : ∀ {α : Type}, m α → n α} (h : Coins.IsHom (m := m) (n := n) @φ) (F : KeccakState → m KeccakState)
    (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) :
    φ (tailAfter F t c claim q) = tailAfter (fun x ↦ φ (F x)) t c claim q := by
  simp only [tailAfter, h.bind, h.reads, h.laneRounds, h.buildTree, h.absorb', h.samples, h.findNonce]
  refine bind_congr fun r ↦ bind_congr fun r' ↦ bind_congr fun r'' ↦ bind_congr fun _ ↦ bind_congr fun _ ↦
    bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun o ↦ ?_
  rcases o with _ | nonce
  · simp only [h.pure]
  · simp only [h.bind, h.pure, h.powStep, h.queries]

/-- **`tailAfter` over the simulator's `π` with no programmed edge** is `tailAfter` over the lazily sampled
permutation. -/
theorem tailAfter_simPerm_run (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) (E₀ : Edges) :
    (tailAfter simPerm t c claim q).run (E₀, []) = (tailAfter edgePerm t c claim q).run (E₀, []) := by
  have h1 : tailAfter simPerm t c claim q = simulateQ progOracle (tailAfter queryPermutation t c claim q) :=
    (tailAfter_isHom (Coins.isHom_simulateQ progOracle) queryPermutation t c claim q).symm
  have h2 : tailAfter (edgePerm (A := PermutationEdges KeccakState)) t c claim q =
      simulateQ edgeOracle (tailAfter queryPermutation t c claim q) :=
    (tailAfter_isHom (Coins.isHom_simulateQ edgeOracle) queryPermutation t c claim q).symm
  rw [h1, h2, prog_run_eq_edge]

/-! ### One mask -/

open Classical in
/-- **The coins after `λ` for one table**: from edges `E₀` (no programmed edge), the opening after `λ` gives coins in
`Bc` with at most the share after `λ`, plus `δfail`, the first lane challenge's local cost and `εaft`. -/
theorem prEvent_tail_le (nq Lb : ℕ) (t : Array K) (c : Commitment) (claim : Claim) (hn : 7 ≤ claim.point.length)
    (hn28 : claim.point.length ≤ 28) (hN : 2 * Lb ≤ Fintype.card KeccakState) (hq0 : q0 claim.point.length ≤ 256)
    (hper : 0 < 192 / (claim.point.length - 5)) (hnq : nq ≤ q0 claim.point.length) (q : List E × E × Sponge)
    (hq : q.2.2.pending = []) (E₀ : Edges) (hs : E₀.length + 2 ^ 26 ≤ Lb) (zz : List E)
    (Bc : V5zCore.OpenCoins claim.point.length 1 nq → Prop) :
    Pr{let x ← (tailAfter simPerm t c claim q).run' (E₀, [])}[
        Bc (Coins.mkCoins claim.point.length nq zz ⟨q.2.1, x.1, x.2⟩)] ≤
      shareAfter Bc (fun _ i ↦ zz.getD i 0) q.2.1 + δfail +
        (εq ((E₀, []) : Edges × PermutationEdges KeccakState) (x0 claim.point.length t c claim q) +
          εaft claim.point.length Lb) := by
  have hR := interpR_tailAfterC (A := PermutationEdges KeccakState) t c claim q hn
  have e1 : Pr{let x ← (tailAfter simPerm t c claim q).run' (E₀, [])}[
        Bc (Coins.mkCoins claim.point.length nq zz ⟨q.2.1, x.1, x.2⟩)] =
      Pr{let p ← (interpR (tailAfterC (A := PermutationEdges KeccakState) claim.point.length t c claim
        q).erase).run (E₀, [])}[Bc (Coins.mkCoins claim.point.length nq zz p.1.2)] := by
    rw [hR, StateT.run'_eq, tailAfter_simPerm_run, StateT.run_map, prEvent_map, prEvent_map]
  rw [e1]
  refine ((close _ _).prEvent_le _).trans ?_
  exact add_le_add (ideal_tailAfterC _ nq hn hper hnq t c claim q _ zz Bc)
    (badB_tailAfterC _ Lb hn hn28 hN t c claim q hq hq0 _ hs)

/-! ### Over the answer's fibre -/

open Classical in
/-- **The first lane challenge's local cost, summed over a fibre** on which `c₀` takes each value on `1/|E|` of it:
at most `|fib| · |E₀| (|E|⁻¹ + |KeccakState|⁻¹)`. -/
theorem sum_εq_x0_le {ι : Type} (F : Finset ι) (tb : ι → Array K) (n : ℕ) (hL : (Whir.ladder n logInvRate).isSome)
    (c : Commitment) (claim : Claim) (q : List E × E × Sponge) (hq : q.2.2.pending = [])
    (hrank : ∀ v, (F.filter fun r ↦ firstC0 n q.1 claim.point q.2.1 (tb r) = v).card * Fintype.card E = F.card)
    (E₀ : Edges) :
    ∑ r ∈ F, εq ((E₀, []) : Edges × PermutationEdges KeccakState) (x0 n (tb r) c claim q) ≤
      F.card * (E₀.length * ((Fintype.card E : ℝ≥0∞)⁻¹ + nInv)) := by
  have hE0 : (Fintype.card E : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have hEt : (Fintype.card E : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcard : ∀ v, ((F.filter fun r ↦ firstC0 n q.1 claim.point q.2.1 (tb r) = v).card : ℝ≥0∞) =
      F.card * (Fintype.card E : ℝ≥0∞)⁻¹ := fun v ↦ by
    rw [← div_eq_mul_inv, ENNReal.eq_div_iff hE0 hEt, mul_comm]
    exact_mod_cast hrank v
  have hpt : ∀ r ∈ F, εq ((E₀, []) : Edges × PermutationEdges KeccakState) (x0 n (tb r) c claim q) ≤
      ∑ e ∈ E₀.toFinset, (if firstC0 n q.1 claim.point q.2.1 (tb r) = challengeOf e.1 then 1 else 0) +
        (E₀.length : ℝ≥0∞) * nInv := by
    intro r _
    refine (εq_le _ _).trans (add_le_add ?_ le_rfl)
    split_ifs with hd
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hd
      have hm := mem_of_forwardLookup hy
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun e : KeccakState × KeccakState ↦
        if firstC0 n q.1 claim.point q.2.1 (tb r) = challengeOf e.1 then (1 : ℝ≥0∞) else 0)
        (fun _ _ ↦ zero_le) (List.mem_toFinset.2 hm))
      rw [if_pos (by rw [← challengeOf_x0 n hL (tb r) c claim q hq])]
    · exact zero_le
  calc ∑ r ∈ F, εq ((E₀, []) : Edges × PermutationEdges KeccakState) (x0 n (tb r) c claim q)
      ≤ ∑ r ∈ F, (∑ e ∈ E₀.toFinset, (if firstC0 n q.1 claim.point q.2.1 (tb r) = challengeOf e.1 then 1 else 0) +
          (E₀.length : ℝ≥0∞) * nInv) := Finset.sum_le_sum hpt
    _ = ∑ e ∈ E₀.toFinset, ((F.filter fun r ↦ firstC0 n q.1 claim.point q.2.1 (tb r) = challengeOf e.1).card :
          ℝ≥0∞) + F.card * ((E₀.length : ℝ≥0∞) * nInv) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.card_filter]
        push_cast
        rfl
    _ ≤ E₀.length * (F.card * (Fintype.card E : ℝ≥0∞)⁻¹) + F.card * ((E₀.length : ℝ≥0∞) * nInv) := by
        refine add_le_add ?_ le_rfl
        simp only [hcard, Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast List.toFinset_card_le E₀
    _ = _ := by ring

open Classical in
/-- **The coins after `λ`, summed over a fibre**: tables `tb r` on which `c₀` takes each value on `1/|E|` of the
fibre, from edges `E₀` (no programmed edge): the coins fall in `Bc` with at most `|fib|` times the share after `λ`,
plus `δfail + εaft + |E₀| (|E|⁻¹ + |KeccakState|⁻¹)`. -/
theorem sum_fib_tail_le {ι : Type} (F : Finset ι) (tb : ι → Array K) (nq Lb : ℕ) (c : Commitment) (claim : Claim)
    (hn : 7 ≤ claim.point.length) (hn28 : claim.point.length ≤ 28) (hN : 2 * Lb ≤ Fintype.card KeccakState)
    (hq0 : q0 claim.point.length ≤ 256) (hper : 0 < 192 / (claim.point.length - 5))
    (hnq : nq ≤ q0 claim.point.length) (hL : (Whir.ladder claim.point.length logInvRate).isSome)
    (q : List E × E × Sponge) (hq : q.2.2.pending = [])
    (hrank : ∀ v, (F.filter fun r ↦ firstC0 claim.point.length q.1 claim.point q.2.1 (tb r) = v).card *
      Fintype.card E = F.card)
    (E₀ : Edges) (hs : E₀.length + 2 ^ 26 ≤ Lb) (zz : List E) (Bc : V5zCore.OpenCoins claim.point.length 1 nq → Prop) :
    ∑ r ∈ F, Pr{let x ← (tailAfter simPerm (tb r) c claim q).run' (E₀, [])}[
        Bc (Coins.mkCoins claim.point.length nq zz ⟨q.2.1, x.1, x.2⟩)] ≤
      F.card * (shareAfter Bc (fun _ i ↦ zz.getD i 0) q.2.1 +
        (δfail + εaft claim.point.length Lb + E₀.length * ((Fintype.card E : ℝ≥0∞)⁻¹ + nInv))) := by
  calc _ ≤ ∑ r ∈ F, (shareAfter Bc (fun _ i ↦ zz.getD i 0) q.2.1 + δfail + εaft claim.point.length Lb +
          εq ((E₀, []) : Edges × PermutationEdges KeccakState) (x0 claim.point.length (tb r) c claim q)) :=
        Finset.sum_le_sum fun r _ ↦ (prEvent_tail_le nq Lb (tb r) c claim hn hn28 hN hq0 hper hnq q hq E₀ hs zz
          Bc).trans (le_of_eq (by ring))
    _ = F.card * (shareAfter Bc (fun _ i ↦ zz.getD i 0) q.2.1 + δfail + εaft claim.point.length Lb) +
          ∑ r ∈ F, εq ((E₀, []) : Edges × PermutationEdges KeccakState) (x0 claim.point.length (tb r) c claim q) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ F.card * (shareAfter Bc (fun _ i ↦ zz.getD i 0) q.2.1 + δfail + εaft claim.point.length Lb) +
          F.card * (E₀.length * ((Fintype.card E : ℝ≥0∞)⁻¹ + nInv)) :=
        add_le_add le_rfl (sum_εq_x0_le F tb _ hL c claim q hq hrank E₀)
    _ = _ := by ring

end

end V5z.StepWT
