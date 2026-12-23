-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `PostLam` (`SimCoins.lean`) at `W` and `T`.
import ZK5End.PostLamFib
import ZK5End.AdaptCutFibExp
import ZK5End.AdaptCutOodInv
import ZK5End.SimCoinsGrind

/-!
# The coins after `λ` are fresh: `PostLam` at `W` and `T`

In the computed coins `simCoinsM` the run splits over the mask-free commitment `ws`, the answer `o`, `mid`'s output
`y`, and the mask uniform on the answer's fibre (`expect_preOne_true`). At a kept claim, the opening up to `λ`
(`lamPre`) reads no mask and recomputes the commitment's out-of-domain point (`simCommitPre_run_lamPre`); after it,
summed over the fibre, the coins after `λ` fall in `B` with at most `|fib|` times their share plus
`εT Lb = δfail + εaft n Lb + Lb (|E|⁻¹ + |KeccakState|⁻¹)` (`sum_fib_tail_le`: the first lane challenge reads the
first round's `c₀`, equidistributed on the fibre at the rank's good points `G`, `RankFirstMsg`). Off `G` the bound is
`1`, of mass `Pr_{iid}[¬ G] + εz`.

* **`postLam_gen`**: `PostLam L nq good (εpostL L εG)` for a layout with the rank at `G` (`HasRank`).
* **`postLam_W`**, **`postLam_T`**: at `wLayout`, `goodW`, `nq ≤ q0 26`, and `tLayout`, `goodT`, `nq ≤ q0 28`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient PcsQuotient5 WhirView
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt V5zCore.PlainZkTable V5zCore.PlainZkTable.CoinsAlt
open scoped ENNReal

set_option autoImplicit false
set_option linter.deprecated false

namespace V5z.StepWT

noncomputable section

/-- The tail's cost from at most `Lb` edges. -/
def εT (n Lb : ℕ) : ℝ≥0∞ := δfail + εaft n Lb + Lb * ((Fintype.card E : ℝ≥0∞)⁻¹ + nInv)

/-- `λ`'s squeeze leaves an empty queue. -/
theorem lamPre_pending (root : Digest) (c : Commitment) (claim : Claim) (s : SimState) :
    ∀ q ∈ support ((lamPre simPerm root c claim).run s), q.1.2.2.pending = [] := by
  intro q hq
  unfold lamPre at hq
  simp only [StateT.run_bind, mem_support_bind_iff] at hq
  obtain ⟨a, -, b, -, d, -, e, -, f, hf, hq⟩ := hq
  simp only [squeeze, duplex, bind_assoc, pure_bind, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hf
  obtain ⟨g, -, rfl⟩ := hf
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
  subst hq
  rfl

variable (L : V5zCore.Layout)

open Classical in
/-- **The computed coins after a kept claim**, for one mask: the opening up to `λ`, then the coins after `λ`. -/
theorem expect_coinsContM_kept (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K) (nq : ℕ)
    (w : SimPre) (r : Fin L.maskDim → K) (o : E) (st : σ) (claim : Claim) (s : SimState)
    (hf : ¬ flagOf L good D (preOut L w r o (.inr (st, ⟨w.root, o⟩, claim))) = true)
    (F : Option (List E × V5zCore.OpenCoins L.n 1 nq) → ℝ≥0∞) :
    expect ((coinsContM L fake good D nq (preOut L w r o (.inr (st, ⟨w.root, o⟩, claim)))).run' s) F =
      ∑' p, Pr{let x ← (lamPre simPerm w.root ⟨w.root, o⟩ claim).run s}[x = p] *
        expect ((tailAfter simPerm (hybTable L fake D r w.z o claim) ⟨w.root, o⟩ claim p.1).run' p.2)
          (fun x ↦ F (some (claim.point, Coins.mkCoins L.n nq w.z ⟨p.1.2.1, x.1, x.2⟩))) := by
  unfold coinsContM
  rw [if_neg hf]
  simp only [preOut]
  rw [run'_map_eq, expect_map, coinTail, run'_bind_eq, expect_bind]
  refine tsum_congr fun p ↦ ?_
  rw [run'_map_eq, expect_map]
  rfl

open Classical in
/-- A cut claim or a verdict gives no coins. -/
theorem expect_coinsContM_none (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K) (nq : ℕ)
    (w : SimPre) (r : Fin L.maskDim → K) (o : E) (e : Bool ⊕ (σ × Commitment × Claim)) (s : SimState)
    (B : List E → V5zCore.OpenCoins L.n 1 nq → Prop)
    (h : flagOf L good D (preOut L w r o e) = true ∨ ∃ b, e = .inl b) :
    expect ((coinsContM L fake good D nq (preOut L w r o e)).run' s) (fun a ↦ if InB B a then 1 else 0) = 0 := by
  rcases h with h | ⟨b, rfl⟩
  · unfold coinsContM
    rw [if_pos h, StateT.run'_eq, StateT.run_pure, map_pure, expect_pure]
    simp [InB]
  · simp [coinsContM, preOut, flagOf, StateT.run'_eq, expect_pure, InB]

open Classical in
/-- **One answer and one `mid` output, summed over the fibre**: at a commitment whose out-of-domain point the
opening up to `λ` recomputes and where the rank holds, the coins fall in `B` with at most their expected share plus
`εT`, the fibre's mass times. -/
theorem inner_post_le (hn7 : 7 ≤ L.n) (hn28 : L.n ≤ 28) (hq0 : q0 L.n ≤ 256) (hper : 0 < 192 / (L.n - 5))
    (hL : (Whir.ladder L.n logInvRate).isSome) (nq : ℕ) (hnq : nq ≤ q0 L.n) (fake : Bool) (good : List E → Prop)
    (hinv : MasksInvisibleAt L good) (hglen : ∀ pt, good pt → pt.length = L.n) {σ : Type}
    (D : Fin L.dataDim → K) (B : List E → V5zCore.OpenCoins L.n 1 nq → Prop) (w : SimPre) (o : E)
    (e : Bool ⊕ (σ × Commitment × Claim)) (s : SimState) (hs2 : s.2 = []) (Lb : ℕ)
    (hN : 2 * Lb ≤ Fintype.card KeccakState) (hsL : s.1.length + (10 + L.n) + 2 ^ 26 ≤ Lb)
    (hood : ∀ (c : Commitment) (claim : Claim), c.root = w.root → claim.point.length = L.n → ∀ root : Digest,
      ∀ q ∈ support ((lamPre simPerm root c claim).run s), q.1.1 = w.z)
    (hrank : ∀ pt, good pt → ∀ (claim : Claim) (lam v : E),
      ((fib L D w.z o).filter fun r ↦ firstC0 L.n w.z pt lam (hybTable L fake D r w.z o claim) = v).card *
        Fintype.card E = (fib L D w.z o).card) :
    ∑ r ∈ fib L D w.z o, μm L r *
        expect ((coinsContM L fake good D nq (preOut L w r o e)).run' s) (fun a ↦ if InB B a then 1 else 0) ≤
      ∑ r ∈ fib L D w.z o, μm L r * expect ((coinsContM L fake good D nq (preOut L w r o e)).run' s)
          (optVal fun pt co ↦ shareAfter (B pt) co.z co.lam) +
        (∑ r ∈ fib L D w.z o, μm L r) * εT L.n Lb := by
  -- a cut claim or a verdict
  have hzero : (∀ r, flagOf L good D (preOut L w r o e) = true ∨ ∃ b, e = .inl b) →
      ∑ r ∈ fib L D w.z o, μm L r *
        expect ((coinsContM L fake good D nq (preOut L w r o e)).run' s) (fun a ↦ if InB B a then 1 else 0) = 0 :=
    fun h ↦ Finset.sum_eq_zero fun r _ ↦ by rw [expect_coinsContM_none L fake good D nq w r o e s B (h r), mul_zero]
  rcases e with b | ⟨st, c, claim⟩
  · rw [hzero fun _ ↦ Or.inr ⟨b, rfl⟩]
    exact zero_le
  by_cases hf : flagOf L good D (preOut L w 0 o (.inr (st, c, claim))) = true
  · rw [hzero fun r ↦ Or.inl (by rw [flagOf_preOut_congr L good hinv D w o _ r 0]; exact hf)]
    exact zero_le
  -- a kept claim
  obtain ⟨hc, hg, -⟩ := flagOf_false L good D 0 _ _ st c claim hf
  have hlen := hglen _ hg
  subst hc
  have hfr : ∀ r, ¬ flagOf L good D (preOut L w r o (.inr (st, ⟨w.root, o⟩, claim))) = true := fun r ↦ by
    rw [flagOf_preOut_congr L good hinv D w o _ r 0]; exact hf
  simp only [μm_eq, ← Finset.mul_sum]
  simp only [expect_coinsContM_kept L fake good D nq w _ o st claim s (hfr _)]
  set F := fib L D w.z o with hF
  -- the share does not read the coins after `λ`
  have h2 : ∀ (r : Fin L.maskDim → K) (p : (List E × E × Sponge) × SimState), expect ((tailAfter simPerm (hybTable L fake D r w.z o claim) ⟨w.root, o⟩ claim p.1).run' p.2)
      (fun x ↦ optVal (fun pt co ↦ shareAfter (B pt) co.z co.lam)
        (some (claim.point, Coins.mkCoins L.n nq w.z ⟨p.1.2.1, x.1, x.2⟩))) =
      shareAfter (B claim.point) (fun _ i ↦ w.z.getD i 0) p.1.2.1 := fun r p ↦ by
    show expect _ (fun _ ↦ shareAfter (B claim.point) (fun _ i ↦ w.z.getD i 0) p.1.2.1) = _
    exact expect_const _ _
  simp only [h2]
  have h1 : ∀ (r : Fin L.maskDim → K) (p : (List E × E × Sponge) × SimState), expect ((tailAfter simPerm (hybTable L fake D r w.z o claim) ⟨w.root, o⟩ claim p.1).run' p.2)
      (fun x ↦ if InB B (some (claim.point, Coins.mkCoins L.n nq w.z ⟨p.1.2.1, x.1, x.2⟩)) then 1 else 0) =
      Pr{let x ← (tailAfter simPerm (hybTable L fake D r w.z o claim) ⟨w.root, o⟩ claim p.1).run' p.2}[
        B claim.point (Coins.mkCoins L.n nq w.z ⟨p.1.2.1, x.1, x.2⟩)] := fun r p ↦ by
    rw [← expect_ind]
    congr 1
    funext x
    simp [InB]
  simp only [h1]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable, ← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
  simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hstep : ∀ b ∈ support ((lamPre simPerm w.root ⟨w.root, o⟩ claim).run s),
      ∑ i ∈ F, Pr{let x ← (tailAfter simPerm (hybTable L fake D i w.z o claim) ⟨w.root, o⟩ claim b.1).run' b.2}[
          B claim.point (Coins.mkCoins L.n nq w.z ⟨b.1.2.1, x.1, x.2⟩)] ≤
        F.card * shareAfter (B claim.point) (fun _ i ↦ w.z.getD i 0) b.1.2.1 + F.card * εT L.n Lb := by
    intro b hb
    have hood' : b.1.1 = w.z := hood ⟨w.root, o⟩ claim rfl hlen w.root b hb
    have hpend := lamPre_pending w.root ⟨w.root, o⟩ claim s b hb
    obtain ⟨hbl, hb2⟩ := lamPre_len w.root ⟨w.root, o⟩ claim 6 (by rw [hlen]; omega) s b hb
    have hb2' : b.2 = (b.2.1, []) := Prod.ext rfl (hb2.trans hs2)
    rw [hb2']
    rw [hlen] at hbl
    have hrank' : ∀ v, (F.filter fun r ↦ firstC0 L.n b.1.1 claim.point b.1.2.1
        (hybTable L fake D r w.z o claim) = v).card * Fintype.card E = F.card := fun v ↦ by
      rw [hood']; exact hrank claim.point hg claim _ v
    refine (sum_fib_tail_le F (fun r ↦ hybTable L fake D r w.z o claim) L.n nq Lb ⟨w.root, o⟩ claim hlen hn7 hn28
      hN hq0 hper hnq hL b.1 hpend hrank' b.2.1 (by omega) w.z (B claim.point)).trans ?_
    rw [← mul_add]
    refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
    unfold εT
    gcongr
    exact_mod_cast (show b.2.1.length ≤ Lb by omega)
  refine (mul_le_mul' le_rfl (tsum_le_of_support _ _ _ hstep)).trans (le_of_eq ?_)
  rw [tsum_add_le, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, mul_add]
  ring

/-! ### The assembly -/

/-- Pointwise below `g + c` on the support: on average below `E[g] + c`. -/
theorem tsum_le_add_const_of_support {γ : Type} (X : ProbComp γ) (f g : γ → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ a ∈ support X, f a ≤ g a + c) :
    ∑' a, Pr{let y ← X}[y = a] * f a ≤ ∑' a, Pr{let y ← X}[y = a] * g a + c := by
  refine (tsum_le_of_support X f (fun a ↦ g a + c) h).trans ?_
  rw [tsum_add_le, ENNReal.tsum_mul_right]
  exact add_le_add le_rfl (mul_le_of_le_one_left' (tsum_prEvent_le_one X))

/-- **`PostLam`'s bound**: the rank's bad points `εG`, the commitment's `εz`, the tail's `εT` from
`Lb = Qpre + Q + 2^28` edges. -/
def εpostL (L : V5zCore.Layout) (εG : ℝ≥0∞) (Q Qpre : ℕ) : ℝ≥0∞ :=
  εG + εz L.n Qpre + εT L.n (Qpre + Q + 2 ^ 28)

/-- **The rank at the points `G`**: on the answer's fibre, the first round's `c₀` of the hybrid's table is
equidistributed, at every good claim point, `λ` and value. -/
def HasRank (L : V5zCore.Layout) (good G : List E → Prop) : Prop :=
  ∀ (fake : Bool) (D : Fin L.dataDim → K) (z : List E), G z → ∀ pt, good pt → ∀ (claim : Claim) (lam o v : E),
    ((fib L D z o).filter fun r ↦ firstC0 L.n z pt lam (hybTable L fake D r z o claim) = v).card *
      Fintype.card E = (fib L D z o).card

set_option exponentiation.threshold 2000 in
theorem one_le_εT (n Lb : ℕ) (h : ¬ 2 * Lb ≤ Fintype.card KeccakState) : 1 ≤ εT n Lb := by
  have hc : Fintype.card KeccakState = 2 ^ 1600 := by convert card_state
  rw [hc] at h
  have hE : (Fintype.card E : ℝ≥0∞) = 2 ^ 192 := by
    have h' : Fintype.card E = 2 ^ 192 := by convert LeanVM.Protocol.card_E
    rw [h', Nat.cast_pow, Nat.cast_ofNat]
  have hL : (2 : ℝ≥0∞) ^ 192 ≤ Lb := by
    have : 2 ^ 192 ≤ Lb := by
      by_contra hl
      push Not at hl
      apply h
      calc 2 * Lb ≤ 2 * 2 ^ 192 := by omega
        _ = 2 ^ 193 := (pow_succ' 2 192).symm
        _ ≤ 2 ^ 1600 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact_mod_cast this
  unfold εT
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (mul_le_mul' hL le_self_add)
  rw [hE, ENNReal.mul_inv_cancel (by simp) (by simp)]

open Classical in
/-- **`PostLam` for a layout** with the rank at the points `G`, whose bad mass at uniform points is `εG`. -/
theorem postLam_gen (hn7 : 7 ≤ L.n) (hn28 : L.n ≤ 28) (hq0 : q0 L.n ≤ 256) (hper : 0 < 192 / (L.n - 5))
    (hL : (Whir.ladder L.n logInvRate).isSome) (hh1 : 1 ≤ height L.n)
    (hhb : 2 ^ height L.n + 2 * L.n + 10 + 2 ^ 26 ≤ 2 ^ 28) (nq : ℕ) (hnq : nq ≤ q0 L.n) (good : List E → Prop)
    (hinv : MasksInvisibleAt L good) (hglen : ∀ pt, good pt → pt.length = L.n) (G : List E → Prop)
    (hrank : HasRank L good G) {εG : ℝ≥0∞} (hG : Pr{let z ← iidE L.n}[¬ G z] ≤ εG) :
    PostLam L nq good (εpostL L εG) := by
  intro fake D σ mid Q Qpre E₀ hE hQ B
  set Lb := Qpre + Q + 2 ^ 28 with hLb
  by_cases hbig : 2 * Lb ≤ Fintype.card KeccakState
  swap
  · refine (prEvent_le_one _).trans ((one_le_εT L.n Lb hbig).trans ?_)
    exact le_add_left (le_add_left le_rfl)
  rw [← expect_ind]
  unfold simCoinsM
  rw [expect_preOne_true, expect_preOne_true]
  -- the commitment's bad points
  have hGz : Pr{let ws ← (simCommitPre L.n).run (E₀, [])}[¬ G ws.1.z] ≤ εG + εz L.n Qpre :=
    prEvent_simCommitPre_le L.n hh1 (by omega) (fun z ↦ ¬ G z) hG E₀ hE
  have hstep : ∀ ws ∈ support ((simCommitPre L.n).run (E₀, [])),
      (∑ o ∈ answers L D ws.1.z, ∑' y, Pr{let x ← (liftSim (mid ⟨ws.1.root, o⟩)).run ws.2}[x = y] *
        ∑ r ∈ fib L D ws.1.z o, μm L r * expect ((coinsContM L fake good D nq (preOut L ws.1 r o y.1)).run' y.2)
          (fun a ↦ if InB B a then 1 else 0)) ≤
      (∑ o ∈ answers L D ws.1.z, ∑' y, Pr{let x ← (liftSim (mid ⟨ws.1.root, o⟩)).run ws.2}[x = y] *
        ∑ r ∈ fib L D ws.1.z o, μm L r * expect ((coinsContM L fake good D nq (preOut L ws.1 r o y.1)).run' y.2)
          (optVal fun pt co ↦ shareAfter (B pt) co.z co.lam)) + (if G ws.1.z then εT L.n Lb else 1) := by
    intro ws hws
    obtain ⟨hws2, hwsl⟩ := simCommitPre_support L.n E₀ ws hws
    set εl : ℝ≥0∞ := if G ws.1.z then εT L.n Lb else 1 with hεl
    have hO : ∀ o ∈ answers L D ws.1.z, ∑' y, Pr{let x ← (liftSim (mid ⟨ws.1.root, o⟩)).run ws.2}[x = y] *
        ∑ r ∈ fib L D ws.1.z o, μm L r * expect ((coinsContM L fake good D nq (preOut L ws.1 r o y.1)).run' y.2)
          (fun a ↦ if InB B a then 1 else 0) ≤
        ∑' y, Pr{let x ← (liftSim (mid ⟨ws.1.root, o⟩)).run ws.2}[x = y] *
          ∑ r ∈ fib L D ws.1.z o, μm L r * expect ((coinsContM L fake good D nq (preOut L ws.1 r o y.1)).run' y.2)
            (optVal fun pt co ↦ shareAfter (B pt) co.z co.lam) +
          (∑ r ∈ fib L D ws.1.z o, μm L r) * εl := by
      intro o _
      refine tsum_le_add_const_of_support _ _ _ _ fun y hy ↦ ?_
      obtain ⟨hy2, hyl⟩ := liftSim_support_nil _ Q (hQ _) ws.2 hws2 y hy
      by_cases hg : G ws.1.z
      · rw [hεl, if_pos hg]
        have hsL : y.2.1.length + (10 + L.n) + 2 ^ 26 ≤ Lb := by
          rw [hLb]
          have h1 := hyl
          have h2 := hwsl
          have h3 := hhb
          generalize (2 : ℕ) ^ height L.n = a at h2 h3
          generalize (2 : ℕ) ^ 26 = b at h3 ⊢
          generalize (2 : ℕ) ^ 28 = d at h3 ⊢
          omega
        have hsz : Qpre + (2 ^ height L.n + L.n) + Q < Fintype.card KeccakState := by
          have h3 := hhb
          have h4 := hbig
          rw [hLb] at h4
          generalize (2 : ℕ) ^ height L.n = a at h3 ⊢
          generalize (2 : ℕ) ^ 26 = b at h3
          generalize (2 : ℕ) ^ 28 = d at h3 h4
          generalize Fintype.card KeccakState = N at h4 ⊢
          omega
        refine inner_post_le L hn7 hn28 hq0 hper hL nq hnq fake good hinv hglen D B ws.1 o y.1 y.2 hy2 Lb hbig
          hsL ?_ (fun pt hpt claim lam v ↦ hrank fake D ws.1.z hg pt hpt claim lam o v)
        intro c claim hc hn root q hq
        exact simCommitPre_run_lamPre L (mid ⟨ws.1.root, o⟩) Q Qpre E₀ hE (hQ _)
          hsz ws hws y hy c claim hc hn root q hq
      · rw [hεl, if_neg hg, mul_one]
        refine le_trans ?_ le_add_self
        refine Finset.sum_le_sum fun r _ ↦ mul_le_of_le_one_right' ?_
        exact expect_le_one _ _ fun a ↦ by split_ifs <;> simp
    calc _ ≤ ∑ o ∈ answers L D ws.1.z, (∑' y, Pr{let x ← (liftSim (mid ⟨ws.1.root, o⟩)).run ws.2}[x = y] *
          ∑ r ∈ fib L D ws.1.z o, μm L r * expect ((coinsContM L fake good D nq (preOut L ws.1 r o y.1)).run' y.2)
            (optVal fun pt co ↦ shareAfter (B pt) co.z co.lam) +
          (∑ r ∈ fib L D ws.1.z o, μm L r) * εl) := Finset.sum_le_sum hO
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_fib_mass, one_mul]
  refine (tsum_le_of_support _ _ _ hstep).trans ?_
  · -- the bad points' mass
    rw [tsum_add_le]
    refine add_le_add le_rfl ?_
    calc ∑' ws, Pr{let x ← (simCommitPre L.n).run (E₀, [])}[x = ws] * (if G ws.1.z then εT L.n Lb else 1)
        ≤ ∑' ws, Pr{let x ← (simCommitPre L.n).run (E₀, [])}[x = ws] *
            ((if ¬ G ws.1.z then 1 else 0) + εT L.n Lb) := by
          refine ENNReal.tsum_le_tsum fun ws ↦ mul_le_mul' le_rfl ?_
          split_ifs <;> simp
      _ = Pr{let ws ← (simCommitPre L.n).run (E₀, [])}[¬ G ws.1.z] + εT L.n Lb := by
          rw [tsum_add_const, tsum_ind]
      _ ≤ εG + εz L.n Qpre + εT L.n Lb := add_le_add hGz le_rfl
      _ = εpostL L εG Q Qpre := rfl

/-! ### At `W` and `T` -/

open V5zCore (wLayout tLayout)

/-- `W`'s rank bad mass: `3 · 2^-128 + 2 κE`. -/
def εGW : ℝ≥0∞ := 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 2 * κE

theorem hasRank_W : HasRank wLayout goodW GW2 :=
  fun fake D _ hz _ hpt claim lam o v ↦ rank_firstMsg_hyb_W fake D hz hpt claim lam o v

theorem hasRank_T : HasRank tLayout goodT GT2 :=
  fun fake D _ hz _ hpt claim lam o v ↦ rank_firstMsg_hyb_T fake D hz hpt claim lam o v

theorem goodW_len (pt : List E) (h : goodW pt) : pt.length = wLayout.n := by
  obtain ⟨p, -, rfl⟩ := h
  simp

theorem goodT_len (pt : List E) (h : goodT pt) : pt.length = tLayout.n := by
  obtain ⟨p, -, rfl⟩ := h
  simp

/-- **`PostLam` at `W`**: `εpost = εpostL wLayout εGW`, `nq ≤ q0 26 = 224`. -/
theorem postLam_W (nq : ℕ) (hnq : nq ≤ q0 26) : PostLam wLayout nq goodW (εpostL wLayout εGW) :=
  postLam_gen wLayout (by decide) (by decide) (by rw [show wLayout.n = 26 from rfl, q0_26]; norm_num) (by decide)
    (by rw [show wLayout.n = 26 from rfl, Coins.ladder_26]; rfl) (by rw [show wLayout.n = 26 from rfl, height_26]; norm_num)
    (by rw [show wLayout.n = 26 from rfl, height_26]; norm_num) nq hnq goodW masksInvisibleAt_W goodW_len GW2 hasRank_W
    prEvent_not_GW2

/-- **`PostLam` at `T`**: `εpost = εpostL tLayout εGW`, `nq ≤ q0 28 = 225`. -/
theorem postLam_T (nq : ℕ) (hnq : nq ≤ q0 28) : PostLam tLayout nq goodT (εpostL tLayout εGW) :=
  postLam_gen tLayout (by decide) (by decide) (by rw [show tLayout.n = 28 from rfl, q0_28]; norm_num) (by decide)
    (by rw [show tLayout.n = 28 from rfl, Coins.ladder_28]; rfl) (by rw [show tLayout.n = 28 from rfl, height_28]; norm_num)
    (by rw [show tLayout.n = 28 from rfl, height_28]; norm_num) nq hnq goodT masksInvisibleAt_T goodT_len GT2 hasRank_T
    prEvent_not_GT2

end

end V5z.StepWT

/-- info: 'V5z.StepWT.postLam_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.postLam_W

/-- info: 'V5z.StepWT.postLam_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.postLam_T
