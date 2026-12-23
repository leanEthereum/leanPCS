-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StaticSwap`): the opening as moves read off the table (`PlainZkTable`'s replay, `head`,
-- `advance`), Lemma 2's coupling and the frozen swap on the answer's fibres (after `CoupleTrace.freeze_hyb_eq`,
-- `CoupleBad`), in the simulator's world.
import ZK5End.AdaptCutDrive

/-!
# `StaticSwap` from a frozen trace relation: `staticSwap_of_rel`

**The opening as moves** (`openC`, `nxtT`, `openRun_eq`): mumbai's prover with the committed levels is a computation
over one function `π` (`openC w c claim t`, at the table `t`); its moves after the answers `h` are
`nxtT … t h = head (advance (openC … t) h)`. Driven through the simulator's `π` (`drv`, at most `Qp` calls, the
prover's count), then the opened leaves programmed and `post` (`finO`), it is the opening `openRun` (`openRun_eq`).

**The frozen opening** at a history predicate `bad` (the bad coins: a predicate of the answers so far and the claim,
not of the table): the moves of the table until some prefix of the answers is bad, then those of a fixed table
`t₀`; at an output after a bad prefix nothing is programmed (`finZ`).

**`FrozenRel`**: a relation `R H H' h` between sets of masks of `D`'s and `D'`'s fibres at the answers `h`, holding
at the two fibres and no answer, kept by refining both sets by the frozen next move and by a common answer, with equal
masses, and with the opened leaves' rows equal across the two sets at an output off a bad prefix. This is Lemma 2
along the opening (`ZK_PLAIN_WHIR.md` §3–4): the classes of the view at the coins read so far, the shift
`r ↦ r + ρ` (`ρ` with `V(D' − D + ρ) = 0`, the answer kept) carrying one fibre's classes onto the other's;
`PlainZkTable`'s `frzRel` for `freeze_hyb_eq`, started at the fibres instead of all masks.

**`staticSwap_of_rel`**: `FrozenRel → StaticSwap` with the bad event `flagOpen` (the honest opening's answers have a
bad prefix), by `until_bad` (honest ≤ frozen + flag), `sum_drv_eq` (the frozen runs' fibre sums equal) and
`until_bad_symm`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open V5zCore.PlainZkTable (head advance feed head_pure head_query_bind feed_query_bind advance_concat)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### The opening over one function -/

/-- A call of `π` in a computation over one function. -/
def callS (x : KeccakState) : OracleComp (KeccakState →ₒ KeccakState) KeccakState :=
  liftM ((KeccakState →ₒ KeccakState).query x)

/-- The simulator's `π` as an implementation of one function. -/
def simImpl : QueryImpl (KeccakState →ₒ KeccakState) (StateT SimState ProbComp) := fun x ↦ simPerm x

theorem simulateQ_callS (x : KeccakState) : simulateQ simImpl (callS x) = simPerm x := by
  simp [callS, simImpl]

/-- **mumbai's prover over the simulator's `π`** is the computation over one function, run by `simPerm`. -/
theorem proveClaimWith_simImpl (tree : Tree) (t : Array K) (c : Commitment) (claim : Claim) :
    proveClaimWith simPerm nonceFuel tree t c claim =
      simulateQ simImpl (proveClaimWith callS nonceFuel tree t c claim) := by
  have e := proveClaimWith_hom (simHom simImpl) callS nonceFuel tree t c claim
  rw [show simulateQ simImpl (proveClaimWith callS nonceFuel tree t c claim) =
    (simHom simImpl).app (proveClaimWith callS nonceFuel tree t c claim) from rfl, e]
  congr 1
  funext x
  exact (simulateQ_callS x).symm

/-- **Driving the moves of a computation is running it**: from the answers `h` (the computation after them `c`),
`c` making at most `k` calls. -/
theorem run_drv {Out : Type} (c₀ : OracleComp (KeccakState →ₒ KeccakState) Out)
    (g : Option Out → StateT SimState ProbComp Bool) :
    ∀ (c : OracleComp (KeccakState →ₒ KeccakState) Out) (k : ℕ), QueryCostAtMost c (fun _ ↦ 1) k →
      ∀ h : List KeccakState, advance c₀ h = c →
        (drv (fun h ↦ head (advance c₀ h)) k h >>= fun p ↦ g p.1) = simulateQ simImpl c >>= fun o ↦ g (some o) := by
  intro c
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro k _ h hc
    cases k with
    | zero => simp [drv_zero, hc, head_pure]
    | succ k =>
      rw [drv_succ_out _ k h a (by rw [hc, head_pure]), hc, head_pure]
      simp
  | query_bind t κ ih =>
    intro k hk h hc
    rw [isWeightBound_query_bind_iff] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : ∀ u, QueryCostAtMost (κ u) (fun _ ↦ 1) k := fun u ↦ by simpa using hk.2 u
    rw [drv_succ_call _ k h t (by rw [hc]; exact head_query_bind t κ), bind_assoc, simulateQ_bind,
      bind_assoc]
    have e : simulateQ simImpl (liftM ((KeccakState →ₒ KeccakState).query t) : OracleComp _ KeccakState) =
        simPerm t := simulateQ_callS t
    rw [e]
    refine bind_congr fun y ↦ ?_
    exact ih y k (hk2 y) (h ++ [y]) (by rw [advance_concat, hc, feed_query_bind])

variable (L : V5zCore.Layout)

/-- **The opening** of the table `t` with the committed levels of `w`, over one function. -/
def openC (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) :
    OracleComp (KeccakState →ₒ KeccakState) (Option Compile.Proof) :=
  proveClaimWith callS nonceFuel ⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩ t c claim

/-- **The opening's moves** at the table `t`. -/
def nxtT (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (h : List KeccakState) :
    KeccakState ⊕ Option Compile.Proof :=
  head (advance (openC L w c claim t) h)

/-- **After the opening**: the opened leaves of the table's word programmed, then `post`. -/
def finO (rev : RevF L) {σ : Type} (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (t : Array K) :
    Option (Option Compile.Proof) → StateT SimState ProbComp Bool
  | some o => do
    programOpened (stackWordFast L.n logInvRate t) w.ys (revList L (rev w.levels.toArray (c, claim) o))
    liftSim (post st o)
  | none => pure false

/-- **The opening driven**: `openRun` as the moves driven `Qp` calls, then `finO`. -/
theorem openRun_eq (rev : RevF L) {σ : Type}
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (w : SimPre) (st : σ)
    (c : Commitment) (claim : Claim) (t : Array K) (Qp : ℕ)
    (hQ : QueryCostAtMost (openC L w c claim t) (fun _ ↦ 1) Qp) :
    openRun L rev post w st c claim t =
      drv (nxtT L w c claim t) Qp [] >>= fun p ↦ finO L rev post w st c claim t p.1 := by
  rw [show nxtT L w c claim t = fun h ↦ head (advance (openC L w c claim t) h) from rfl,
    run_drv (openC L w c claim t) (finO L rev post w st c claim t) _ Qp hQ [] rfl]
  unfold openRun openC finO
  dsimp only
  rw [proveClaimWith_simImpl]

/-! ### The frozen opening and its relation -/

/-- **The frozen continuation**: after a bad prefix nothing is programmed (`post` on the output). -/
def finZ (rev : RevF L) {σ : Type} (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad : List KeccakState → Prop) (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (t : Array K) :
    Option (Option Compile.Proof) × List KeccakState → StateT SimState ProbComp Bool := by
  classical
  exact fun p ↦ if anyBad bad p.2 then
      (match p.1 with
        | some o => liftSim (post st o)
        | none => pure false)
    else finO L rev post w st c claim t p.1

/-- **The bad event of an opening**: the honest run's answers have a bad prefix. -/
def flagOpen (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (Qp : ℕ) {σ : Type} (w : SimPre) (_ : σ)
    (c : Commitment) (claim : Claim) (t : Array K) : StateT SimState ProbComp Bool :=
  drv (nxtT L w c claim t) Qp [] >>= flagEnd (bad w c claim)

open Classical in
/-- **Lemma 2 along the frozen opening, on the fibres**: at every commitment with `Surj`, answer, good claim with
the data's value, and state, a relation between sets of masks of `D`'s and `D'`'s fibres, at the answers so far,
holding at the fibres, kept by the frozen moves and the common answers, with equal masses and the opened rows
equal at an output off a bad prefix. `t₀` is the fixed table the frozen opening falls back to. -/
def FrozenRel (good : List E → Prop) (rev : RevF L) (D : Fin L.dataDim → K)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (t₀ : Array K) : Prop :=
  ∀ (w : SimPre) (o : E) (c : Commitment) (claim : Claim), Surj L w.z →
    c = ⟨w.root, o⟩ → good claim.point → claim.point.length ≤ L.n →
    claim.value = tableEval (L.dataOf D).toArray claim.point →
    let D' := fakeData L claim.point claim.value
    let nx : (Fin L.dataDim → K) → (Fin L.maskDim → K) → List KeccakState → KeccakState ⊕ Option Compile.Proof :=
      fun d r ↦ frz (bad w c claim) (nxtT L w c claim t₀) (nxtT L w c claim (L.table d r).toArray)
    ∃ R : Finset (Fin L.maskDim → K) → Finset (Fin L.maskDim → K) → List KeccakState → Prop,
      R (fib L D w.z o) (fib L D' w.z o) [] ∧
      (∀ H H' h, R H H' h → ∑ r ∈ H, μm L r = ∑ r ∈ H', μm L r) ∧
      (∀ H H' h, R H H' h → ∀ a, R (H.filter fun r ↦ nx D r h = a) (H'.filter fun r ↦ nx D' r h = a) h) ∧
      (∀ H H' h (x y : KeccakState), R H H' h → (∀ r ∈ H, nx D r h = .inl x) → (∀ r ∈ H', nx D' r h = .inl x) →
        R H H' (h ++ [y])) ∧
      (∀ H H' h (pr : Option Compile.Proof), R H H' h → ¬ anyBad (bad w c claim) h →
        (∀ r ∈ H, nx D r h = .inr pr) → (∀ r ∈ H', nx D' r h = .inr pr) →
        ∀ r ∈ H, ∀ r' ∈ H', ∀ i ∈ revList L (rev w.levels.toArray (c, claim) pr),
          stackWordFast L.n logInvRate (L.table D r).toArray i =
            stackWordFast L.n logInvRate (L.table D' r').toArray i)

theorem programOpened_congr (word word' : Compile.Word) (ys : Array (Array KeccakState)) (R : List ℕ)
    (h : ∀ i ∈ R, word i = word' i) : programOpened word ys R = programOpened word' ys R := by
  have e : R.flatMap (fun i ↦ MerkleHide.KeccakLeaf.keccakChain.edges (word i) (ysAt ys i)) =
      R.flatMap (fun i ↦ MerkleHide.KeccakLeaf.keccakChain.edges (word' i) (ysAt ys i)) :=
    List.flatMap_congr fun i hi ↦ by rw [h i hi]
  unfold programOpened
  rw [e]

/-- Weighted sums of functions equal across two sets of equal masses. -/
theorem sum_eq_of_cross {Ω : Type} (μ : Ω → ℝ≥0∞) (H H' : Finset Ω) (f g : Ω → ℝ≥0∞)
    (hm : ∑ r ∈ H, μ r = ∑ r ∈ H', μ r) (hc : ∀ r ∈ H, ∀ r' ∈ H', f r = g r') :
    ∑ r ∈ H, μ r * f r = ∑ r ∈ H', μ r * g r := by
  rcases H.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
  · rw [Finset.sum_empty] at hm
    rw [Finset.sum_empty, Finset.sum_eq_zero fun r hr ↦ by rw [(Finset.sum_eq_zero_iff.1 hm.symm) r hr, zero_mul]]
  rcases H'.eq_empty_or_nonempty with rfl | ⟨r₀', hr₀'⟩
  · rw [Finset.sum_empty] at hm
    rw [Finset.sum_empty, Finset.sum_eq_zero fun r hr ↦ by rw [(Finset.sum_eq_zero_iff.1 hm) r hr, zero_mul]]
  calc ∑ r ∈ H, μ r * f r = ∑ r ∈ H, μ r * g r₀' :=
        Finset.sum_congr rfl fun r hr ↦ by rw [hc r hr r₀' hr₀']
    _ = (∑ r ∈ H, μ r) * g r₀' := (Finset.sum_mul _ _ _).symm
    _ = (∑ r ∈ H', μ r) * g r₀' := by rw [hm]
    _ = ∑ r ∈ H', μ r * g r₀' := Finset.sum_mul _ _ _
    _ = ∑ r ∈ H', μ r * g r := Finset.sum_congr rfl fun r' hr' ↦ by
        rw [← hc r₀ hr₀ r' hr', hc r₀ hr₀ r₀' hr₀']

/-- **`StaticSwap` from Lemma 2 along the frozen opening**, the bad event `flagOpen` (the honest opening's answers
have a bad prefix), the openings of claims of at most `L.n` coordinates making at most `Qp` calls. -/
theorem staticSwap_of_rel (good : List E → Prop) (rev : RevF L) {σ : Type} (D : Fin L.dataDim → K)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (t₀ : Array K) (Qp : ℕ)
    (hQ : ∀ w c (claim : Claim) t, claim.point.length ≤ L.n → QueryCostAtMost (openC L w c claim t) (fun _ ↦ 1) Qp)
    (hR : FrozenRel L good rev D bad t₀) :
    StaticSwap L good rev D post (flagOpen L bad Qp (σ := σ)) := by
  classical
  intro w o st c claim s hs hc hg hl hv
  obtain ⟨R, h0, hmass, hstep, hnext, hrows⟩ := hR w o c claim hs hc hg hl hv
  intro D' B
  -- the frozen continuation is `finO` off a bad prefix
  have hfin : ∀ (t : Array K) (p : Option (Option Compile.Proof) × List KeccakState),
      ¬ anyBad (bad w c claim) p.2 →
        finZ L rev post (bad w c claim) w st c claim t p = finO L rev post w st c claim t p.1 := fun t p hp ↦ by
    simp [finZ, hp]
  -- the frozen runs
  let F : (Fin L.dataDim → K) → (Fin L.maskDim → K) → ℝ≥0∞ := fun d r ↦
    Pr{let b ← (drv (frz (bad w c claim) (nxtT L w c claim t₀) (nxtT L w c claim (L.table d r).toArray)) Qp [] >>=
      finZ L rev post (bad w c claim) w st c claim (L.table d r).toArray).run' s}[b = true]
  let G : Array K → ℝ≥0∞ := fun t ↦ badP (flagOpen L bad Qp (σ := σ)) w st c claim s t
  have up : ∀ d r, openP L rev post w st c claim s (L.table d r).toArray ≤ F d r + G (L.table d r).toArray := by
    intro d r
    unfold openP
    rw [openRun_eq L rev post w st c claim _ Qp (hQ w c claim _ hl)]
    exact until_bad (bad w c claim) (nxtT L w c claim t₀) (nxtT L w c claim (L.table d r).toArray) _ _
      (hfin _) Qp [] s
  have down : ∀ d r, F d r ≤ openP L rev post w st c claim s (L.table d r).toArray + G (L.table d r).toArray := by
    intro d r
    unfold openP
    rw [openRun_eq L rev post w st c claim _ Qp (hQ w c claim _ hl)]
    exact until_bad_symm (bad w c claim) (nxtT L w c claim t₀) (nxtT L w c claim (L.table d r).toArray) _ _
      (hfin _) Qp [] s
  -- Lemma 2 on the frozen runs
  have eq : ∑ r ∈ fib L D w.z o, μm L r * F D r = ∑ r ∈ fib L D' w.z o, μm L r * F D' r := by
    refine sum_drv_eq (μm L) (μm L)
      (fun r ↦ frz (bad w c claim) (nxtT L w c claim t₀) (nxtT L w c claim (L.table D r).toArray))
      (fun r ↦ frz (bad w c claim) (nxtT L w c claim t₀) (nxtT L w c claim (L.table D' r).toArray))
      (fun r ↦ finZ L rev post (bad w c claim) w st c claim (L.table D r).toArray)
      (fun r ↦ finZ L rev post (bad w c claim) w st c claim (L.table D' r).toArray) R hstep hnext ?_ Qp _ _ [] s h0
    intro H H' h a hRH hH hH' s'
    refine sum_eq_of_cross (μm L) H H' _ _ (hmass H H' h hRH) fun r hr r' hr' ↦ ?_
    have e : finZ L rev post (bad w c claim) w st c claim (L.table D r).toArray (a.getRight?, h) =
        finZ L rev post (bad w c claim) w st c claim (L.table D' r').toArray (a.getRight?, h) := by
      by_cases hb : anyBad (bad w c claim) h
      · simp only [finZ, hb, ite_true]
      · rw [hfin _ _ hb, hfin _ _ hb]
        rcases a with x | pr
        · rfl
        · simp only [Sum.getRight?_inr, finO]
          rw [programOpened_congr _ _ w.ys _ (hrows H H' h pr hRH hb hH hH' r hr r' hr')]
    rw [e]
  have hB : B = ∑ r ∈ fib L D w.z o, μm L r * G (L.table D r).toArray +
      ∑ r ∈ fib L D' w.z o, μm L r * G (L.table D' r).toArray := rfl
  rw [hB]
  constructor
  · calc ∑ r ∈ fib L D w.z o, μm L r * openP L rev post w st c claim s (L.table D r).toArray
        ≤ ∑ r ∈ fib L D w.z o, μm L r * F D r + ∑ r ∈ fib L D w.z o, μm L r * G (L.table D r).toArray := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun r _ ↦ by rw [← mul_add]; gcongr; exact up D r
      _ = ∑ r ∈ fib L D' w.z o, μm L r * F D' r + ∑ r ∈ fib L D w.z o, μm L r * G (L.table D r).toArray := by
          rw [eq]
      _ ≤ (∑ r ∈ fib L D' w.z o, μm L r * openP L rev post w st c claim s (L.table D' r).toArray +
            ∑ r ∈ fib L D' w.z o, μm L r * G (L.table D' r).toArray) +
            ∑ r ∈ fib L D w.z o, μm L r * G (L.table D r).toArray := by
          gcongr
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun r _ ↦ by rw [← mul_add]; gcongr; exact down D' r
      _ = _ := by ring
  · calc ∑ r ∈ fib L D' w.z o, μm L r * openP L rev post w st c claim s (L.table D' r).toArray
        ≤ ∑ r ∈ fib L D' w.z o, μm L r * F D' r + ∑ r ∈ fib L D' w.z o, μm L r * G (L.table D' r).toArray := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun r _ ↦ by rw [← mul_add]; gcongr; exact up D' r
      _ = ∑ r ∈ fib L D w.z o, μm L r * F D r + ∑ r ∈ fib L D' w.z o, μm L r * G (L.table D' r).toArray := by
          rw [eq]
      _ ≤ (∑ r ∈ fib L D w.z o, μm L r * openP L rev post w st c claim s (L.table D r).toArray +
            ∑ r ∈ fib L D w.z o, μm L r * G (L.table D r).toArray) +
            ∑ r ∈ fib L D' w.z o, μm L r * G (L.table D' r).toArray := by
          gcongr
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun r _ ↦ by rw [← mul_add]; gcongr; exact down D r
      _ = _ := by ring

end

end V5z.StepWT

/-- info: 'V5z.StepWT.staticSwap_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.staticSwap_of_rel
