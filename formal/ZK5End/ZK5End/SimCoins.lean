-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `SimCoinsFree` and `SimCoinsPoint` (`AdaptCutBad.lean`) split
-- into three statements: the bridge from the coins read off the run's edges to the coins the run computes, the
-- coins after `λ` (`PostLam`), and the grinding of `λ` (`PreLam`). The opening is leanerVM `mumbai`'s (6175f1a0,
-- MIT OR Apache-2.0), as in `PlainZkTable/CoinsDefs.lean`'s `coinPrefix`.
import ZK5End.AdaptCutBad

/-!
# The simulated-world coin bounds, split: `SimBridge`, `PostLam`, `PreLam`

`SimCoinsFree` and `SimCoinsPoint` bound the coins of the opening after the simulated prefix
`preOne L true D mid` (the simulated commitment, then `mid`, which chooses the claim). Three statements:

* **The experiments.** `simCoinsExp`: the run of `badCont`/`coinsTest` with the coins returned (`none` at a cut
  claim): the opening driven `qpo n` calls, its coins read off the final edges (`simCoins`).
  `simCoinsM`: the same prefix, then the coins **computed** by the opening's own calls over the simulator's `π`
  (`coinTail`: `lamPre`, the calls up to `λ`, then `tailAfter`; `coinPrefix`'s pieces from the claim's sponge on,
  as `proveClaimWith` runs them), the out-of-domain point the commitment's.
* **`SimBridge L nq good εB`**: `simCoinsExp` is within `εB Q Qpre` of `simCoinsM` (`CloseF`).
* **`PostLam L nq good εpost`**: in `simCoinsM`, for every set `B` of coins depending on the claim's point,
  `Pr[coins ∈ B] ≤ E[shareAfter (B pt) z λ] + εpost Q Qpre`, `shareAfter` the share of the lane challenges and
  query positions completing `(z, λ)` into `B` (the coins after `λ` uniform: the first sumcheck message unpredictable
  given the committed answer, then chained by capacity).
* **`PreLam L nq good εpre`**: in `simCoinsM`, for every `g : z → λ → [0, 1]`,
  `E[g z λ] ≤ (Q + 1) avgZL g + εpre Q Qpre` (Fiat–Shamir grinding of `λ`, `z` from the simulated root).
* **`simCoinsFree_of`**: `SimCoinsFree L nq good (εB + εpre + εpost)`; **`simCoinsPoint_of`**:
  `SimCoinsPoint L nq good Pof (εB + εpost)` (`PointBad` reads the lane challenges only: `shareAfter ≤ 18 / 2^192`
  at every `(z, λ)`, no grinding).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore WhirView
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### The coins computed by the opening -/

section Monadic

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **The opening up to `λ`, computed by its own calls** (`proveClaimWith`'s first calls, `n` the claim's length):
the claim's sponge (Keccak-256 of the claim's bytes, the seed), the root's halves, the out-of-domain point
recomputed, `λ` squeezed. Returns the out-of-domain point, `λ` and the sponge after it. -/
def lamPre (root : Digest) (c : Commitment) (claim : Claim) : m (List E × E × Sponge) := do
  let sp ← pcsSpongeWith F c claim
  let sp ← absorb F sp (digestScalars root).1 dsObserve
  let sp ← absorb F sp (digestScalars root).2 dsObserve
  let zo ← oodPointWith F claim.point.length c.root
  let (lam, sp) ← squeeze F sp
  return (zo, lam, sp)

/-- **The opening after `λ`, up to its query positions**: the first two reads, the six lane rounds, level 1's tree,
its root's halves, level 1's samples, three reads, the proof of work and the query squeezes. Returns the lane
challenges and the positions (`none` if no nonce). -/
def tailAfter (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) :
    m (List E × Option (List ℕ)) := do
  let n := claim.point.length
  let S : Option (Script Unit) := Script.afterSample q.2.1 (some (pcsOpeningScript n t q.1 c claim))
  let (sp, S) ← V5zCore.PlainZkTable.Coins.readsM F 2 q.2.2 S
  let (α, sp, S) ← V5zCore.PlainZkTable.Coins.laneRoundsM F 6 sp S
  let tree₁ ← buildTreeM F (n - 6) (Script.wordOf S)
  let sp ← absorb F sp (digestScalars tree₁.root).1 dsObserve
  let sp ← absorb F sp (digestScalars tree₁.root).2 dsObserve
  let S := Script.afterCommit S
  let (sp, S) ← V5zCore.PlainZkTable.Coins.samplesM F (n - 6) sp S
  let (sp, _) ← V5zCore.PlainZkTable.Coins.readsM F 3 sp S
  match ← findNonceM F Whir.queryGrindingBits sp nonceFuel with
  | none => return (α, none)
  | some nonce => do
    let r ← powStepM F sp nonce
    let qs ← V5zCore.PlainZkTable.Coins.queriesM F (n - 5) (q0 n) (q0 n) r.2
    return (α, some qs)

/-- **The opening's coins after the commitment, computed by its own calls** (`proveClaimWith` up to its query
positions, `n` the claim's length; `Coins.coinPrefix` from the claim's sponge on): `lamPre`, then `tailAfter`. -/
def coinTail (t : Array K) (root : Digest) (c : Commitment) (claim : Claim) :
    m V5zCore.PlainZkTable.Coins.CoinTail :=
  lamPre F root c claim >>= fun q ↦
    (fun r ↦ (⟨q.2.1, r.1, r.2⟩ : V5zCore.PlainZkTable.Coins.CoinTail)) <$> tailAfter F t c claim q

end Monadic

variable (L : V5zCore.Layout)

/-! ### The two experiments -/

/-- **One opening's coins read off the edges**: the opening driven `Qp` calls, then its coins read off the final
state's edges (`coinsTest` before its test). -/
def coinsRun (nq Qp : ℕ) (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) :
    StateT SimState ProbComp (OpenCoins L.n 1 nq) :=
  drv (nxtT L w c claim t) Qp [] >>= fun _ ↦ get >>= fun s ↦
    pure (simCoins L nq (PlainZkTable.edgeF (s.1 ++ s.2)) w c claim t)

/-- **After the prefix, the coins read off the edges** (`badCont` with `coinsTest`, the coins returned): `none` at
a cut claim, else the claim's point and the coins of the hybrid's opening. -/
def coinsCont (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K) (nq Qp : ℕ)
    (x : PreOut L σ) : StateT SimState ProbComp (Option (List E × OpenCoins L.n 1 nq)) :=
  if flagOf L good D x = true then pure none
  else
    match x.2.1.1, x.2.2 with
    | .sim _ ys levels z, .inr (_, c, claim) =>
      (fun co ↦ some (claim.point, co)) <$>
        coinsRun L nq Qp ⟨ys, levels, x.2.1.2.root, z⟩ c claim (hybTable L fake D x.1 z c.ood claim)
    | _, _ => pure none

/-- **After the prefix, the coins computed** (`coinTail` over the simulator's `π`, the commitment's out-of-domain
point): `none` at a cut claim. -/
def coinsContM (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K) (nq : ℕ)
    (x : PreOut L σ) : StateT SimState ProbComp (Option (List E × OpenCoins L.n 1 nq)) :=
  if flagOf L good D x = true then pure none
  else
    match x.2.1.1, x.2.2 with
    | .sim _ _ _ z, .inr (_, c, claim) =>
      (fun tl ↦ some (claim.point, V5zCore.PlainZkTable.Coins.mkCoins L.n nq z tl)) <$>
        coinTail simPerm (hybTable L fake D x.1 z c.ood claim) x.2.1.2.root c claim
    | _, _ => pure none

/-- **The coins read off the edges, in the simulated world** (`fake` the hybrid's table). -/
def simCoinsExp (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (nq : ℕ)
    (E₀ : Edges) : ProbComp (Option (List E × OpenCoins L.n 1 nq)) :=
  (preOne L true D mid >>= coinsCont L fake good D nq (V5zCore.PlainZkTable.qpo L.n)).run' (E₀, [])

/-- **The coins computed, in the simulated world.** -/
def simCoinsM (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (nq : ℕ)
    (E₀ : Edges) : ProbComp (Option (List E × OpenCoins L.n 1 nq)) :=
  (preOne L true D mid >>= coinsContM L fake good D nq).run' (E₀, [])

/-! ### Shares -/

/-- The coins after `λ`: the lane challenges and the query positions. -/
abbrev AfterLam (n nq : ℕ) : Type := (Fin 6 → E) × (Fin nq → Fin (2 ^ (n - 5)))

/-- **The share of the coins after `λ` completing `(z, λ)` into `B`.** -/
def shareAfter {n nq : ℕ} (B : OpenCoins n 1 nq → Prop) (z : Fin 1 → Fin n → E) (lam : E) : ℝ≥0∞ := by
  classical
  exact ((Finset.univ.filter fun a : AfterLam n nq ↦ B ⟨z, lam, a.1, a.2⟩).card : ℝ≥0∞) /
    Fintype.card (AfterLam n nq)

/-- **The average of `g` over uniform `(z, λ)`.** -/
def avgZL {n : ℕ} (g : (Fin 1 → Fin n → E) → E → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ z, ∑ lam, g z lam) / (Fintype.card (Fin 1 → Fin n → E) * Fintype.card E)

/-- A function of the point and the coins, `0` at a cut claim. -/
def optVal {n nq : ℕ} (f : List E → OpenCoins n 1 nq → ℝ≥0∞) : Option (List E × OpenCoins n 1 nq) → ℝ≥0∞
  | none => 0
  | some (pt, co) => f pt co

/-- The expectation of `f` under `X`. -/
def expect {γ : Type} (X : ProbComp γ) (f : γ → ℝ≥0∞) : ℝ≥0∞ := ∑' o, Pr{let y ← X}[y = o] * f o

/-- The event: the claim kept and its coins in `B` (at its point). -/
def InB {n nq : ℕ} (B : List E → OpenCoins n 1 nq → Prop) (o : Option (List E × OpenCoins n 1 nq)) : Prop :=
  ∃ pt co, o = some (pt, co) ∧ B pt co

/-! ### The three statements -/

/-- **The bridge**: the coins read off the edges are within `εB Q Qpre` of the coins the opening computes, in
either hybrid, after `mid` of at most `Q` calls from `E₀` of at most `Qpre` edges. -/
def SimBridge (nq : ℕ) (good : List E → Prop) (εB : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (fake : Bool) (D : Fin L.dataDim → K) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (Q Qpre : ℕ)
    (E₀ : Edges), E₀.length ≤ Qpre → (∀ c, QueryCostAtMost (mid c) permutationCallCost Q) →
      PcsQuotient.EndToEnd.CloseF (simCoinsExp L fake good D mid nq E₀) (simCoinsM L fake good D mid nq E₀)
        (εB Q Qpre)

open Classical in
/-- **The coins after `λ` are fresh**: in the computed coins, the coins fall in `B` (a set depending on the claim's
point) with probability at most the expected share of the coins after `λ` completing `(z, λ)` into it, plus
`εpost Q Qpre`. -/
def PostLam (nq : ℕ) (good : List E → Prop) (εpost : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (fake : Bool) (D : Fin L.dataDim → K) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (Q Qpre : ℕ)
    (E₀ : Edges), E₀.length ≤ Qpre → (∀ c, QueryCostAtMost (mid c) permutationCallCost Q) →
    ∀ B : List E → OpenCoins L.n 1 nq → Prop,
      Pr{let o ← simCoinsM L fake good D mid nq E₀}[InB B o] ≤
        expect (simCoinsM L fake good D mid nq E₀) (optVal fun pt co ↦ shareAfter (B pt) co.z co.lam) +
          εpost Q Qpre

/-- **The grinding of `λ`**: in the computed coins, any `[0, 1]`-valued function of `(z, λ)` has expectation at
most `Q + 1` times its average plus `εpre Q Qpre`. -/
def PreLam (nq : ℕ) (good : List E → Prop) (εpre : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (fake : Bool) (D : Fin L.dataDim → K) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (Q Qpre : ℕ)
    (E₀ : Edges), E₀.length ≤ Qpre → (∀ c, QueryCostAtMost (mid c) permutationCallCost Q) →
    ∀ g : (Fin 1 → Fin L.n → E) → E → ℝ≥0∞, (∀ z lam, g z lam ≤ 1) →
      expect (simCoinsM L fake good D mid nq E₀) (optVal fun _ co ↦ g co.z co.lam) ≤
        (Q + 1) * avgZL g + εpre Q Qpre

/-! ### `coinsTest` is the event of `simCoinsExp` -/

open Classical in
theorem coinsTest_eq_map (nq : ℕ) (B : List E → OpenCoins L.n 1 nq → Prop) (Qp : ℕ) {σ : Type} (w : SimPre)
    (st : σ) (c : Commitment) (claim : Claim) (t : Array K) :
    coinsTest L nq B Qp w st c claim t =
      (fun co ↦ decide (B claim.point co)) <$> coinsRun L nq Qp w c claim t := by
  classical
  unfold coinsTest coinsRun
  simp only [map_bind, map_pure]

theorem prEvent_coinsTest (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (nq : ℕ)
    (B : List E → OpenCoins L.n 1 nq → Prop) (E₀ : Edges) :
    Pr{let x ← (preOne L true D mid >>= badCont L fake good D
        (coinsTest L nq B (V5zCore.PlainZkTable.qpo L.n) (σ := σ))).run' (E₀, [])}[x = true] =
      Pr{let o ← simCoinsExp L fake good D mid nq E₀}[InB B o] := by
  classical
  unfold simCoinsExp
  rw [run'_bind_eq, run'_bind_eq, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun p ↦ ?_
  congr 1
  rcases p with ⟨⟨r, ⟨hd, com⟩, e⟩, s⟩
  by_cases hf : flagOf L good D (r, (hd, com), e) = true
  · simp [badCont, coinsCont, hf, InB]
  · rcases hd with ⟨tree, table⟩ | ⟨μ, ys, levels, z⟩ <;> rcases e with b' | ⟨st, c, claim⟩
    · simp [badCont, coinsCont, hf, InB]
    · simp [badCont, coinsCont, hf, InB]
    · simp [badCont, coinsCont, hf, InB]
    · simp only [badCont, coinsCont, hf, Bool.false_eq_true, ite_false]
      rw [coinsTest_eq_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map, StateT.run_map, prEvent_map,
        prEvent_map, prEvent_map, prEvent_map]
      simp [InB]

/-! ### Counting the shares -/

/-- The coins as `(z, λ)` and the coins after `λ`. -/
def splitLam (n nq : ℕ) : OpenCoins n 1 nq ≃ ((Fin 1 → Fin n → E) × E) × AfterLam n nq where
  toFun c := ((c.z, c.lam), (c.α, c.Q))
  invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
theorem sum_card_slice_nat {n nq : ℕ} (B : OpenCoins n 1 nq → Prop) :
    ∑ z, ∑ lam, (Finset.univ.filter fun a : AfterLam n nq ↦ B ⟨z, lam, a.1, a.2⟩).card =
      (Finset.univ.filter B).card := by
  rw [Finset.card_filter, ← (splitLam n nq).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Finset.card_filter]
  rfl

open Classical in
theorem sum_card_slice {n nq : ℕ} (B : OpenCoins n 1 nq → Prop) :
    ∑ z, ∑ lam, ((Finset.univ.filter fun a : AfterLam n nq ↦ B ⟨z, lam, a.1, a.2⟩).card : ℝ≥0∞) =
      (Finset.univ.filter B).card := by
  rw [← sum_card_slice_nat B]
  push_cast
  rfl

theorem card_openCoins_split_nat (n nq : ℕ) :
    Fintype.card (OpenCoins n 1 nq) =
      (Fintype.card (Fin 1 → Fin n → E) * Fintype.card E) * Fintype.card (AfterLam n nq) := by
  rw [Fintype.card_congr (splitLam n nq), Fintype.card_prod, Fintype.card_prod]

theorem card_openCoins_split (n nq : ℕ) :
    (Fintype.card (OpenCoins n 1 nq) : ℝ≥0∞) =
      (Fintype.card (Fin 1 → Fin n → E) * Fintype.card E) * Fintype.card (AfterLam n nq) := by
  rw [card_openCoins_split_nat, Nat.cast_mul, Nat.cast_mul]

theorem card_afterLam_ne_zero (n nq : ℕ) : (Fintype.card (AfterLam n nq) : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_pos.ne']

theorem card_zl_ne_zero (n : ℕ) :
    ((Fintype.card (Fin 1 → Fin n → E) : ℝ≥0∞) * Fintype.card E) ≠ 0 := by
  simp [Fintype.card_pos.ne']

open Classical in
/-- **The average share is `B`'s share.** -/
theorem avgZL_shareAfter {n nq : ℕ} (B : OpenCoins n 1 nq → Prop) :
    avgZL (shareAfter B) = ((Finset.univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins n 1 nq) := by
  unfold avgZL shareAfter
  simp only [div_eq_mul_inv]
  have hT := card_afterLam_ne_zero n nq
  calc (∑ z, ∑ lam, ((Finset.univ.filter fun a : AfterLam n nq ↦ B ⟨z, lam, a.1, a.2⟩).card : ℝ≥0∞) *
        (Fintype.card (AfterLam n nq) : ℝ≥0∞)⁻¹) *
        ((Fintype.card (Fin 1 → Fin n → E) : ℝ≥0∞) * Fintype.card E)⁻¹
      = (∑ z, ∑ lam, ((Finset.univ.filter fun a : AfterLam n nq ↦ B ⟨z, lam, a.1, a.2⟩).card : ℝ≥0∞)) *
        (((Fintype.card (Fin 1 → Fin n → E) : ℝ≥0∞) * Fintype.card E)⁻¹ *
          (Fintype.card (AfterLam n nq) : ℝ≥0∞)⁻¹) := by
        simp only [Finset.sum_mul, mul_assoc, mul_comm ((Fintype.card (AfterLam n nq) : ℝ≥0∞)⁻¹)]
    _ = _ := by
        rw [sum_card_slice, card_openCoins_split, ENNReal.mul_inv (Or.inl (card_zl_ne_zero n)) (Or.inr hT)]

open Classical in
theorem shareAfter_le_one {n nq : ℕ} (B : OpenCoins n 1 nq → Prop) (z : Fin 1 → Fin n → E) (lam : E) :
    shareAfter B z lam ≤ 1 := by
  unfold shareAfter
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem expect_optVal_le_one {n nq : ℕ} (X : ProbComp (Option (List E × OpenCoins n 1 nq)))
    (f : List E → OpenCoins n 1 nq → ℝ≥0∞) (hf : ∀ pt co, f pt co ≤ 1) : expect X (optVal f) ≤ 1 :=
  PcsQuotient.EndToEnd.CloseF.tsum_mul_le_one X _ fun o ↦ by
    rcases o with _ | ⟨pt, co⟩
    · simp [optVal]
    · exact hf pt co

theorem expect_optVal_le_const {n nq : ℕ} (X : ProbComp (Option (List E × OpenCoins n 1 nq)))
    (f : List E → OpenCoins n 1 nq → ℝ≥0∞) (c : ℝ≥0∞) (hf : ∀ pt co, f pt co ≤ c) : expect X (optVal f) ≤ c := by
  unfold expect
  calc ∑' o, Pr{let y ← X}[y = o] * optVal f o ≤ ∑' o, Pr{let y ← X}[y = o] * c := by
        refine ENNReal.tsum_le_tsum fun o ↦ mul_le_mul' le_rfl ?_
        rcases o with _ | ⟨pt, co⟩
        · simp [optVal]
        · exact hf pt co
    _ = (∑' o, Pr{let y ← X}[y = o]) * c := ENNReal.tsum_mul_right
    _ ≤ 1 * c := by gcongr; exact (tsum_prEvent_eq_one X).le
    _ = c := one_mul c

/-- **`PointBad`'s share after `λ`**: at most `18 / 2^192` at every `(z, λ)` (it reads the lane challenges only). -/
theorem shareAfter_pointBad_le {n : ℕ} (nq : ℕ) (P : Fin 6 → E) (z : Fin 1 → Fin n → E) (lam : E) :
    shareAfter (nq := nq) (MaskBad.PointBad P) z lam ≤ 18 / 2 ^ 192 := by
  classical
  set S : ℕ := (Finset.univ.filter fun a : AfterLam n nq ↦
    MaskBad.PointBad P (⟨z, lam, a.1, a.2⟩ : OpenCoins n 1 nq)).card with hS
  have hsum := sum_card_slice_nat (n := n) (nq := nq) (MaskBad.PointBad P)
  have hslice : ∀ z' lam', (Finset.univ.filter fun a : AfterLam n nq ↦
      MaskBad.PointBad P (⟨z', lam', a.1, a.2⟩ : OpenCoins n 1 nq)).card = S := fun _ _ ↦ rfl
  simp only [hslice, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hpb := MaskBad.card_pointBad (n := n) (m := 1) (nq := nq) P
  rw [← hsum, card_openCoins_split_nat] at hpb
  have hZ : 0 < Fintype.card (Fin 1 → Fin n → E) * Fintype.card E := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have h2 : S * Fintype.card E ≤ 18 * Fintype.card (AfterLam n nq) := by
    refine Nat.le_of_mul_le_mul_left ?_ hZ
    simp only [Fintype.card_eq_nat_card] at hpb ⊢
    generalize Nat.card (Fin 1 → Fin n → E) = a at hpb ⊢
    generalize Nat.card E = e at hpb ⊢
    generalize Nat.card (AfterLam n nq) = b at hpb ⊢
    calc a * e * (S * e) = a * (e * S) * e := by ring
      _ ≤ 18 * (a * e * b) := hpb
      _ = _ := by ring
  have h2' : (S : ℝ≥0∞) * Fintype.card E ≤ 18 * Fintype.card (AfterLam n nq) := by exact_mod_cast h2
  have hE : (Fintype.card E : ℝ≥0∞) = 2 ^ 192 := by
    have h : Fintype.card E = 2 ^ 192 := by convert LeanVM.Protocol.card_E
    rw [h, Nat.cast_pow, Nat.cast_ofNat]
  have hT := card_afterLam_ne_zero n nq
  have hTt : (Fintype.card (AfterLam n nq) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hEt : (Fintype.card E : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hE0 : (Fintype.card E : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  unfold shareAfter
  rw [← hS, ← hE]
  calc (S : ℝ≥0∞) / Fintype.card (AfterLam n nq)
      = S * Fintype.card E / (Fintype.card (AfterLam n nq) * Fintype.card E) :=
        (ENNReal.mul_div_mul_right _ _ hE0 hEt).symm
    _ ≤ 18 * Fintype.card (AfterLam n nq) / (Fintype.card (AfterLam n nq) * Fintype.card E) :=
        ENNReal.div_le_div_right h2' _
    _ = 18 / Fintype.card E := by
        rw [mul_comm (Fintype.card (AfterLam n nq) : ℝ≥0∞) (Fintype.card E : ℝ≥0∞),
          ENNReal.mul_div_mul_right _ _ hT hTt]

/-! ### `SimCoinsFree`, `SimCoinsPoint` from the three statements -/

/-- **`SimCoinsFree` from the bridge, `PostLam` and `PreLam`**: `εC = εB + εpre + εpost`. -/
theorem simCoinsFree_of (nq : ℕ) (good : List E → Prop) {εB εpost εpre : ℕ → ℕ → ℝ≥0∞}
    (hB : SimBridge L nq good εB) (hpost : PostLam L nq good εpost) (hpre : PreLam L nq good εpre) :
    SimCoinsFree L nq good (fun Q Qpre ↦ εB Q Qpre + εpre Q Qpre + εpost Q Qpre) := by
  classical
  intro fake D σ mid Q Qpre E₀ hE hQ B β hβ
  rw [prEvent_coinsTest]
  have h1 := (hB fake D mid Q Qpre E₀ hE hQ).prEvent_le (InB fun _ co ↦ B co)
  have h2 := hpost fake D mid Q Qpre E₀ hE hQ (fun _ co ↦ B co)
  have h3 := hpre fake D mid Q Qpre E₀ hE hQ (shareAfter B) (shareAfter_le_one B)
  have h4 : avgZL (shareAfter B) ≤ β := by
    rw [avgZL_shareAfter]
    exact ENNReal.div_le_of_le_mul hβ
  calc _ ≤ _ := h1
    _ ≤ ((Q + 1) * avgZL (shareAfter B) + εpre Q Qpre + εpost Q Qpre) + εB Q Qpre := by
        exact add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl
    _ ≤ ((Q + 1) * β + εpre Q Qpre + εpost Q Qpre) + εB Q Qpre := by gcongr
    _ = _ := by ring

/-- **`SimCoinsPoint` from the bridge and `PostLam`**: `εP = εB + εpost` (no grinding). -/
theorem simCoinsPoint_of (nq : ℕ) (good : List E → Prop) (Pof : List E → Fin 6 → E) {εB εpost : ℕ → ℕ → ℝ≥0∞}
    (hB : SimBridge L nq good εB) (hpost : PostLam L nq good εpost) :
    SimCoinsPoint L nq good Pof (fun Q Qpre ↦ εB Q Qpre + εpost Q Qpre) := by
  classical
  intro fake D σ mid Q Qpre E₀ hE hQ
  rw [prEvent_coinsTest]
  have h1 := (hB fake D mid Q Qpre E₀ hE hQ).prEvent_le (InB fun pt co ↦ MaskBad.PointBad (Pof pt) co)
  have h2 := hpost fake D mid Q Qpre E₀ hE hQ (fun pt co ↦ MaskBad.PointBad (Pof pt) co)
  have h3 := expect_optVal_le_const (simCoinsM L fake good D mid nq E₀)
    (fun pt co ↦ shareAfter (MaskBad.PointBad (Pof pt)) co.z co.lam) (18 / 2 ^ 192)
    (fun pt co ↦ shareAfter_pointBad_le nq _ _ _)
  have h4 : (18 / 2 ^ 192 : ℝ≥0∞) ≤ (Q + 1) * (18 / 2 ^ 192) := le_mul_of_one_le_left' (by simp)
  calc _ ≤ _ := h1
    _ ≤ ((Q + 1) * (18 / 2 ^ 192) + εpost Q Qpre) + εB Q Qpre := by
        exact add_le_add (h2.trans (add_le_add (h3.trans h4) le_rfl)) le_rfl
    _ = _ := by ring

end

end V5z.StepWT

/-- info: 'V5z.StepWT.simCoinsFree_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simCoinsFree_of

/-- info: 'V5z.StepWT.simCoinsPoint_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simCoinsPoint_of
