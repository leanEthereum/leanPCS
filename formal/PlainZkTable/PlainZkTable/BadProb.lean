-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `badProb ≤ εbad`; `docs/ZK_PLAIN_WHIR.md` §3, "The bad set").
import PlainZkTable.RepresentCompose

/-!
# The bad steps' probability (`badProb ≤ εbad`)

`openingZK_of_prefix` pays twice the probability `badProb` that the real run takes a bad step of the prefix view: a
step after which the coins read so far admit, for some unrevealed leaf, **no good completion leaving that leaf
unopened**. Here that probability is bounded by WP-E's `BadBound` (`9 / 2^128` of the coins at uniform coins).

* **The prefix-bad set** (`BadStar`): the full coins `c` are bad (`¬ Good`: the construction or (V5) at some
  unopened leaf fails, `BadBound`'s event), or their scalars (`z`, `λ`, `α`, drawn before `Q`) are bad for some
  leaf `i` (`ScalarBad`: no query positions `Q` missing `i` make the coins good). A bad step's prefix is extended by
  the run's final coins, so a flagged run ends with coins in `BadStar` (hypothesis `hflag`, the prefix view's).
* **Its share** (`card_badStar`): `#BadStar · (N − 1)^nq ≤ #¬Good · N^nq`, `N` the leaves. Fibre by fibre over the
  scalars: if they are bad for `i`, the `(N − 1)^nq` query vectors missing `i` are all bad, so the fibre's `¬Good`
  share is at least `((N − 1)/N)^nq`, the share of `Q` missing the leaf; otherwise `BadStar = ¬Good` there. So
  `BadStar`'s share is at most `BadBound`'s over `((N − 1)/N)^nq` (`card_badStar_le`).
* **Deployed** (`badStar_W`, `badStar_T`: one out-of-domain point, `nq ≤ 254` queries, (N2) at the point):
  `9 / 2^128 · (N/(N − 1))^nq ≤ 10 / 2^128` at `N = 2^21` (`W`, `2^26` words) and `N = 2^23` (`T`, `2^28`)
  (`(2^21/(2^21 − 1))^254 < 1 + 2^-12.9`).
* **The run** (`badProb_le_of_coins`): if the run's coins (`coinsOf`, read off the final state) are uniform up to
  `εfs` (`CoinsUniform`, WP-O's freshness: the opening's coins are Fiat–Shamir outputs on fresh inputs), then
  `badProb ≤ |BadStar| / |coins| + εfs`. **`badProb_repW`**, **`badProb_repT`**: `badProb ≤ 10 / 2^128 + εfs` for the
  honest table game `repTGame`; **`theorem1_rep_bad`**, **`theorem5_rep_bad`**: Theorems 1 and 5 with it.

The hypotheses left: `hflag` (the prefix view's `bad` steps are prefix-bad, from its definition of `good`/`bad`)
and `hfresh` (`CoinsUniform`, WP-O at the opening's coins).
-/

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics
open OracleComp OracleSpec Common MerkleHide
open Finset
open scoped ENNReal

noncomputable section

namespace BadProb

/-! ## The prefix-bad set -/

/-- The coins with the query positions replaced. -/
def withQ {n m nq : ℕ} (c : OpenCoins n m nq) (Q : Fin nq → Fin (2 ^ (n - 5))) : OpenCoins n m nq :=
  ⟨c.z, c.lam, c.α, Q⟩

@[simp] theorem withQ_withQ {n m nq : ℕ} (c : OpenCoins n m nq) (Q Q' : Fin nq → Fin (2 ^ (n - 5))) :
    withQ (withQ c Q) Q' = withQ c Q' := rfl

@[simp] theorem withQ_Q {n m nq : ℕ} (c : OpenCoins n m nq) (Q : Fin nq → Fin (2 ^ (n - 5))) :
    (withQ c Q).Q = Q := rfl

theorem withQ_self {n m nq : ℕ} (c : OpenCoins n m nq) : withQ c c.Q = c := rfl

variable (L : Layout) {m nq : ℕ} (p : Fin L.dv → E)

/-- **Good coins** (`BadBound`'s event's complement): the construction, and (V5) at every leaf off the queries. -/
abbrev Good (c : OpenCoins L.n m nq) : Prop :=
  L.Cancels c p ∧ ∀ π : Fin (2 ^ (L.n - 5)), (∀ j, c.Q j ≠ π) → L.BlockFree c p π

/-- **Bad scalars**: for some leaf `i`, no query positions missing `i` make the coins good (a prefix of the coins
before `Q` with no good completion leaving `i` unopened). A function of the scalars only (`scalarBad_withQ`). -/
def ScalarBad (c : OpenCoins L.n m nq) : Prop :=
  ∃ i : Fin (2 ^ (L.n - 5)), ∀ Q : Fin nq → Fin (2 ^ (L.n - 5)), (∀ j, Q j ≠ i) → ¬ Good L p (withQ c Q)

/-- **The prefix-bad set**: bad coins, or bad scalars. -/
def BadStar (c : OpenCoins L.n m nq) : Prop := ¬ Good L p c ∨ ScalarBad L p c

theorem scalarBad_withQ (c : OpenCoins L.n m nq) (Q : Fin nq → Fin (2 ^ (L.n - 5))) :
    ScalarBad L p (withQ c Q) ↔ ScalarBad L p c := Iff.rfl

/-! ## Its share -/

/-- The query vectors missing a leaf: `(N − 1)^nq`. -/
theorem card_missing {N : ℕ} (nq : ℕ) (i : Fin N) :
    (univ.filter fun Q : Fin nq → Fin N ↦ ∀ j, Q j ≠ i).card = (N - 1) ^ nq := by
  have : (univ.filter fun Q : Fin nq → Fin N ↦ ∀ j, Q j ≠ i) = Fintype.piFinset fun _ ↦ univ.erase i := by
    ext Q
    simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    card_univ, Fintype.card_fin]

/-- The coins as query positions and scalars. -/
def splitQ (n m nq : ℕ) :
    OpenCoins n m nq ≃ (Fin nq → Fin (2 ^ (n - 5))) × ((Fin m → Fin n → E) × E × (Fin 6 → E)) where
  toFun c := (c.Q, (c.z, c.lam, c.α))
  invFun x := ⟨x.2.1, x.2.2.1, x.2.2.2, x.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
/-- **The prefix-bad share**: `#BadStar · (N − 1)^nq ≤ #¬Good · N^nq`, `N = 2^(n − 5)` the leaves. -/
theorem card_badStar :
    (univ.filter fun c : OpenCoins L.n m nq ↦ BadStar L p c).card * (2 ^ (L.n - 5) - 1) ^ nq ≤
      (univ.filter fun c : OpenCoins L.n m nq ↦ ¬ Good L p c).card * (2 ^ (L.n - 5)) ^ nq := by
  set N := 2 ^ (L.n - 5)
  have hsum := MaskBad.card_filter_eq_sum (splitQ L.n m nq) (fun c ↦ BadStar L p c)
  have hsum' := MaskBad.card_filter_eq_sum (splitQ L.n m nq) (fun c ↦ ¬ Good L p c)
  rw [hsum, hsum', sum_mul, sum_mul]
  refine sum_le_sum fun y _ ↦ ?_
  set c₀ := (splitQ L.n m nq).symm (fun _ ↦ ⟨0, by positivity⟩, y)
  have hfib : ∀ Q, (splitQ L.n m nq).symm (Q, y) = withQ c₀ Q := fun _ ↦ rfl
  simp_rw [hfib]
  by_cases hs : ScalarBad L p c₀
  · obtain ⟨i, hi⟩ := hs
    have h₁ : (univ.filter fun Q : Fin nq → Fin N ↦ BadStar L p (withQ c₀ Q)).card ≤ N ^ nq := by
      refine (card_filter_le _ _).trans_eq ?_
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h₂ : (N - 1) ^ nq ≤ (univ.filter fun Q : Fin nq → Fin N ↦ ¬ Good L p (withQ c₀ Q)).card := by
      rw [← card_missing nq i]
      exact card_le_card fun Q hQ ↦ by
        simp only [mem_filter, mem_univ, true_and] at hQ ⊢
        exact hi Q hQ
    calc _ ≤ N ^ nq * (N - 1) ^ nq := Nat.mul_le_mul_right _ h₁
      _ = (N - 1) ^ nq * N ^ nq := mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_right _ h₂
  · have e : (univ.filter fun Q : Fin nq → Fin N ↦ BadStar L p (withQ c₀ Q)) =
        univ.filter fun Q : Fin nq → Fin N ↦ ¬ Good L p (withQ c₀ Q) := by
      refine filter_congr fun Q _ ↦ ?_
      unfold BadStar
      rw [scalarBad_withQ]
      simp [hs]
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

open scoped Classical in
/-- **The prefix-bad share from `BadBound`**: `#BadStar · (N − 1)^nq ≤ ε · |coins| · N^nq`. -/
theorem card_badStar_le {ε : ℝ≥0∞} (hB : L.BadBound m nq p ε) :
    ((univ.filter fun c : OpenCoins L.n m nq ↦ BadStar L p c).card : ℝ≥0∞) * ((2 ^ (L.n - 5) - 1) ^ nq : ℕ) ≤
      ε * Fintype.card (OpenCoins L.n m nq) * ((2 ^ (L.n - 5)) ^ nq : ℕ) := by
  have h := card_badStar L p (m := m) (nq := nq)
  have h' : ((univ.filter fun c : OpenCoins L.n m nq ↦ BadStar L p c).card : ℝ≥0∞) *
      ((2 ^ (L.n - 5) - 1) ^ nq : ℕ) ≤
      ((univ.filter fun c : OpenCoins L.n m nq ↦ ¬ Good L p c).card : ℝ≥0∞) * ((2 ^ (L.n - 5)) ^ nq : ℕ) := by
    exact_mod_cast h
  refine h'.trans ?_
  gcongr
  exact hB

/-! ## The deployed numbers -/

/-- `9 N^nq ≤ 10 (N − 1)^nq` for `nq ≤ k`, from `k`. -/
theorem nine_le_ten {N k nq : ℕ} (hN : 2 ≤ N) (hk : nq ≤ k) (h : 9 * N ^ k ≤ 10 * (N - 1) ^ k) :
    9 * N ^ nq ≤ 10 * (N - 1) ^ nq := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpos : 0 < (N - 1) ^ d := Nat.pow_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 9 * N ^ nq * (N - 1) ^ d ≤ 9 * N ^ nq * N ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 9 * N ^ (nq + d) := by rw [pow_add]; ring
    _ ≤ 10 * (N - 1) ^ (nq + d) := h
    _ = 10 * (N - 1) ^ nq * (N - 1) ^ d := by rw [pow_add]; ring

theorem nine_le_ten_21 : 9 * (2 ^ 21 : ℕ) ^ 254 ≤ 10 * (2 ^ 21 - 1) ^ 254 := by norm_num

theorem nine_le_ten_23 : 9 * (2 ^ 23 : ℕ) ^ 254 ≤ 10 * (2 ^ 23 - 1) ^ 254 := by norm_num

open scoped Classical in
/-- From `9 / 2^128` and `9 N^nq ≤ 10 (N − 1)^nq`: the prefix-bad share is at most `10 / 2^128`. -/
theorem badStar_ten {N : ℕ} (hN : 2 ≤ N) (hN' : N = 2 ^ (L.n - 5)) (h9 : 9 * N ^ nq ≤ 10 * (N - 1) ^ nq)
    (hB : L.BadBound m nq p (9 / 2 ^ 128)) :
    ((univ.filter fun c : OpenCoins L.n m nq ↦ BadStar L p c).card : ℝ≥0∞) ≤
      10 / 2 ^ 128 * Fintype.card (OpenCoins L.n m nq) := by
  have h := card_badStar_le L p hB
  rw [← hN'] at h
  have ha0 : (((N - 1) ^ nq : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < (N - 1) ^ nq := Nat.pow_pos (by omega)
    exact_mod_cast this.ne'
  have hat : (((N - 1) ^ nq : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (ENNReal.mul_le_mul_iff_left ha0 hat).1 (h.trans ?_)
  set a : ℕ := (N - 1) ^ nq
  set b : ℕ := N ^ nq
  have h9' : (9 : ℝ≥0∞) * (b : ℝ≥0∞) ≤ 10 * (a : ℝ≥0∞) := by
    have : ((9 * b : ℕ) : ℝ≥0∞) ≤ ((10 * a : ℕ) : ℝ≥0∞) := Nat.cast_le.2 h9
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
  calc 9 / 2 ^ 128 * (Fintype.card (OpenCoins L.n m nq) : ℝ≥0∞) * (b : ℝ≥0∞)
      = ((2 : ℝ≥0∞) ^ 128)⁻¹ * Fintype.card (OpenCoins L.n m nq) * (9 * (b : ℝ≥0∞)) := by
        rw [ENNReal.div_eq_inv_mul]; ring
    _ ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ * Fintype.card (OpenCoins L.n m nq) * (10 * (a : ℝ≥0∞)) := by
        gcongr
    _ = 10 / 2 ^ 128 * Fintype.card (OpenCoins L.n m nq) * (a : ℝ≥0∞) := by
        rw [ENNReal.div_eq_inv_mul]; ring

open scoped Classical in
/-- **`W`'s prefix-bad share, deployed** (`2^26` words, `2^21` leaves; one out-of-domain point, `nq ≤ 254`, (N2)):
`10 / 2^128` (`9 / 2^128 · (2^21/(2^21 − 1))^nq`). -/
theorem badStar_W {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (p : Fin wLayout.dv → E) (hN2 : N2W p) :
    ((univ.filter fun c : OpenCoins wLayout.n 1 nq ↦ BadStar wLayout p c).card : ℝ≥0∞) ≤
      10 / 2 ^ 128 * Fintype.card (OpenCoins wLayout.n 1 nq) :=
  badStar_ten wLayout p (N := 2 ^ 21) (by norm_num) rfl
    (nine_le_ten (by norm_num) (by omega) nine_le_ten_21) (MaskBad.wLayout_badBound_deployed hq p hN2)

open scoped Classical in
/-- **`T`'s prefix-bad share, deployed** (`2^28` words, `2^23` leaves): `10 / 2^128`. -/
theorem badStar_T {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (p : Fin tLayout.dv → E) (hN2 : N2T p) :
    ((univ.filter fun c : OpenCoins tLayout.n 1 nq ↦ BadStar tLayout p c).card : ℝ≥0∞) ≤
      10 / 2 ^ 128 * Fintype.card (OpenCoins tLayout.n 1 nq) :=
  badStar_ten tLayout p (N := 2 ^ 23) (by norm_num) rfl
    (nine_le_ten (by norm_num) (by omega) nine_le_ten_23) (MaskBad.tLayout_badBound_deployed hq p hN2)

end BadProb

/-! ## The run -/

namespace TGame

variable {L : Layout} (Γ : TGame L) (bad : (Fin L.dv → E) → Γ.DS → Γ.DQ → Prop)
  [SampleableType (Fin L.maskDim → K)]

/-- The real run with the flagged oracle, the mask drawn. -/
abbrev flagExp (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    ProbComp (Bool × Γ.FState) :=
  ($ᵗ (Fin L.maskDim → K) : ProbComp _) >>= Γ.flagRun bad D p A

open scoped Classical in
/-- **The run's coins are uniform up to `εfs`** (WP-O's form: the opening's coins are Fiat–Shamir outputs on fresh
inputs): for every set of coins, the run's coins `coinsOf z` fall in it with at most its share plus `εfs`. -/
def CoinsUniform (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) {C : Type}
    [Fintype C] (coinsOf : Bool × Γ.FState → C) (εfs : ℝ≥0∞) : Prop :=
  ∀ B : C → Prop, Pr{let z ← Γ.flagExp bad D p A}[B (coinsOf z)] ≤
    ((univ.filter B).card : ℝ≥0∞) / Fintype.card C + εfs

open scoped Classical in
/-- **`badProb` from the coins**: if a flagged run ends with coins in `B`, and the coins are uniform up to `εfs`,
then `badProb ≤ |B| / |coins| + εfs`. -/
theorem badProb_le_of_coins (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    {C : Type} [Fintype C] (coinsOf : Bool × Γ.FState → C) (B : C → Prop) {εfs : ℝ≥0∞}
    (hflag : ∀ z ∈ support (Γ.flagExp bad D p A), Γ.Flagged z.2 → B (coinsOf z))
    (hfresh : Γ.CoinsUniform bad D p A coinsOf εfs) :
    Γ.badProb bad D p A ≤ ((univ.filter B).card : ℝ≥0∞) / Fintype.card C + εfs :=
  (prEvent_mono_of_support (Γ.flagExp bad D p A) (fun z ↦ Γ.Flagged z.2) (fun z ↦ B (coinsOf z)) hflag).trans
    (hfresh B)

open scoped Classical in
/-- **`badProb` from the prefix-bad set**: the run's coins at one out-of-domain point and `nq` queries, a flagged run
ending in `BadStar`, the coins uniform up to `εfs`, and `BadStar`'s share at most `β`: `badProb ≤ β + εfs`. -/
theorem badProb_le_badStar {nq : ℕ} (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (coinsOf : Bool × Γ.FState → OpenCoins L.n 1 nq) {β εfs : ℝ≥0∞}
    (hβ : ((univ.filter fun c : OpenCoins L.n 1 nq ↦ BadProb.BadStar L p c).card : ℝ≥0∞) ≤
      β * Fintype.card (OpenCoins L.n 1 nq))
    (hflag : ∀ z ∈ support (Γ.flagExp bad D p A), Γ.Flagged z.2 → BadProb.BadStar L p (coinsOf z))
    (hfresh : Γ.CoinsUniform bad D p A coinsOf εfs) :
    Γ.badProb bad D p A ≤ β + εfs :=
  (Γ.badProb_le_of_coins bad D p A coinsOf _ hflag hfresh).trans (by gcongr; exact ENNReal.div_le_of_le_mul hβ)

/-! ### From the permutation's edges `E₀` -/

/-- The real run from the edges `E₀` with the flagged oracle, the mask drawn. -/
abbrev flagExpFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) : ProbComp (Bool × Γ.FState) :=
  ($ᵗ (Fin L.maskDim → K) : ProbComp _) >>= Γ.flagRunFrom bad D p A E₀

theorem flagExpFrom_nil (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    Γ.flagExpFrom bad D p A [] = Γ.flagExp bad D p A := rfl

open scoped Classical in
/-- **The run's coins from the edges `E₀` are uniform up to `εfs`** (`CoinsUniform` from `E₀`). -/
def CoinsUniformFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) {C : Type} [Fintype C] (coinsOf : Bool × Γ.FState → C) (εfs : ℝ≥0∞) :
    Prop :=
  ∀ B : C → Prop, Pr{let z ← Γ.flagExpFrom bad D p A E₀}[B (coinsOf z)] ≤
    ((univ.filter B).card : ℝ≥0∞) / Fintype.card C + εfs

open scoped Classical in
/-- **`badProbFrom` from the coins** (`badProb_le_of_coins` from the edges `E₀`). -/
theorem badProbFrom_le_of_coins (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) {C : Type} [Fintype C] (coinsOf : Bool × Γ.FState → C) (B : C → Prop)
    {εfs : ℝ≥0∞} (hflag : ∀ z ∈ support (Γ.flagExpFrom bad D p A E₀), Γ.Flagged z.2 → B (coinsOf z))
    (hfresh : Γ.CoinsUniformFrom bad D p A E₀ coinsOf εfs) :
    Γ.badProbFrom bad D p A E₀ ≤ ((univ.filter B).card : ℝ≥0∞) / Fintype.card C + εfs :=
  (prEvent_mono_of_support (Γ.flagExpFrom bad D p A E₀) (fun z ↦ Γ.Flagged z.2) (fun z ↦ B (coinsOf z))
    hflag).trans (hfresh B)

open scoped Classical in
/-- **`badProbFrom` from the prefix-bad set** (`badProb_le_badStar` from the edges `E₀`):
`badProbFrom ≤ β + εfs`. -/
theorem badProbFrom_le_badStar {nq : ℕ} (D : Fin L.dataDim → K) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (E₀ : PermutationEdges KeccakState)
    (coinsOf : Bool × Γ.FState → OpenCoins L.n 1 nq) {β εfs : ℝ≥0∞}
    (hβ : ((univ.filter fun c : OpenCoins L.n 1 nq ↦ BadProb.BadStar L p c).card : ℝ≥0∞) ≤
      β * Fintype.card (OpenCoins L.n 1 nq))
    (hflag : ∀ z ∈ support (Γ.flagExpFrom bad D p A E₀), Γ.Flagged z.2 → BadProb.BadStar L p (coinsOf z))
    (hfresh : Γ.CoinsUniformFrom bad D p A E₀ coinsOf εfs) :
    Γ.badProbFrom bad D p A E₀ ≤ β + εfs :=
  (Γ.badProbFrom_le_of_coins bad D p A E₀ coinsOf _ hflag hfresh).trans
    (by gcongr; exact ENNReal.div_le_of_le_mul hβ)

end TGame

/-! ## The honest table game -/

/-- **`badProb` for `W`'s honest opening** (`2^26` words): `≤ 10 / 2^128 + εfs` at every (N2) point, given that a
flagged run ends with prefix-bad coins (`hflag`, the prefix view's) and the coins are uniform up to `εfs`
(`hfresh`, WP-O). -/
theorem badProb_repW [SampleableType (Fin wLayout.maskDim → K)]
    (rev : (Fin wLayout.dv → E) → OpenOut → Finset (Fin (nLeaves wLayout)))
    (P : ∀ p, (repTGame wLayout rev (qp wLayout.n)).PrefixView p) {nq : ℕ} (hq : nq + 1 < 2 ^ 8)
    (coinsOf : (Fin wLayout.dv → E) → Bool × (repTGame wLayout rev (qp wLayout.n)).FState →
      OpenCoins wLayout.n 1 nq) {εfs : ℝ≥0∞}
    (hflag : ∀ D p A, N2W p → ∀ z ∈ support ((repTGame wLayout rev (qp wLayout.n)).flagExp
      (fun q ↦ (P q).bad) D p A), TGame.Flagged _ z.2 → BadProb.BadStar wLayout p (coinsOf p z))
    (hfresh : ∀ D p A, N2W p →
      (repTGame wLayout rev (qp wLayout.n)).CoinsUniform (fun q ↦ (P q).bad) D p A (coinsOf p) εfs) :
    ∀ D p A, N2W p →
      (repTGame wLayout rev (qp wLayout.n)).badProb (fun q ↦ (P q).bad) D p A ≤ 10 / 2 ^ 128 + εfs :=
  fun D p A hN ↦ TGame.badProb_le_badStar _ _ D p A (coinsOf p) (BadProb.badStar_W hq p hN)
    (hflag D p A hN) (hfresh D p A hN)

/-- **`badProb` for `T`'s honest opening** (`2^28` words): `≤ 10 / 2^128 + εfs`. -/
theorem badProb_repT [SampleableType (Fin tLayout.maskDim → K)]
    (rev : (Fin tLayout.dv → E) → OpenOut → Finset (Fin (nLeaves tLayout)))
    (P : ∀ p, (repTGame tLayout rev (qp tLayout.n)).PrefixView p) {nq : ℕ} (hq : nq + 1 < 2 ^ 8)
    (coinsOf : (Fin tLayout.dv → E) → Bool × (repTGame tLayout rev (qp tLayout.n)).FState →
      OpenCoins tLayout.n 1 nq) {εfs : ℝ≥0∞}
    (hflag : ∀ D p A, N2T p → ∀ z ∈ support ((repTGame tLayout rev (qp tLayout.n)).flagExp
      (fun q ↦ (P q).bad) D p A), TGame.Flagged _ z.2 → BadProb.BadStar tLayout p (coinsOf p z))
    (hfresh : ∀ D p A, N2T p →
      (repTGame tLayout rev (qp tLayout.n)).CoinsUniform (fun q ↦ (P q).bad) D p A (coinsOf p) εfs) :
    ∀ D p A, N2T p →
      (repTGame tLayout rev (qp tLayout.n)).badProb (fun q ↦ (P q).bad) D p A ≤ 10 / 2 ^ 128 + εfs :=
  fun D p A hN ↦ TGame.badProb_le_badStar _ _ D p A (coinsOf p) (BadProb.badStar_T hq p hN)
    (hflag D p A hN) (hfresh D p A hN)

/-- **Theorem 1 at the honest table game, the bad steps bounded**: within
`2 · merkleTerm + 2 (10 / 2^128 + εfs)`. -/
theorem theorem1_rep_bad [SampleableType (Fin wLayout.maskDim → K)]
    (rev : (Fin wLayout.dv → E) → OpenOut → Finset (Fin (nLeaves wLayout)))
    (P : ∀ p, (repTGame wLayout rev (qp wLayout.n)).PrefixView p)
    (shifts : ∀ D D' p, N2W p → wLayout.dataValue D p = wLayout.dataValue D' p → (P p).Shifts D D')
    {nq : ℕ} (hq : nq + 1 < 2 ^ 8)
    (coinsOf : (Fin wLayout.dv → E) → Bool × (repTGame wLayout rev (qp wLayout.n)).FState →
      OpenCoins wLayout.n 1 nq) {εfs : ℝ≥0∞}
    (hflag : ∀ D p A, N2W p → ∀ z ∈ support ((repTGame wLayout rev (qp wLayout.n)).flagExp
      (fun q ↦ (P q).bad) D p A), TGame.Flagged _ z.2 → BadProb.BadStar wLayout p (coinsOf p z))
    (hfresh : ∀ D p A, N2W p →
      (repTGame wLayout rev (qp wLayout.n)).CoinsUniform (fun q ↦ (P q).bad) D p A (coinsOf p) εfs)
    (hpair : PairCoinsW) :
    Theorem1 N2W fun Q ↦
      2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock (qp wLayout.n) Q + 2 * (10 / 2 ^ 128 + εfs) :=
  theorem1_rep rev P shifts (badProb_repW rev P hq coinsOf hflag hfresh) hpair

/-- **Theorem 5 at the honest table game, the bad steps bounded**: within
`2 · merkleTerm + 2 (10 / 2^128 + εfs)`. -/
theorem theorem5_rep_bad [SampleableType (Fin tLayout.maskDim → K)]
    (rev : (Fin tLayout.dv → E) → OpenOut → Finset (Fin (nLeaves tLayout)))
    (P : ∀ p, (repTGame tLayout rev (qp tLayout.n)).PrefixView p)
    (shifts : ∀ D D' p, N2T p → tLayout.dataValue D p = tLayout.dataValue D' p → (P p).Shifts D D')
    {nq : ℕ} (hq : nq + 1 < 2 ^ 8)
    (coinsOf : (Fin tLayout.dv → E) → Bool × (repTGame tLayout rev (qp tLayout.n)).FState →
      OpenCoins tLayout.n 1 nq) {εfs : ℝ≥0∞}
    (hflag : ∀ D p A, N2T p → ∀ z ∈ support ((repTGame tLayout rev (qp tLayout.n)).flagExp
      (fun q ↦ (P q).bad) D p A), TGame.Flagged _ z.2 → BadProb.BadStar tLayout p (coinsOf p z))
    (hfresh : ∀ D p A, N2T p →
      (repTGame tLayout rev (qp tLayout.n)).CoinsUniform (fun q ↦ (P q).bad) D p A (coinsOf p) εfs)
    (hpair : PairCoinsT) :
    Theorem5 N2T fun Q ↦
      2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock (qp tLayout.n) Q + 2 * (10 / 2 ^ 128 + εfs) :=
  theorem5_rep rev P shifts (badProb_repT rev P hq coinsOf hflag hfresh) hpair

end

/-- info: 'V5zCore.PlainZkTable.BadProb.card_badStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BadProb.card_badStar

/-- info: 'V5zCore.PlainZkTable.BadProb.badStar_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BadProb.badStar_W

/-- info: 'V5zCore.PlainZkTable.BadProb.badStar_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BadProb.badStar_T

/-- info: 'V5zCore.PlainZkTable.badProb_repW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badProb_repW

/-- info: 'V5zCore.PlainZkTable.badProb_repT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badProb_repT

/-- info: 'V5zCore.PlainZkTable.theorem1_rep_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem1_rep_bad

/-- info: 'V5zCore.PlainZkTable.theorem5_rep_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem5_rep_bad

end V5zCore.PlainZkTable
