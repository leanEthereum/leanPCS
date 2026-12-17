-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E; `docs/ZK_PLAIN_WHIR.md` §3 "The bad set", §9.3).
import MaskBad.Coins

/-!
# The coordinate conditions (`Good`) and their bad share, for any shape and `m` out-of-domain points

`ZK_PLAIN_WHIR.md` §3 ("The bad set") makes each of (N1), (N3)–(N5) follow from conditions on single coordinates
of the coins (`MaskBad.Sep`); (N2) is the claim point's (`MaskBad.ClaimPoints`). `Good S U P c` collects them for a
**shape** `S` (which table coordinates are the lane bits, (N4)'s low bits `lo`, its separating high bits `hi`, and
the in-lane bits where an out-of-domain point must not be `1`) and the claim point's lane coordinates `P`:

* `alpha_notK`: every `α_i ∉ K` ((N1), (N3), (N5); Lemma 6's dense groups; (K2') at the partner constants);
* `alpha_P`, `alpha_z`: no `α_i` is a conjugate of the claim's or an out-of-domain point's lane coordinate `i`
  ((N3), (N5); the lines' two points distinct, `α_i ≠ c_i`);
* `hi_notK`, `hi_dist`: at the high bits, every `z_k` outside `K` and no conjugate of another ((N4)'s `V`);
* `one`: `z_k ≠ 1` at the bits a mask fixes to `0` (`W`'s `h`: the factor `1 + z_k^h`; `T`'s bits above `M`'s
  support);
* `lo`: `U(z_{k,lo}) ≠ 0` for the chosen nonzero `U ∈ G_{Q ∪ {π}}` of degree `< 2^r`, for every extra position `π`
  (or none) ((N4)'s `U`; `BlockFree` needs `Q ∪ {π}`).

**`card_not_good`**: `#{c | ¬ Good} · |E| ≤ badA · |coins|`, `badA = (6 + m |hi|) |K| + 18 + 18 m + 3 (m² − m) |hi|
+ m |one| + (L + 1) m r` (`L = 2^(n−5)` positions), each term one condition's union bound: `|K|` values of a coordinate
in `K`, `3` conjugates, `1` value `1`, and Schwartz–Zippel `r / |E|` for the multilinear `U(z_lo)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MaskBad

open Finset V5zCore ZkAlg LeanVM.Parameters

noncomputable section

/-! ## (N4)'s `U`: a nonzero element of `G_Q` -/

/-- `g ↦ (g's lane at y)_{y ∈ S}`, `K`-linear. -/
def laneEvalLin {r : ℕ} (Wh : Fin r → K → K) (S : Finset K) : ((Fin r → Bool) → K) →ₗ[K] (S → K) where
  toFun g y := laneEval Wh g y
  map_add' g h := by funext y; simp [laneEval, novel_add]
  map_smul' a g := by
    funext y
    simp only [laneEval, novel, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- **`G_S` is not zero when `|S| < 2^r`**: `2^r` coefficients, `|S|` conditions. -/
theorem exists_ne_zero_mem_GQ {r : ℕ} (Wh : Fin r → K → K) (S : Finset K) (hS : S.card < 2 ^ r) :
    ∃ U ∈ GQ Wh (S : Set K), U ≠ 0 := by
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := laneEvalLin Wh S) (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simpa using hS)
  obtain ⟨U, hU, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨U, fun y hy ↦ congrFun (LinearMap.mem_ker.1 hU) ⟨y, hy⟩, hne⟩

open scoped Classical in
/-- The domain points of the query positions `Q` and of one more position `π` (if any). -/
def pts {L nq : ℕ} (ys : Fin L → K) (Q : Fin nq → Fin L) (o : Option (Fin L)) : Finset K :=
  univ.image (fun j ↦ ys (Q j)) ∪ o.elim ∅ fun π ↦ {ys π}

theorem card_pts_le {L nq : ℕ} (ys : Fin L → K) (Q : Fin nq → Fin L) (o : Option (Fin L)) :
    (pts ys Q o).card ≤ nq + 1 := by
  classical
  unfold pts
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp)) ?_)
  cases o <;> simp

open scoped Classical in
/-- **(N4)'s `U`**: a nonzero element of `G_{Q ∪ {π}}` on the low bits (`0` if there is none). -/
def Uof {r L nq : ℕ} (Wlo : Fin r → K → K) (ys : Fin L → K) (Q : Fin nq → Fin L) (o : Option (Fin L)) :
    (Fin r → Bool) → K :=
  if h : ∃ U ∈ GQ Wlo (pts ys Q o : Set K), U ≠ 0 then Classical.choose h else 0

theorem Uof_mem {r L nq : ℕ} (Wlo : Fin r → K → K) (ys : Fin L → K) (Q : Fin nq → Fin L) (o : Option (Fin L)) :
    Uof Wlo ys Q o ∈ GQ Wlo (pts ys Q o : Set K) := by
  unfold Uof
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact (GQ Wlo _).zero_mem

theorem Uof_ne_zero {r L nq : ℕ} (hq : nq + 1 < 2 ^ r) (Wlo : Fin r → K → K) (ys : Fin L → K)
    (Q : Fin nq → Fin L) (o : Option (Fin L)) : Uof Wlo ys Q o ≠ 0 := by
  have h := exists_ne_zero_mem_GQ Wlo (pts ys Q o) ((card_pts_le ys Q o).trans_lt hq)
  unfold Uof
  simp only [h, ↓reduceDIte]
  exact (Classical.choose_spec h).2

/-! ## The shape and the conditions -/

/-- **A table's shape for the bad set**: the table coordinate of each lane bit; (N4)'s low bits (`U`, degree
`< 2^r`), its separating high bits, and the in-lane bits where an out-of-domain point must not be `1`. -/
structure Shape (n : ℕ) where
  lane : Fin 6 → Fin n
  r : ℕ
  lo : Fin r ↪ Fin n
  hi : Finset (Fin n)
  one : Finset (Fin n)

/-- **The coordinate conditions** at the coins `c`, for the shape `S`, the family `U` (a low-bits polynomial for
the query positions and one more position or none) and the claim point's lane coordinates `P`. -/
structure Good {n m nq : ℕ} (S : Shape n) (U : (Fin nq → Fin (2 ^ (n - 5))) → Option (Fin (2 ^ (n - 5))) →
    (Fin S.r → Bool) → K) (P : Fin 6 → E) (c : OpenCoins n m nq) : Prop where
  alpha_notK : ∀ i, ¬ InK K (c.α i)
  alpha_P : ∀ i, ¬ Conj K (c.α i) (P i)
  alpha_z : ∀ k i, ¬ Conj K (c.α i) (c.z k (S.lane i))
  hi_notK : ∀ k, ∀ b ∈ S.hi, ¬ InK K (c.z k b)
  hi_dist : ∀ k k', k ≠ k' → ∀ b ∈ S.hi, ¬ Conj K (c.z k b) (c.z k' b)
  one : ∀ k, ∀ b ∈ S.one, c.z k b ≠ 1
  lo : ∀ o k, mleK (U c.Q o) (fun j ↦ c.z k (S.lo j)) ≠ 0

/-- **The bad count's numerator** (over `|E|`): `(6 + m |hi|) |K| + 18 + 18 m + 3 (m² − m) |hi| + m |one|
+ (L + 1) m r`. -/
def badA {n : ℕ} (S : Shape n) (m : ℕ) : ℕ :=
  (6 + m * S.hi.card) * Fintype.card K + 18 + 18 * m + 3 * (m * m - m) * S.hi.card + m * S.one.card +
    (2 ^ (n - 5) + 1) * m * S.r

/-! ## The count -/

section Count

open scoped Classical

variable {n m nq : ℕ} (S : Shape n)

theorem sum_const_card {ι : Type*} (s : Finset ι) (a : ℕ) : ∑ _i ∈ s, a = s.card * a := by
  rw [Finset.sum_const, smul_eq_mul]

/-- The block `z_k ∘ lo`. -/
def zloEmb (k : Fin m) : Fin S.r ↪ CoinIdx n m :=
  ⟨fun j ↦ zIdx k (S.lo j), fun a b h ↦ S.lo.injective (by simpa using h)⟩

/-- **The bad share of the coordinate conditions**: `#{c | ¬ Good} · |E| ≤ badA · |coins|`, for any family of
nonzero `U`. -/
theorem card_not_good (U : (Fin nq → Fin (2 ^ (n - 5))) → Option (Fin (2 ^ (n - 5))) → (Fin S.r → Bool) → K)
    (hU : ∀ Q o, U Q o ≠ 0) (P : Fin 6 → E) :
    (univ.filter fun c : OpenCoins n m nq ↦ ¬ Good S U P c).card * Fintype.card E ≤
      badA S m * Fintype.card (OpenCoins n m nq) := by
  -- the seven events
  let E1 : OpenCoins n m nq → Prop := fun c ↦ ∃ i ∈ (univ : Finset (Fin 6)), InK K (c.α i)
  let E2 : OpenCoins n m nq → Prop := fun c ↦ ∃ i ∈ (univ : Finset (Fin 6)), Conj K (c.α i) (P i)
  let E3 : OpenCoins n m nq → Prop := fun c ↦
    ∃ x ∈ (univ : Finset (Fin m × Fin 6)), Conj K (c.α x.2) (c.z x.1 (S.lane x.2))
  let E4 : OpenCoins n m nq → Prop := fun c ↦ ∃ x ∈ (univ : Finset (Fin m)) ×ˢ S.hi, InK K (c.z x.1 x.2)
  let E5 : OpenCoins n m nq → Prop := fun c ↦
    ∃ x ∈ (univ : Finset (Fin m)).offDiag ×ˢ S.hi, Conj K (c.z x.1.1 x.2) (c.z x.1.2 x.2)
  let E6 : OpenCoins n m nq → Prop := fun c ↦ ∃ x ∈ (univ : Finset (Fin m)) ×ˢ S.one, c.z x.1 x.2 = 1
  let E7 : OpenCoins n m nq → Prop := fun c ↦
    ∃ x ∈ (univ : Finset (Option (Fin (2 ^ (n - 5))) × Fin m)), mleK (U c.Q x.1) (fun j ↦ c.z x.2 (S.lo j)) = 0
  have himp : ∀ c, ¬ Good S U P c → E1 c ∨ E2 c ∨ E3 c ∨ E4 c ∨ E5 c ∨ E6 c ∨ E7 c := by
    intro c hc
    by_contra h
    simp only [not_or, E1, E2, E3, E4, E5, E6, E7, not_exists, not_and, mem_univ, true_implies, mem_product,
      mem_offDiag, Prod.forall] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact hc ⟨h1, h2, fun k i ↦ h3 k i, fun k b hb ↦ h4 k b ⟨trivial, hb⟩, fun k k' hk b hb ↦ h5 k k' b ⟨⟨trivial, trivial,
      hk⟩, hb⟩, fun k b hb ↦ h6 k b ⟨trivial, hb⟩, fun o k ↦ h7 o k⟩
  refine card_filter_mul_le_of_imp himp ?_
  have hb : badA S m = 6 * Fintype.card K + (6 * 3 + (m * 6 * 3 + (m * S.hi.card * Fintype.card K +
      ((m * m - m) * S.hi.card * 3 + (m * S.one.card * 1 + (2 ^ (n - 5) + 1) * m * S.r))))) := by
    unfold badA; ring
  rw [hb]
  -- the union bound, one event at a time
  refine card_filter_or_mul_le _ _ _ _ _ ?_ (card_filter_or_mul_le _ _ _ _ _ ?_ (card_filter_or_mul_le _ _ _ _ _ ?_
    (card_filter_or_mul_le _ _ _ _ _ ?_ (card_filter_or_mul_le _ _ _ _ _ ?_ (card_filter_or_mul_le _ _ _ _ _ ?_
      ?_)))))
  · -- (1) `α_i ∈ K`
    have := card_filter_exists_mul_le univ (fun (i : Fin 6) (c : OpenCoins n m nq) ↦ InK K (c.α i))
      (Fintype.card E) (fun _ ↦ Fintype.card K) fun i _ ↦ card_coins_update (αIdx i) _ _ fun f q ↦
        (card_filter_le_of_imp fun x hx ↦ by
          rw [coinsEquiv_symm_α] at hx; dsimp only at hx; rwa [Function.update_self] at hx).trans card_inK.le
    exact card_filter_mul_le_of_imp' (fun ω h ↦ h) (this.trans_eq (by
      simp only [sum_const_card, card_univ, Fintype.card_fin]))
  · -- (2) `α_i` a conjugate of `P_i`
    have := card_filter_exists_mul_le univ (fun (i : Fin 6) (c : OpenCoins n m nq) ↦ Conj K (c.α i) (P i))
      (Fintype.card E) (fun _ ↦ 3) fun i _ ↦ card_coins_update (αIdx i) _ _ fun f q ↦
        (card_filter_le_of_imp fun x hx ↦ by
          rw [coinsEquiv_symm_α] at hx; dsimp only at hx; rwa [Function.update_self] at hx).trans
            (card_conj_le (P i))
    exact card_filter_mul_le_of_imp' (fun ω h ↦ h) (this.trans_eq (by
      simp only [sum_const_card, card_univ, Fintype.card_fin]))
  · -- (3) `α_i` a conjugate of `z_k`'s lane coordinate `i`
    have := card_filter_exists_mul_le univ
      (fun (x : Fin m × Fin 6) (c : OpenCoins n m nq) ↦ Conj K (c.α x.2) (c.z x.1 (S.lane x.2)))
      (Fintype.card E) (fun _ ↦ 3) fun x _ ↦ card_coins_update (αIdx x.2) _ _ fun f q ↦
        (card_filter_le_of_imp (T := fun y ↦ Conj K y (f (zIdx x.1 (S.lane x.2)))) fun y hy ↦ by
          rw [coinsEquiv_symm_α, coinsEquiv_symm_z] at hy
          dsimp only at hy
          rw [Function.update_self,
            Function.update_of_ne (by simp)] at hy
          exact hy).trans (card_conj_le _)
    exact card_filter_mul_le_of_imp' (fun ω h ↦ h) (this.trans_eq (by
      simp only [sum_const_card, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]))
  · -- (4) `z_k b ∈ K` at a high bit
    have := card_filter_exists_mul_le ((univ : Finset (Fin m)) ×ˢ S.hi)
      (fun (x : Fin m × Fin n) (c : OpenCoins n m nq) ↦ InK K (c.z x.1 x.2))
      (Fintype.card E) (fun _ ↦ Fintype.card K) fun x _ ↦ card_coins_update (zIdx x.1 x.2) _ _ fun f q ↦
        (card_filter_le_of_imp fun y hy ↦ by
          rw [coinsEquiv_symm_z] at hy; dsimp only at hy; rwa [Function.update_self] at hy).trans card_inK.le
    exact card_filter_mul_le_of_imp' (fun ω h ↦ h) (this.trans_eq (by
      simp only [sum_const_card, card_product, card_univ, Fintype.card_fin]))
  · -- (5) `z_k b` a conjugate of `z_k' b`, `k ≠ k'`, at a high bit
    have := card_filter_exists_mul_le ((univ : Finset (Fin m)).offDiag ×ˢ S.hi)
      (fun (x : (Fin m × Fin m) × Fin n) (c : OpenCoins n m nq) ↦ Conj K (c.z x.1.1 x.2) (c.z x.1.2 x.2))
      (Fintype.card E) (fun _ ↦ 3) fun x hx ↦ card_coins_update (zIdx x.1.1 x.2) _ _ fun f q ↦ by
        have hk : x.1.1 ≠ x.1.2 := (mem_offDiag.1 (mem_product.1 hx).1).2.2
        refine (card_filter_le_of_imp (T := fun y ↦ Conj K y (f (zIdx x.1.2 x.2))) fun y hy ↦ ?_).trans
          (card_conj_le _)
        rw [coinsEquiv_symm_z, coinsEquiv_symm_z] at hy
        dsimp only at hy
        rw [Function.update_self,
          Function.update_of_ne (by simp [Ne.symm hk])] at hy
        exact hy
    exact card_filter_mul_le_of_imp' (fun ω h ↦ h) (this.trans_eq (by
      simp only [sum_const_card, card_product, offDiag_card, card_univ, Fintype.card_fin]))
  · -- (6) `z_k b = 1`
    have := card_filter_exists_mul_le ((univ : Finset (Fin m)) ×ˢ S.one)
      (fun (x : Fin m × Fin n) (c : OpenCoins n m nq) ↦ c.z x.1 x.2 = 1)
      (Fintype.card E) (fun _ ↦ 1) fun x _ ↦ card_coins_update (zIdx x.1 x.2) _ _ fun f q ↦
        (card_filter_le_of_imp fun y hy ↦ by
          rw [coinsEquiv_symm_z] at hy; dsimp only at hy; rwa [Function.update_self] at hy).trans
            (card_eq_const_le 1)
    exact card_filter_mul_le_of_imp' (fun ω h ↦ h) (this.trans_eq (by
      simp only [sum_const_card, card_product, card_univ, Fintype.card_fin]))
  · -- (7) `U(z_{k,lo}) = 0`: Schwartz–Zippel on the block `z_k ∘ lo`
    have := card_filter_exists_mul_le (univ : Finset (Option (Fin (2 ^ (n - 5))) × Fin m))
      (fun (x : Option (Fin (2 ^ (n - 5))) × Fin m) (c : OpenCoins n m nq) ↦
        mleK (U c.Q x.1) (fun j ↦ c.z x.2 (S.lo j)) = 0)
      (Fintype.card E) (fun _ ↦ S.r) fun x _ ↦ card_coins_block (zloEmb S x.2) _ _ _ fun f q ↦ by
        have hG : (fun y ↦ algebraMap K E (U q x.1 y)) ≠ 0 := by
          intro h0
          apply hU q x.1
          funext y
          exact (algebraMap K E).injective (by simpa using congrFun h0 y)
        refine le_trans (Nat.mul_le_mul_right _ (card_filter_le_of_imp
          (T := fun y : Fin S.r → E ↦ mle (fun t ↦ algebraMap K E (U q x.1 t)) y = 0) fun y hy ↦ ?_))
          (card_mle_eq_zero _ hG)
        have hz : (fun j ↦ ((coinsEquiv n m nq).symm (fill (zloEmb S x.2) f y, q)).z x.2 (S.lo j)) = y := by
          funext j
          rw [coinsEquiv_symm_z]
          exact fill_lo (zloEmb S x.2) f y j
        rw [hz, coinsEquiv_symm_Q] at hy
        exact hy
    exact card_filter_mul_le_of_imp' (fun ω h ↦ h) (this.trans_eq (by
      simp only [sum_const_card, card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
        Fintype.card_fin]))

end Count

end

end MaskBad
