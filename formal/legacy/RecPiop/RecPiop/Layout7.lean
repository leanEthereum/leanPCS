-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v7's layout lemma (`docs/night/rlcvp.md` §3 step 3),
-- the analogue of `Layout.lean`.
import RecPiop.LinearCopy
import RecPiop.LZero
import RecPiop.Layout

/-!
# π2v7: the copy sum from `Q`'s layout (the linear copy argument)

`rlcvp.md` §1, §3. `Q`'s slots hold `H = x h'` (below `N`), `q`'s two digits (`A = A_0 + Z_V A_1`, below `2N`) and
`G` (below `N`, the prover's). With `D = (α + x)(α + σ)`, `p = P_v + κ` (`P_v` over every pair, the ports' fingerprints
at the holes: `pvAll`), `c = c(α)` the public side's sum and `L_0 = Z_V / x` the Lagrange polynomial of `0`

`R = c L_0 D + w (α + σ) + p (α + x)`,   `I = D² H + x Z_V D A + x² Z_V³ G + x D R`   (`iPoly7`, of degree at most
`4N + 1`: `natDegree_iPoly7_le`).

**The lemma** (`lcOK_of_iPoly7`): if `I = 0` then either `α` is a pole or `D(0) ≠ 0`, so `H(0) = 0`, `h' = H/x` has
degree below `N − 1`, `Σ_V h' = 0`, and `I/x = D (D h' + R) + Z_V D A + x Z_V³ G = 0` gives `D h' = R` on `V_m`; with
`h = h' + c L_0` (`Σ_V L_0 = 1`) that is `h D = w (α + σ) + p (α + x)` there and `Σ_V h = c`: `LCOK`. No claim reads
the sum; `G` weighs `x² Z_V³`, a multiple of `x Z_V` past `Z_V`'s simple zero, so it moves neither `H(0)` nor `h'`.
-/

set_option linter.unusedSectionVars false

namespace RecPiop

open Finset Polynomial

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F]

namespace Circuit

variable (G : Circuit F) (ω : ℕ → F)

/-- **`P_v` over every pair**: the internal pairs' pushes and the ports' fingerprints at the holes,
`w + Σ_{p} I_p (E_p + w)`. -/
noncomputable def pvAll (wP : F[X]) (γ : F) : F[X] :=
  G.pushPolyV ω wP γ + G.tPoly ω (fun _ => wP) wP γ

/-- `D = (α + x)(α + σ)`. -/
noncomputable def dPoly7 (S : SetupPolys G ω) (α : F) : F[X] := (C α + X) * (C α + S.σP)

/-- `R = c L_0 D + w (α + σ) + (P_v + κ)(α + x)`. -/
noncomputable def rPoly7 (S : SetupPolys G ω) (wP : F[X]) (α γ c : F) : F[X] :=
  C c * G.lZero ω * G.dPoly7 ω S α + wP * (C α + S.σP) + (G.pvAll ω wP γ + S.κP) * (C α + X)

/-- **The identity's claim** `I = D² H + x Z_V D A + x² Z_V³ G + x D R`. -/
noncomputable def iPoly7 (S : SetupPolys G ω) (wP HP AP GP : F[X]) (α γ c : F) : F[X] :=
  G.dPoly7 ω S α ^ 2 * HP + X * G.zV ω * G.dPoly7 ω S α * AP + X ^ 2 * G.zV ω ^ 3 * GP +
    X * G.dPoly7 ω S α * G.rPoly7 ω S wP α γ c

variable {G ω} {n : ℕ}

/-! ## The pushes on `V_m` -/

/-- **The ports' part on `V_m`**: `E_p + w` at a hole, zero elsewhere. -/
theorem tPolyW_eval (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (wP : F[X]) (γ : F) {i : ℕ}
    (hi : i < G.N) :
    (G.tPoly ω (fun _ => wP) wP γ).eval (ω i) =
      if G.IsHole i then G.push (fun j => wP.eval (ω j)) γ i + wP.eval (ω i) else 0 := by
  unfold tPoly
  rw [eval_finsetSum]
  by_cases hh : G.IsHole i
  · rw [if_pos hh]
    have hh' : (G.role i).isPort = true := hh
    have hf : (G.role i).isForward = false := by
      cases hr : G.role i <;> rw [hr] at hh' <;> simp_all [Role.isForward, Role.isPort]
    obtain ⟨p₀, hp₀, hi₀⟩ := exists_pair hi hf
    have hm : p₀ ∈ G.portPairs :=
      mem_portPairs.mpr ⟨hp₀, by rw [← role_of_inPair hV hp₀ hi₀]; exact hh'⟩
    rw [Finset.sum_eq_single p₀ (fun p hp hne => by
        rw [eval_mul, ind_eval_not_mem hi (fun h => hne (pair_unique hV (mem_portPairs.mp hp).1 hp₀ h hi₀)),
          zero_mul])
      (fun h => absurd hm h), eval_mul, ind_eval_mem hV hP hn hp₀ hi₀, one_mul, eval_add,
      formulaPoly_eval hV hP wP γ hp₀ hi₀]
    unfold push
    rw [kappa_hole hV hi hh, add_zero]
  · rw [if_neg hh]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [eval_mul, ind_eval_not_mem hi fun h => hh ?_, zero_mul]
    show (G.role i).isPort = true
    rw [role_of_inPair hV (mem_portPairs.mp hp).1 h]
    exact (mem_portPairs.mp hp).2

/-- **`P_v` over every pair and `κ` take the push values on `V_m`.** -/
theorem pvAll_eval (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (wP : F[X]) (γ : F) {i : ℕ}
    (hi : i < G.N) :
    (G.pvAll ω wP γ).eval (ω i) + G.kappa i = G.push (fun j => wP.eval (ω j)) γ i := by
  unfold pvAll
  rw [eval_add, add_assoc, add_comm ((G.tPoly ω (fun _ => wP) wP γ).eval (ω i)), ← add_assoc,
    pushPolyV_eval hV hP hn wP γ hi, tPolyW_eval hV hP hn wP γ hi]
  unfold pushV
  by_cases hh : G.IsHole i
  · rw [if_pos hh, if_pos hh]
    have e : ∀ a b : F, a + (b + a) = b := fun a b => by
      rw [add_comm b a, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    exact e _ _
  · rw [if_neg hh, if_neg hh, add_zero]
    exact G.push_gamma _ hh 0 γ

/-! ## The layout lemma -/

theorem iPoly7_X_mul (S : SetupPolys G ω) (wP h AP GP : F[X]) (α γ c : F) :
    G.iPoly7 ω S wP (X * h) AP GP α γ c = X * (G.dPoly7 ω S α * (G.dPoly7 ω S α * h + G.rPoly7 ω S wP α γ c) +
      G.zV ω * G.dPoly7 ω S α * AP + X * G.zV ω ^ 3 * GP) := by
  unfold iPoly7
  ring

/-- **The layout lemma** (`rlcvp.md` §3 step 3): `I = 0`, for `H` below `N`, gives the state after `α, γ`. -/
theorem lcOK_of_iPoly7 (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (hZ : (G.zV ω).coeff 1 = 1)
    (S : SetupPolys G ω) (pub : ℕ → List F) (wP HP AP GP : F[X]) (α γ : F)
    (hI : G.iPoly7 ω S wP HP AP GP α γ (G.cOf ω pub γ α) = 0) (hH : HP.natDegree < G.N) :
    G.LCOK ω pub (fun j => wP.eval (ω j)) α γ := by
  by_cases hpole : ∃ k < G.N + G.nP, α = ω k
  · exact Or.inr hpole
  refine Or.inl ?_
  have hα : ∀ k < G.N + G.nP, α + ω k ≠ 0 := fun k hk h0 => hpole ⟨k, hk, CharTwo.add_eq_zero.mp h0⟩
  have h2n := N_ge_two hV
  have hD : ∀ i < G.N, (G.dPoly7 ω S α).eval (ω i) ≠ 0 := by
    intro i hi
    unfold dPoly7
    simp only [eval_mul, eval_add, eval_C, eval_X]
    rw [S.σ_eval i hi]
    exact mul_ne_zero (hα i (by omega)) (hα _ (sigma_lt_nTags hV hi))
  have hH0 : HP.eval 0 = 0 := by
    have h0 := congrArg (fun p => p.eval 0) hI
    simp only [iPoly7, eval_add, eval_mul, eval_pow, eval_X, eval_zero] at h0
    have hD0 := hD 0 (by omega)
    rw [hP.zero] at hD0
    simp only [zero_mul, add_zero, ne_eq, zero_pow two_ne_zero, mul_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hD0)
  obtain ⟨h, hh⟩ : X ∣ HP := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    exact hH0
  subst hh
  have hdeg : h.natDegree + 1 < 2 ^ G.logN := by
    by_cases h0 : h = 0
    · rw [h0, natDegree_zero]
      exact h2n
    · rw [natDegree_X_mul h0] at hH
      exact hH
  have hsum := sum_eval_eq_zero_of_natDegree_lt hP hn h hdeg
  rw [iPoly7_X_mul] at hI
  have hQ := (mul_eq_zero.mp hI).resolve_left X_ne_zero
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  refine ⟨fun i => h.eval (ω i) + G.cOf ω pub γ α * (G.lZero ω).eval (ω i), fun i hi => ?_, ?_⟩
  · have hi' := congrArg (fun p => p.eval (ω i)) hQ
    simp only [eval_add, eval_mul, eval_pow, zV_eval hi, zero_mul, mul_zero, add_zero, zero_pow three_ne_zero,
      eval_zero] at hi'
    have key := (mul_eq_zero.mp hi').resolve_left (hD i hi)
    unfold rPoly7 dPoly7 at key
    simp only [eval_add, eval_mul, eval_C, eval_X, S.σ_eval i hi] at key
    have hpv := pvAll_eval hV hP hn wP γ hi
    rw [← S.κ_eval i hi] at hpv
    have hpv' : (G.pvAll ω wP γ).eval (ω i) + S.κP.eval (ω i) = G.push (fun j => wP.eval (ω j)) γ i := hpv
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [hpv'] at key
    linear_combination key - ((wP.eval (ω i)) * (α + ω (G.sigma i)) +
      G.push (fun j => wP.eval (ω j)) γ i * (α + ω i)) * h2
  · have hsum' : ∑ i ∈ range G.N, h.eval (ω i) = 0 := hsum
    rw [Finset.sum_add_distrib, hsum', zero_add, ← Finset.mul_sum, sum_lZero hP hn hZ, mul_one]


/-! ## The degrees -/

theorem natDegree_C_add_le (α : F) {p : F[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    (C α + p).natDegree ≤ d :=
  natDegree_add_le_of_degree_le (by rw [natDegree_C]; exact Nat.zero_le _) hp

theorem natDegree_dPoly7_le (S : SetupPolys G ω) (α : F) : (G.dPoly7 ω S α).natDegree ≤ G.N := by
  have h1 : (C α + X : F[X]).natDegree ≤ 1 := natDegree_C_add_le α natDegree_X_le
  have h2 : (C α + S.σP).natDegree ≤ G.N - 1 := natDegree_C_add_le α (by have := S.σ_deg; omega)
  unfold dPoly7
  refine (natDegree_mul_le_of_le h1 h2).trans ?_
  have : 1 ≤ G.N := Nat.one_le_two_pow
  omega

theorem natDegree_pvAll_le (hV : G.Valid) {wP : F[X]} (hw : wP.natDegree < G.N) (γ : F) :
    (G.pvAll ω wP γ).natDegree ≤ 3 * (G.N - 1) := by
  unfold pvAll
  exact natDegree_add_le_of_degree_le (natDegree_pushPolyV_le hV hw γ)
    ((natDegree_tPoly_le (ω := ω) hV (Φ := fun _ => wP) (fun _ => hw) hw γ).trans (by omega))

theorem natDegree_rPoly7_le (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (S : SetupPolys G ω)
    {wP : F[X]} (hw : wP.natDegree < G.N) (α γ c : F) : (G.rPoly7 ω S wP α γ c).natDegree ≤ 3 * G.N := by
  have h2 := N_ge_two hV
  have hd := natDegree_dPoly7_le (ω := ω) S α
  have hl : (G.lZero ω).natDegree ≤ G.N - 1 := by have := natDegree_lZero (G := G) (ω := ω) hP; omega
  have hcl : (C c * G.lZero ω).natDegree ≤ G.N - 1 := (natDegree_C_mul_le _ _).trans hl
  have hs : (C α + S.σP).natDegree ≤ G.N - 1 := natDegree_C_add_le α (by have := S.σ_deg; omega)
  have hx : (C α + X : F[X]).natDegree ≤ 1 := natDegree_C_add_le α natDegree_X_le
  have hpv := natDegree_pvAll_le (ω := ω) hV hw γ
  have hk : (G.pvAll ω wP γ + S.κP).natDegree ≤ 3 * (G.N - 1) :=
    natDegree_add_le_of_degree_le hpv (by have := S.κ_deg; omega)
  have t1 := natDegree_mul_le_of_le hcl hd
  have t2 := natDegree_mul_le_of_le (Nat.le_sub_one_of_lt hw) hs
  have t3 := natDegree_mul_le_of_le hk hx
  unfold rPoly7
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (t1.trans ?_) (t2.trans ?_)) (t3.trans ?_) <;>
  · generalize G.N = N at *
    omega

/-- **`I` has degree at most `4N + 1`**, for `w, σ, κ, H, G` below `N` and `A` below `2N`. -/
theorem natDegree_iPoly7_le (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n) (S : SetupPolys G ω)
    {wP HP AP GP : F[X]} (hw : wP.natDegree < G.N) (hh : HP.natDegree < G.N) (ha : AP.natDegree < 2 * G.N)
    (hg : GP.natDegree < G.N) (α γ c : F) : (G.iPoly7 ω S wP HP AP GP α γ c).natDegree ≤ 4 * G.N + 1 := by
  have h2 := N_ge_two hV
  have hd := natDegree_dPoly7_le (ω := ω) S α
  have hr := natDegree_rPoly7_le hV hP hn S hw α γ c
  have hz := natDegree_zV_le (G := G) (ω := ω)
  have hX : (X : F[X]).natDegree ≤ 1 := natDegree_X_le
  have hX2 : (X ^ 2 : F[X]).natDegree ≤ 2 := by rw [natDegree_X_pow]
  have t1 := natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 hd) (Nat.le_sub_one_of_lt hh)
  have t2 := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le hX hz) hd)
    (Nat.le_sub_one_of_lt ha)
  have t3 := natDegree_mul_le_of_le (natDegree_mul_le_of_le hX2 (natDegree_pow_le_of_le 3 hz))
    (Nat.le_sub_one_of_lt hg)
  have t4 := natDegree_mul_le_of_le (natDegree_mul_le_of_le hX hd) hr
  unfold iPoly7
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (t1.trans ?_) (t2.trans ?_)) (t3.trans ?_)) (t4.trans ?_) <;>
  · generalize G.N = N at *
    omega

open Classical in
/-- **The identity at a random point** (π2v7): unless `I` is zero, it vanishes at at most `4N + 1` points `t`. -/
theorem card_iPoly7_eval_eq_zero_le [Fintype F] (hV : G.Valid) (hP : Points ω n) (hn : G.logN ≤ n)
    (S : SetupPolys G ω) {wP HP AP GP : F[X]} (hw : wP.natDegree < G.N) (hh : HP.natDegree < G.N)
    (ha : AP.natDegree < 2 * G.N) (hg : GP.natDegree < G.N) (α γ c : F)
    (hne : G.iPoly7 ω S wP HP AP GP α γ c ≠ 0) :
    (univ.filter fun t => (G.iPoly7 ω S wP HP AP GP α γ c).eval t = 0).card ≤ 4 * G.N + 1 :=
  (card_eval_eq_zero_le _ hne).trans (natDegree_iPoly7_le hV hP hn S hw hh ha hg α γ c)

end Circuit

end RecPiop
