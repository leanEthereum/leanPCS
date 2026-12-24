-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniSound/UniSound/Ids/Facts.lean (`towerWeight`: `tw1_loop`, `G0_eq`, `tw2_loop`, `twStage_getD`,
-- `towP`, `twSum_succ`, `stages_loop`), on `Spec.Pi1.Tower.ringWeightE` (its stage's state `(power, g)`), the
-- coefficients read by `FlockSound.Uni.towerCoefficients_getD`.
module

public import Pi1.Ids.BTarget
public import Base.Heap.Cantor

@[expose] public section

/-!
# The verifier's ring-switch weight in tower order

**`ringWeightE_eq`**: `Spec.Pi1.Tower.ringWeightE p (1 + r) map = Σ_{k<64} d_k Π_n (1 + r_n + p_n^(2^k))`, `d_k` the
map's tower-order coefficients (`towerCoefficients`): the 64 twisted products `G_k` (`tw1_loop`, `G0_eq`), then six
stages, after `J` of which position `m ≡ 0 mod 2^J` holds `Σ_{t<2^J} P_J(m + t) G_(m+t)` (`stages_loop`), and
`P_6(k) = d_k` (`towP_eq_coefD`).
-/

namespace Pi1.Ids.TowerNet

open LeanVM.Parameters Spec.Pi1.Tower Finset FlockSound.Uni

/-! ## `sqn` -/

theorem sqn_add' (x : E) (a b : ℕ) : UniStatement.sqn (UniStatement.sqn x a) b = UniStatement.sqn x (a + b) := by
  rw [sqn_eq, sqn_eq, sqn_eq, ← pow_mul, ← pow_add]

theorem sqn_succ' (x : E) (k : ℕ) : UniStatement.sqn x (k + 1) = UniStatement.sqn x k * UniStatement.sqn x k := by
  rw [sqn_eq, sqn_eq, pow_succ, pow_mul, sq]

theorem getD_setB {a : Array E} {k : ℕ} (v : E) (i : ℕ) (hk : k < a.size) :
    (a.set! k v).getD i 0 = if i = k then v else a.getD i 0 := by
  rw [FlockSound.Uni.getD_set!]
  by_cases h : i = k
  · subst h; simp [hk]
  · simp [Ne.symm h, h]

/-! ## The loops as folds -/

/-- The first loop's step: square the chain (after the first), push `G_k`. -/
def tw1 (a : List E) (b : List E × Array E) (k : ℕ) : List E × Array E :=
  let chain := if k > 0 then b.1.map (fun c ↦ c * c) else b.1
  (chain, b.2.push ((chain.zip a).foldl (fun acc x ↦ acc * (x.2 + x.1)) 1))

/-- A stage's step: `G_k ← G_k + f^(2^k) G_(k + 2^j)` at `k = kk·2^(j+1)`, the power first. -/
def tw2 (j : ℕ) (b : E × Array E) (kk : ℕ) : E × Array E :=
  let power := if kk * (2 * 2 ^ j) > 0 then frob b.1 (2 * 2 ^ j) else b.1
  (power, b.2.set! (kk * (2 * 2 ^ j))
    (b.2.getD (kk * (2 * 2 ^ j)) 0 + power * b.2.getD (kk * (2 * 2 ^ j) + 2 ^ j) 0))

/-- Stage `j`. -/
def twStage (f : List E) (g : Array E) (j : ℕ) : Array E :=
  ((List.range (64 / (2 * 2 ^ j))).foldl (tw2 j) (f.getD j 0, g)).2

theorem foldl_congr' {α β : Type} (F G : α → β → α) (h : ∀ a b, F a b = G a b) (init : α) (l : List β) :
    l.foldl F init = l.foldl G init := by
  rw [show F = G from funext fun a ↦ funext fun b ↦ h a b]

theorem ringWeightE_folds (p a f : List E) :
    ringWeightE p a f = ((List.range 6).foldl (twStage f) ((List.range 64).foldl (tw1 a) (p, #[])).2).getD 0 0 := by
  unfold ringWeightE
  split
  rename_i x g heq
  have h1 : (List.range 64).foldl (tw1 a) (p, #[]) = (x, g) := heq
  rw [h1]
  dsimp only
  rw [foldl_congr' _ (twStage f) ?_]
  · rfl
  · intro g j
    unfold twStage
    rfl

/-! ## The twisted products -/

/-- `G_k`, as the first loop computes it. -/
def G0 (p a : List E) (k : ℕ) : E :=
  List.foldl (fun acc x ↦ acc * (x.2 + x.1)) 1 ((p.map fun c ↦ UniStatement.sqn c k).zip a)

theorem tw1_loop (p a : List E) : ∀ K : ℕ,
    ((List.range (K + 1)).foldl (tw1 a) (p, #[])).1 = p.map (fun c ↦ UniStatement.sqn c K) ∧
      ((List.range (K + 1)).foldl (tw1 a) (p, #[])).2.toList = (List.range (K + 1)).map (G0 p a)
  | 0 => by
    have hp : p.map (fun c ↦ UniStatement.sqn c 0) = p := by
      conv_rhs => rw [← List.map_id p]
      rfl
    refine ⟨?_, ?_⟩ <;> simp [tw1, G0, hp]
  | K + 1 => by
    obtain ⟨h1, h2⟩ := tw1_loop p a K
    have hsq : (p.map fun c ↦ UniStatement.sqn c K).map (fun c ↦ c * c) =
        p.map fun c ↦ UniStatement.sqn c (K + 1) := by
      rw [List.map_map]
      exact List.map_congr_left fun c _ ↦ (sqn_succ' c K).symm
    rw [List.range_succ (n := K + 1), List.foldl_append, List.foldl_cons, List.foldl_nil, tw1]
    simp only [show K + 1 > 0 by omega, ite_true]
    refine ⟨by rw [h1, hsq], ?_⟩
    rw [Array.toList_push, h2, h1, hsq, List.map_append, List.map_singleton]
    rfl

theorem foldl_mul_gen {α : Type} (g : α → E) : ∀ (l : List α) (init : E),
    l.foldl (fun acc x ↦ acc * g x) init = init * (l.map g).prod
  | [], init => by simp
  | x :: l, init => by
    rw [List.foldl_cons, foldl_mul_gen g l, List.map_cons, List.prod_cons, mul_assoc]

/-- **`G_k = Π_n (1 + r_n + p_n^(2^k))`.** -/
theorem G0_eq (k : ℕ) : ∀ (p r : List E), p.length = r.length →
    G0 p (r.map (1 + ·)) k = ∏ n ∈ range p.length, (1 + r.getD n 0 + UniStatement.sqn (p.getD n 0) k)
  | [], r, _ => by simp [G0]
  | c :: p, [], h => by simp at h
  | c :: p, s :: r, h => by
    have ih := G0_eq k p r (by simpa using h)
    unfold G0 at ih ⊢
    rw [foldl_mul_gen (fun x : E × E ↦ x.2 + x.1), one_mul] at ih ⊢
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.map_cons, List.prod_cons,
      List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]
    ring

/-! ## The stages -/

theorem tw2_eq (j : ℕ) (f : E) (b : E × Array E) (KK : ℕ)
    (hb : b.1 = UniStatement.sqn f ((KK - 1) * (2 * 2 ^ j))) :
    tw2 j b KK = (UniStatement.sqn f (KK * (2 * 2 ^ j)), b.2.set! (KK * (2 * 2 ^ j))
      (b.2.getD (KK * (2 * 2 ^ j)) 0 + UniStatement.sqn f (KK * (2 * 2 ^ j)) *
        b.2.getD (KK * (2 * 2 ^ j) + 2 ^ j) 0)) := by
  unfold tw2
  split_ifs with h
  · obtain ⟨n, rfl⟩ : ∃ n, KK = n + 1 := by
      rcases KK with _ | n
      · simp at h
      · exact ⟨n, rfl⟩
    rw [hb, frob_eq_sqn, sqn_add', Nat.add_sub_cancel,
      show n * (2 * 2 ^ j) + 2 * 2 ^ j = (n + 1) * (2 * 2 ^ j) by ring]
  · have h0 : KK = 0 := by
      by_contra hne
      exact h (Nat.mul_pos (Nat.pos_of_ne_zero hne) (by positivity))
    subst h0
    rw [hb]

/-- **A stage's loop**, after `KK` steps: the positions `k = kk·2^(j+1)`, `kk < KK`, updated. -/
theorem tw2_loop (f : List E) (j : ℕ) (g : Array E) (hg : g.size = 64) : ∀ KK, KK * (2 * 2 ^ j) ≤ 64 →
    ((List.range KK).foldl (tw2 j) (f.getD j 0, g)).2.size = 64 ∧
      ((List.range KK).foldl (tw2 j) (f.getD j 0, g)).1 = UniStatement.sqn (f.getD j 0) ((KK - 1) * (2 * 2 ^ j)) ∧
      ∀ i < 64, ((List.range KK).foldl (tw2 j) (f.getD j 0, g)).2.getD i 0 =
        if i % (2 * 2 ^ j) = 0 ∧ i < KK * (2 * 2 ^ j) then
          g.getD i 0 + UniStatement.sqn (f.getD j 0) i * g.getD (i + 2 ^ j) 0 else g.getD i 0
  | 0, _ => by
    refine ⟨hg, by simp [UniStatement.sqn], fun i _ ↦ ?_⟩
    simp
  | KK + 1, hKK => by
    have hM : 0 < 2 * 2 ^ j := by positivity
    have hjM : 2 ^ j < 2 * 2 ^ j := by omega
    have hsm : (KK + 1) * (2 * 2 ^ j) = KK * (2 * 2 ^ j) + 2 * 2 ^ j := by ring
    have hKK' : KK * (2 * 2 ^ j) + 2 * 2 ^ j ≤ 64 := by rw [hsm] at hKK; exact hKK
    obtain ⟨h1, h2, h3⟩ := tw2_loop f j g hg KK (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, tw2_eq j (f.getD j 0) _ KK h2]
    have hk : KK * (2 * 2 ^ j) < ((List.range KK).foldl (tw2 j) (f.getD j 0, g)).2.size := by
      rw [h1]; omega
    have hsk : ((List.range KK).foldl (tw2 j) (f.getD j 0, g)).2.getD (KK * (2 * 2 ^ j)) 0 =
        g.getD (KK * (2 * 2 ^ j)) 0 := by
      rw [h3 _ (by omega), ite_eq_right (fun hc ↦ lt_irrefl _ hc.2)]
    have hsk2 : ((List.range KK).foldl (tw2 j) (f.getD j 0, g)).2.getD (KK * (2 * 2 ^ j) + 2 ^ j) 0 =
        g.getD (KK * (2 * 2 ^ j) + 2 ^ j) 0 := by
      rw [h3 _ (by omega), ite_eq_right]
      intro hc
      have := hc.1
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjM] at this
      exact absurd this (Nat.two_pow_pos j).ne'
    refine ⟨by rw [FlockSound.Uni.size_set!, h1], by rw [Nat.add_sub_cancel], fun i hi ↦ ?_⟩
    rw [getD_setB _ _ hk]
    by_cases hik : i = KK * (2 * 2 ^ j)
    · rw [ite_eq_left hik, hsk, hsk2, hik, ite_eq_left ⟨Nat.mul_mod_left _ _, by rw [hsm]; omega⟩]
    · rw [ite_eq_right hik, h3 i hi]
      refine if_congr ⟨fun hc ↦ ⟨hc.1, lt_of_lt_of_le hc.2 (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩,
        fun hc ↦ ⟨hc.1, ?_⟩⟩ rfl rfl
      obtain ⟨h0, hlt⟩ := hc
      obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      have hq : q < KK + 1 := by
        rw [mul_comm (KK + 1)] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hq' : q ≠ KK := fun h ↦ hik (by rw [h, mul_comm])
      rw [mul_comm KK]
      exact (Nat.mul_lt_mul_left hM).2 (by omega)

/-- **A stage**: `G_i ← G_i + f_j^(2^i) G_(i + 2^j)` for `i ≡ 0 mod 2^(j+1)`. -/
theorem twStage_getD (f : List E) (g : Array E) (hg : g.size = 64) {j : ℕ} (hj : j < 6) :
    (twStage f g j).size = 64 ∧ ∀ i < 64, (twStage f g j).getD i 0 =
      if i % (2 * 2 ^ j) = 0 then g.getD i 0 + UniStatement.sqn (f.getD j 0) i * g.getD (i + 2 ^ j) 0
      else g.getD i 0 := by
  have hdvd : 2 * 2 ^ j ∣ 64 := by
    rw [← pow_succ']
    exact Nat.pow_dvd_pow 2 (show j + 1 ≤ 6 by omega)
  have hfull : 64 / (2 * 2 ^ j) * (2 * 2 ^ j) = 64 := Nat.div_mul_cancel hdvd
  obtain ⟨h1, -, h3⟩ := tw2_loop f j g hg (64 / (2 * 2 ^ j)) hfull.le
  refine ⟨h1, fun i hi ↦ ?_⟩
  unfold twStage
  rw [h3 i hi, hfull]
  exact if_congr (and_iff_left hi) rfl rfl

/-- `P_J(k) = Π_{i<J, bit i of k} f_i^(2^(k − k mod 2^(i+1)))`. -/
def towP (f : List E) (k J : ℕ) : E :=
  ∏ i ∈ range J, if k.testBit i then UniStatement.sqn (f.getD i 0) (k - k % 2 ^ (i + 1)) else 1

/-- Position `m` after `J` stages: `Σ_{t<2^J} P_J(m + t) G_(m+t)`. -/
def twSum (f : List E) (G : ℕ → E) (J m : ℕ) : E :=
  ∑ t ∈ range (2 ^ J), towP f (m + t) J * G (m + t)

theorem bitA {J m t : ℕ} (hm : 2 ^ (J + 1) ∣ m) (ht : t < 2 ^ J) : (m + t).testBit J = false := by
  rw [Heap.add_eq_xor_of_dvd hm (by rw [pow_succ]; omega), Nat.testBit_xor, Nat.testBit_lt_two_pow ht]
  obtain ⟨q, rfl⟩ := hm
  rw [Nat.testBit_two_pow_mul]
  simp

theorem bitB {J m t : ℕ} (hm : 2 ^ (J + 1) ∣ m) (ht : t < 2 ^ J) :
    (m + (2 ^ J + t)).testBit J = true := by
  rw [Heap.add_eq_xor_of_dvd hm (by rw [pow_succ]; omega), Nat.testBit_xor, Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow ht]
  obtain ⟨q, rfl⟩ := hm
  rw [Nat.testBit_two_pow_mul]
  simp

theorem expB {J m t : ℕ} (hm : 2 ^ (J + 1) ∣ m) (ht : t < 2 ^ J) :
    m + (2 ^ J + t) - (m + (2 ^ J + t)) % 2 ^ (J + 1) = m := by
  obtain ⟨q, rfl⟩ := hm
  rw [Nat.add_comm (2 ^ (J + 1) * q), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  omega

/-- **The stage identity**: `S_{J+1}(m) = S_J(m) + f_J^(2^m) S_J(m + 2^J)`, `m ≡ 0 mod 2^(J+1)`. -/
theorem twSum_succ (f : List E) (G : ℕ → E) (J m : ℕ) (hm : 2 ^ (J + 1) ∣ m) :
    twSum f G (J + 1) m = twSum f G J m + UniStatement.sqn (f.getD J 0) m * twSum f G J (m + 2 ^ J) := by
  unfold twSum
  have hr : range (2 ^ (J + 1)) = range (2 ^ J + 2 ^ J) := by rw [pow_succ, mul_two]
  rw [hr, Finset.sum_range_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [towP, Finset.prod_range_succ, bitA hm (Finset.mem_range.mp ht)]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    rfl
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    rw [towP, Finset.prod_range_succ, bitB hm ht', ite_eq_left rfl, expB hm ht', ← add_assoc]
    unfold towP
    ring

theorem two_pow_add_le {J m : ℕ} (hJ : J < 6) (hm : 2 ^ (J + 1) ∣ m) (hm64 : m < 64) :
    m + 2 ^ J < 64 := by
  obtain ⟨q, rfl⟩ := hm
  have h64 : 2 ^ (J + 1) * 2 ^ (5 - J) = 64 := by
    rw [← pow_add, show J + 1 + (5 - J) = 6 by omega]
    rfl
  have hq : q < 2 ^ (5 - J) := by
    rw [← h64] at hm64
    exact Nat.lt_of_mul_lt_mul_left hm64
  have h1 : 2 ^ (J + 1) * (q + 1) ≤ 2 ^ (J + 1) * 2 ^ (5 - J) := Nat.mul_le_mul_left _ hq
  rw [h64, mul_add, mul_one] at h1
  have h2 : 2 ^ (J + 1) = 2 * 2 ^ J := by rw [pow_succ']
  have h3 := Nat.two_pow_pos J
  omega

/-- **After `J` stages**, position `m ≡ 0 mod 2^J` holds `S_J(m)`. -/
theorem stages_loop (f : List E) (g0 : Array E) (hg : g0.size = 64) : ∀ J ≤ 6,
    ((List.range J).foldl (twStage f) g0).size = 64 ∧
      ∀ m < 64, m % 2 ^ J = 0 →
        ((List.range J).foldl (twStage f) g0).getD m 0 = twSum f (fun k ↦ g0.getD k 0) J m
  | 0, _ => ⟨hg, fun m _ _ ↦ by simp [twSum, towP]⟩
  | J + 1, hJ => by
    obtain ⟨h1, h2⟩ := stages_loop f g0 hg J (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨s1, s2⟩ := twStage_getD f _ h1 (show J < 6 by omega)
    refine ⟨s1, fun m hm hmod ↦ ?_⟩
    have hdvd : 2 ^ (J + 1) ∣ m := Nat.dvd_of_mod_eq_zero hmod
    have hM : 2 * 2 ^ J = 2 ^ (J + 1) := by rw [pow_succ']
    have hmJ : m % 2 ^ J = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow 2 (Nat.le_succ J)) hdvd)
    have hm2 : m + 2 ^ J < 64 := two_pow_add_le (by omega) hdvd hm
    have hm2J : (m + 2 ^ J) % 2 ^ J = 0 := by rw [Nat.add_mod_right]; exact hmJ
    rw [s2 m hm, ite_eq_left (by rw [hM]; exact hmod), h2 m hm hmJ, h2 _ hm2 hm2J,
      twSum_succ f _ J m hdvd]

/-- **`P_6(k)` is the map's coefficient** `d_k` (`coefD`). -/
theorem towP_eq_coefD (f : List E) (k : ℕ) : towP f k 6 = coefD (fun j ↦ f.getD j 0) 6 k := by
  unfold towP coefD
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [sqn_eq]
    congr 2
    have := Nat.div_add_mod k (2 ^ (i + 1))
    rw [Nat.mul_comm] at this
    omega
  · rfl

/-! ## The weight -/

/-- **The ring-switch weight in tower order**: `ringWeightE p (1 + r) map = Σ_k d_k Π_n (1 + r_n + p_n^(2^k))`. -/
theorem ringWeightE_eq (p r map : List E) (hpr : p.length = r.length) :
    ringWeightE p (r.map (1 + ·)) map =
      ∑ k ∈ range 64, (UniStatement.Flock.towerCoefficients map).getD k 0 *
        ∏ n ∈ range p.length, (1 + r.getD n 0 + UniStatement.sqn (p.getD n 0) k) := by
  rw [ringWeightE_folds, show (64 : ℕ) = 63 + 1 from rfl]
  obtain ⟨-, hg2⟩ := tw1_loop p (r.map (1 + ·)) 63
  have hsize : ((List.range (63 + 1)).foldl (tw1 (r.map (1 + ·))) (p, #[])).2.size = 64 := by
    rw [← Array.length_toList, hg2, List.length_map, List.length_range]
  have hget : ∀ k < 64, ((List.range (63 + 1)).foldl (tw1 (r.map (1 + ·))) (p, #[])).2.getD k 0 =
      G0 p (r.map (1 + ·)) k := fun k hk ↦ by
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hg2, List.getElem?_map,
      List.getElem?_range (by omega)]
    rfl
  obtain ⟨-, hst⟩ := stages_loop map _ hsize 6 le_rfl
  rw [hst 0 (by norm_num) (by simp), twSum, show (2 : ℕ) ^ 6 = 64 by norm_num]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  rw [zero_add, hget k hk', G0_eq k p r hpr, FlockSound.Uni.towerCoefficients_getD map k hk', towP_eq_coefD]

end Pi1.Ids.TowerNet

end

/-- info: 'Pi1.Ids.TowerNet.ringWeightE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.TowerNet.ringWeightE_eq
