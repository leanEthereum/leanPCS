-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins). The query positions are leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0: `Statement/LeanVmVerifier.lean`'s `sampleQueriesAux`, `eToNat`, `challengeOf`).
import Zk5FS.OpeningAltCProg

/-!
# The opening's coins of a uniform stream are uniform

The out-of-domain point's coordinates read as Keccak-256 digests (`laneE ∘ digestOf`), `λ` and the six lane
challenges as `challengeOf`, the query positions as the `depth`-bit chunks of `eToNat ∘ challengeOf`
(`sampleQueriesAux`) mod `2^(n − 5)`: every set of coins has probability its share (`prEvent_coinsOfStream`).
-/

namespace Zk5FS.OpeningAlt

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Prover
open PcsQuotient PcsQuotient.EndToEnd
open scoped ENNReal
open FProg CProg

/-! ## Independent coordinates of a uniform stream -/

theorem length_of_mem_iidS (n : ℕ) (l : List KeccakState) (hl : l ∈ support (iidS n)) : l.length = n := by
  induction n generalizing l with
  | zero => simp [iidS_zero] at hl; simp [hl]
  | succ n ih =>
    rw [iidS_succ] at hl
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hl
    obtain ⟨e, -, l', hl', rfl⟩ := hl
    simp [ih l' hl']

/-- **The coordinates of a uniform stream are independent**: an event on each is the product of their
probabilities. -/
theorem prEvent_iidS_forall : ∀ (m : ℕ) (P : ℕ → KeccakState → Prop),
    Pr{let ys ← iidS m}[∀ i < m, P i (ys.getD i default)] = ∏ i ∈ Finset.range m, Pr{let y ← uState}[P i y]
  | 0, P => by simp [iidS_zero]
  | m + 1, P => by
    classical
    rw [iidS_succ, prEvent_bind_eq_tsum, Finset.prod_range_succ', mul_comm]
    have h : ∀ y, Pr{let ys ← (do let ys ← iidS m; pure (y :: ys))}[∀ i < m + 1, P i (ys.getD i default)] =
        (if P 0 y then 1 else 0) * ∏ i ∈ Finset.range m, Pr{let y ← uState}[P (i + 1) y] := by
      intro y
      have e : (do let ys ← iidS m; pure (y :: ys)) = List.cons y <$> iidS m := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [← prEvent_iidS_forall m (fun i ↦ P (i + 1)), e, prEvent_map]
      by_cases hy : P 0 y
      · simp only [hy, ite_true, one_mul]
        refine prEvent_congr_of_support _ _ _ fun ys _ ↦ ⟨fun h i hi ↦ by simpa using h (i + 1) (by omega),
          fun h i hi ↦ ?_⟩
        rcases i with _ | i
        · simpa using hy
        · simpa using h i (by omega)
      · simp only [hy, ite_false, zero_mul]
        exact (prEvent_eq_zero_iff _ _).2 fun ys _ h ↦ hy (by simpa using h 0 (by omega))
    simp only [h, ← mul_assoc]
    rw [ENNReal.tsum_mul_right, tsum_ind]

/-! ## The coordinates' masses -/

/-- **Three lanes fixed**: `2^-192`. -/
theorem prEvent_lanes012 (a b c : UInt64) :
    Pr{let y ← uState}[y[0] = a ∧ y[1] = b ∧ y[2] = c] = pmax := by
  classical
  have h := prEvent_uState_lanes fun j : Fin 25 ↦
    if j.val = 0 then {a} else if j.val = 1 then {b} else if j.val = 2 then {c} else Finset.univ
  have hp : (∏ j : Fin 25, ((((if j.val = 0 then {a} else if j.val = 1 then {b} else if j.val = 2 then {c}
      else Finset.univ) : Finset UInt64).card : ℕ) : ℝ≥0∞)) = 2 ^ 1408 := by
    have hc : ∀ j : Fin 25, ((((if j.val = 0 then {a} else if j.val = 1 then {b} else if j.val = 2 then {c}
        else Finset.univ) : Finset UInt64).card : ℕ) : ℝ≥0∞) = if j.val < 3 then 1 else 2 ^ 64 := fun j ↦ by
      split_ifs with h0 h1 h2 h3 <;> first
        | (exfalso; omega) | (rw [Finset.card_singleton, Nat.cast_one]) | exact card_univ_u64
    simp only [hc]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have h2 : (Finset.univ.filter fun j : Fin 25 ↦ ¬ j.val < 3).card = 22 := by decide
    rw [h2, ← pow_mul]
  rw [hp, nInv_eq, show (1600 : ℕ) = 1408 + 192 by norm_num, two_pow_mul_inv, ← pmax_eq] at h
  rw [← h]
  refine prEvent_congr_of_support _ _ _ fun y _ ↦ ⟨fun ⟨h0, h1, h2⟩ j ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · split_ifs with i0 i1 i2
    · have : j = 0 := Fin.ext i0
      subst this; simpa using h0
    · have : j = 1 := Fin.ext i1
      subst this; simpa using h1
    · have : j = 2 := Fin.ext i2
      subst this; simpa using h2
    · exact Finset.mem_univ _
  · simpa using h 0
  · simpa using h 1
  · simpa using h 2

theorem challengeOf_eq_iff (y : KeccakState) (e : E) :
    challengeOf y = e ↔ y[0] = (e.limb 0).lane ∧ y[1] = (e.limb 1).lane ∧ y[2] = (e.limb 2).lane := by
  simp only [challengeOf, lane_eq' y 0 (by norm_num), lane_eq' y 1 (by norm_num), lane_eq' y 2 (by norm_num)]
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1, h2, K.ofLane_lane, K.ofLane_lane, K.ofLane_lane, ofLimbs_limb]

/-- **A challenge of a uniform state is uniform**: `2^-192` at each element. -/
theorem prEvent_challengeOf (e : E) : Pr{let y ← uState}[challengeOf y = e] = pmax := by
  rw [← prEvent_lanes012 (e.limb 0).lane (e.limb 1).lane (e.limb 2).lane]
  exact prEvent_congr_of_support _ _ _ fun y _ ↦ challengeOf_eq_iff y e

/-- **A digest's element of a uniform state is uniform**: `2^-192` at each element. -/
theorem prEvent_laneE_digestOf (e : E) : Pr{let y ← uState}[laneE (digestOf y) = e] = pmax := by
  classical
  rw [(uState_eq_mkDist).prEvent_eq, mkDist, prEvent_bind_eq_tsum, show pmax = c64 * (c64 * c64) from rfl,
    ← prEvent_eDist e,
    prEvent_eq_tsum_ite eDist]
  refine tsum_congr fun e' ↦ ?_
  rw [prEvent_bind_eq_tsum]
  simp only [prEvent_pure, laneE_digestOf_mk]
  split_ifs with h
  · simp only [mul_one]
    rw [tsum_prEvent_eq_one, mul_one]
  · simp

/-! ## The query positions -/

theorem kToNat_ofLane (w : UInt64) : Verifier.kToNat (K.ofLane w) = w.toNat := rfl

/-- The 192-bit integer of a state's challenge: its first three lanes. -/
theorem eToNat_challengeOf (y : KeccakState) :
    Verifier.eToNat (challengeOf y) = y[0].toNat + 2 ^ 64 * y[1].toNat + 2 ^ 128 * y[2].toNat := by
  simp only [Verifier.eToNat, challengeOf, limb_ofLimbs, lane_eq' y 0 (by norm_num),
    lane_eq' y 1 (by norm_num), lane_eq' y 2 (by norm_num)]
  rfl

theorem eToNat_challengeOf_lt (y : KeccakState) : Verifier.eToNat (challengeOf y) < 2 ^ 192 := by
  rw [eToNat_challengeOf]
  have := y[0].toNat_lt; have := y[1].toNat_lt; have := y[2].toNat_lt
  norm_num at *
  omega

/-- **The challenge's integer is uniform below `2^192`.** -/
theorem prEvent_eToNat (v : ℕ) (hv : v < 2 ^ 192) :
    Pr{let y ← uState}[Verifier.eToNat (challengeOf y) = v] = pmax := by
  rw [← prEvent_lanes012 (UInt64.ofNat (v % 2 ^ 64)) (UInt64.ofNat (v / 2 ^ 64 % 2 ^ 64))
    (UInt64.ofNat (v / 2 ^ 128))]
  refine prEvent_congr_of_support _ _ _ fun y _ ↦ ?_
  rw [eToNat_challengeOf]
  have l0 := y[0].toNat_lt; have l1 := y[1].toNat_lt; have l2 := y[2].toNat_lt
  have e0 : ∀ u : UInt64, ∀ k < 2 ^ 64, u = UInt64.ofNat k ↔ u.toNat = k := fun u k hk ↦ by
    constructor
    · rintro rfl; exact UInt64.toNat_ofNat_of_lt' hk
    · intro h; apply UInt64.toNat_inj.1; rw [h, UInt64.toNat_ofNat_of_lt' hk]
  have h2 : v / 2 ^ 128 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; norm_num at hv ⊢; omega
  rw [e0 _ _ (Nat.mod_lt _ (by norm_num)), e0 _ _ (Nat.mod_lt _ (by norm_num)), e0 _ _ h2]
  norm_num at *
  omega

theorem prEvent_finset_eq_sum {γ : Type} (X : ProbComp γ) (S : Finset γ) :
    Pr{let y ← X}[y ∈ S] = ∑ v ∈ S, Pr{let y ← X}[y = v] := by
  classical
  rw [prEvent_eq_tsum_ite, tsum_eq_sum (s := S) (fun v hv ↦ by simp [hv])]
  exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]

/-- **An event of the challenge's integer**: its count below `2^192`, times `2^-192`. -/
theorem prEvent_eToNat_pred (P : ℕ → Prop) [DecidablePred P] :
    Pr{let y ← uState}[P (Verifier.eToNat (challengeOf y))] = ((Finset.range (2 ^ 192)).filter P).card * pmax := by
  have h : Pr{let y ← uState}[P (Verifier.eToNat (challengeOf y))] =
      Pr{let v ← (fun y ↦ Verifier.eToNat (challengeOf y)) <$> uState}[v ∈ (Finset.range (2 ^ 192)).filter P] := by
    rw [prEvent_map]
    exact prEvent_congr_of_support _ _ _ fun y _ ↦ by
      have := eToNat_challengeOf_lt y
      simp only [Finset.mem_filter, Finset.mem_range]
      tauto
  rw [h, prEvent_finset_eq_sum, Finset.sum_congr rfl fun v hv ↦ by
    rw [prEvent_map, prEvent_eToNat v (Finset.mem_range.1 (Finset.mem_filter.1 hv).1)]]
  rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Counting chunks -/

/-- Split by the remainder and the quotient. -/
theorem card_filter_divmod (a M : ℕ) (ha : 0 < a) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ((Finset.range (a * M)).filter fun v ↦ P (v % a) ∧ Q (v / a)).card =
      ((Finset.range a).filter P).card * ((Finset.range M).filter Q).card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun v ↦ (v % a, v / a)) (fun p ↦ p.1 + a * p.2) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod] at hv ⊢
    refine ⟨⟨Nat.mod_lt _ ha, hv.2.1⟩, ⟨?_, hv.2.2⟩⟩
    rw [Nat.div_lt_iff_lt_mul ha, mul_comm]
    exact hv.1
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod] at hp ⊢
    have h1 : (p.1 + a * p.2) % a = p.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1]
    have h2 : (p.1 + a * p.2) / a = p.2 := by rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hp.1.1, zero_add]
    refine ⟨?_, by rw [h1]; exact hp.1.2, by rw [h2]; exact hp.2.2⟩
    have : p.2 + 1 ≤ M := hp.2.1
    nlinarith [hp.1.1]
  · intro v _
    exact Nat.mod_add_div v a
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hp
    ext
    · show (p.1 + a * p.2) % a = p.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1]
    · show (p.1 + a * p.2) / a = p.2
      rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hp.1.1, zero_add]

/-- A residue below `2^m` among `2^d` numbers: `2^(d − m)` of them. -/
theorem card_mod_eq {d m q : ℕ} (hm : m ≤ d) (hq : q < 2 ^ m) :
    ((Finset.range (2 ^ d)).filter fun x ↦ x % 2 ^ m = q).card = 2 ^ (d - m) := by
  classical
  have h := card_filter_divmod (2 ^ m) (2 ^ (d - m)) (by positivity) (fun x ↦ x = q) (fun _ ↦ True)
  rw [← pow_add, Nat.add_sub_cancel' hm] at h
  rw [show ((Finset.range (2 ^ d)).filter fun x ↦ x % 2 ^ m = q) =
      (Finset.range (2 ^ d)).filter fun v ↦ (fun x ↦ x = q) (v % 2 ^ m) ∧ (fun _ ↦ True) (v / 2 ^ m) by simp, h]
  simp [Finset.filter_eq', hq]

open Classical in
/-- **Chunks with prescribed residues**: among `2^(d r) M` numbers, those whose chunks `c < r` with `U c` have the
residue `q c` mod `2^m`: `Π_c (U c ? 2^(d − m) : 2^d) · M`, whatever the residues. -/
theorem card_chunks (d m : ℕ) (hm : m ≤ d) : ∀ (r M : ℕ) (U : ℕ → Prop) (q : ℕ → ℕ), (∀ c, q c < 2 ^ m) →
    ((Finset.range (2 ^ (d * r) * M)).filter fun v ↦ ∀ c < r, U c → v / 2 ^ (c * d) % 2 ^ m = q c).card =
      (∏ c ∈ Finset.range r, if U c then 2 ^ (d - m) else 2 ^ d) * M := by
  intro r
  induction r with
  | zero =>
    intro M U q _
    simp
  | succ r ih =>
    intro M U q hq
    rw [show 2 ^ (d * (r + 1)) * M = 2 ^ d * (2 ^ (d * r) * M) by ring]
    have hc : ((Finset.range (2 ^ d * (2 ^ (d * r) * M))).filter fun v ↦
        ∀ c < r + 1, U c → v / 2 ^ (c * d) % 2 ^ m = q c) =
        (Finset.range (2 ^ d * (2 ^ (d * r) * M))).filter fun v ↦
          (fun x ↦ U 0 → x % 2 ^ m = q 0) (v % 2 ^ d) ∧
          (fun y ↦ ∀ c < r, U (c + 1) → y / 2 ^ (c * d) % 2 ^ m = q (c + 1)) (v / 2 ^ d) := by
      refine Finset.filter_congr fun v _ ↦ ?_
      have hdiv : ∀ c, v / 2 ^ ((c + 1) * d) = v / 2 ^ d / 2 ^ (c * d) := fun c ↦ by
        rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; ring
      have hmod : v % 2 ^ d % 2 ^ m = v % 2 ^ m := Nat.mod_mod_of_dvd v (pow_dvd_pow 2 hm)
      simp only [hmod]
      constructor
      · intro h
        refine ⟨fun h0 ↦ by simpa using h 0 (by omega) h0, fun c hc hu ↦ ?_⟩
        rw [← hdiv]; exact h (c + 1) (by omega) hu
      · rintro ⟨h0, h1⟩ c hc hu
        rcases c with _ | c
        · simpa using h0 hu
        · rw [hdiv]; exact h1 c (by omega) hu
    have key := card_filter_divmod (2 ^ d) (2 ^ (d * r) * M) (by positivity) (fun x ↦ U 0 → x % 2 ^ m = q 0)
      (fun y ↦ ∀ c < r, U (c + 1) → y / 2 ^ (c * d) % 2 ^ m = q (c + 1))
    rw [hc]
    refine (Eq.trans (by convert key) ?_)
    rw [ih M (fun c ↦ U (c + 1)) (fun c ↦ q (c + 1)) (fun c ↦ hq _), Finset.prod_range_succ']
    have h0 : ((Finset.range (2 ^ d)).filter fun x ↦ U 0 → x % 2 ^ m = q 0).card =
        if U 0 then 2 ^ (d - m) else 2 ^ d := by
      by_cases hu : U 0
      · simp only [hu, true_imp_iff, ite_true]
        exact card_mod_eq hm (hq 0)
      · simp [hu]
    rw [h0]
    ring

/-! ## The coins of a stream -/

/-- Chunk `c` of `depth` bits of `v` (`sampleQueriesAux`). -/
def chunk (depth c v : ℕ) : ℕ := (v >>> (c * depth)) % 2 ^ depth

/-- **The opening's coins read off a stream of states**: the out-of-domain point's `n` coordinates as digests'
elements, `λ`, the six lane challenges, then the query positions, `192 / depth` chunks a challenge, mod `2^(n − 5)`. -/
def coinsOfStream (n nq depth : ℕ) (ys : List KeccakState) : V5zCore.OpenCoins n 1 nq where
  z _ j := laneE (digestOf (ys.getD j default))
  lam := challengeOf (ys.getD n default)
  α i := challengeOf (ys.getD (n + 1 + i) default)
  Q j := ⟨chunk depth (j % (192 / depth)) (Verifier.eToNat (challengeOf (ys.getD (n + 7 + j / (192 / depth))
    default))) % 2 ^ (n - 5), Nat.mod_lt _ (by positivity)⟩

/-- What the `i`-th state of the stream must be for the coins `c`. -/
def coinPred (n nq depth : ℕ) (c : V5zCore.OpenCoins n 1 nq) (i : ℕ) (y : KeccakState) : Prop :=
  if h : i < n then laneE (digestOf y) = c.z 0 ⟨i, h⟩
  else if i = n then challengeOf y = c.lam
  else if h' : i < n + 7 then challengeOf y = c.α ⟨i - n - 1, by omega⟩
  else ∀ cc < 192 / depth, ∀ h : (i - n - 7) * (192 / depth) + cc < nq,
    chunk depth cc (Verifier.eToNat (challengeOf y)) % 2 ^ (n - 5) = (c.Q ⟨_, h⟩).val

theorem divmod_aux {b per cc : ℕ} (h : cc < per) : (b * per + cc) / per = b ∧ (b * per + cc) % per = cc :=
  (Nat.div_mod_unique (by omega)).2 ⟨by ring, h⟩

theorem coinsOfStream_eq_iff (n nq depth k : ℕ) (hper : 0 < 192 / depth) (hk : nq ≤ k * (192 / depth))
    (ys : List KeccakState) (c : V5zCore.OpenCoins n 1 nq) :
    coinsOfStream n nq depth ys = c ↔ ∀ i < n + 7 + k, coinPred n nq depth c i (ys.getD i default) := by
  set per := 192 / depth with hper_def
  constructor
  · rintro rfl i hi
    unfold coinPred
    split_ifs with h1 h2 h3
    · rfl
    · subst h2; rfl
    · show challengeOf (ys.getD i default) = challengeOf (ys.getD (n + 1 + (i - n - 1)) default)
      rw [show n + 1 + (i - n - 1) = i by omega]
    · intro cc hcc h
      obtain ⟨hd, hm⟩ := divmod_aux (b := i - n - 7) hcc
      show _ = chunk depth (((i - n - 7) * per + cc) % per) _ % _
      rw [hm, hd, show n + 7 + (i - n - 7) = i by omega]
  · intro h
    obtain ⟨z, lam, α, Q⟩ := c
    simp only [coinsOfStream, V5zCore.OpenCoins.mk.injEq]
    refine ⟨funext fun o ↦ funext fun j ↦ ?_, ?_, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · have := h j.val (by omega)
      simp only [coinPred, j.isLt, dite_true] at this
      rw [Fin.fin_one_eq_zero o]; exact this
    · have := h n (by omega)
      simpa [coinPred] using this
    · have := h (n + 1 + i.val) (by omega)
      simp only [coinPred, show ¬ n + 1 + i.val < n by omega, show n + 1 + i.val ≠ n by omega,
        show n + 1 + i.val < n + 7 by omega, dite_false, ite_false, dite_true] at this
      rw [this]; congr 1; ext; simp; omega
    · obtain ⟨b, hb_def⟩ : ∃ b, b = j.val / per := ⟨_, rfl⟩
      have hb : b < k := by
        rw [hb_def, Nat.div_lt_iff_lt_mul hper]; exact lt_of_lt_of_le j.isLt hk
      have := h (n + 7 + b) (by omega)
      simp only [coinPred, show ¬ n + 7 + b < n by omega, show n + 7 + b ≠ n by omega,
        show ¬ n + 7 + b < n + 7 by omega, dite_false, ite_false,
        show n + 7 + b - n - 7 = b by omega] at this
      have hj : b * per + j.val % per = j.val := by rw [hb_def, mul_comm]; exact Nat.div_add_mod _ _
      have := this (j.val % per) (Nat.mod_lt _ hper) (by rw [hj]; exact j.isLt)
      ext
      simp only
      rw [← hb_def, this]
      congr 2
      ext; exact hj

/-! ## The coins of a uniform stream are uniform -/

/-- The count of a challenge's integers giving its positions (independent of the positions). -/
def chalCount (n nq depth b : ℕ) : ℕ :=
  (∏ cc ∈ Finset.range (192 / depth), if b * (192 / depth) + cc < nq then 2 ^ (depth - (n - 5)) else 2 ^ depth) *
    2 ^ (192 - depth * (192 / depth))

/-- The mass of the `i`-th coordinate's condition (independent of the coins). -/
noncomputable def coinMass (n nq depth i : ℕ) : ℝ≥0∞ :=
  if i < n + 7 then pmax else (chalCount n nq depth (i - n - 7) : ℝ≥0∞) * pmax

theorem chunk_mod {depth m : ℕ} (hm : m ≤ depth) (cc v : ℕ) :
    chunk depth cc v % 2 ^ m = v / 2 ^ (cc * depth) % 2 ^ m := by
  rw [chunk, Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hm)]

open Classical in
theorem prEvent_coinPred (n nq depth : ℕ) (hd : n - 5 ≤ depth) (c : V5zCore.OpenCoins n 1 nq) (i : ℕ) :
    Pr{let y ← uState}[coinPred n nq depth c i y] = coinMass n nq depth i := by
  by_cases h1 : i < n
  · have hP : ∀ y, coinPred n nq depth c i y ↔ laneE (digestOf y) = c.z 0 ⟨i, h1⟩ := fun y ↦ by
      unfold coinPred; rw [dite_eq_left h1]
    rw [prEvent_congr _ _ _ hP, prEvent_laneE_digestOf]
    unfold coinMass; rw [ite_eq_left (by omega)]
  by_cases h2 : i = n
  · have hP : ∀ y, coinPred n nq depth c i y ↔ challengeOf y = c.lam := fun y ↦ by
      unfold coinPred; rw [dite_eq_right h1, ite_eq_left h2]
    rw [prEvent_congr _ _ _ hP, prEvent_challengeOf]
    unfold coinMass; rw [ite_eq_left (by omega)]
  by_cases h3 : i < n + 7
  · have hP : ∀ y, coinPred n nq depth c i y ↔ challengeOf y = c.α ⟨i - n - 1, by omega⟩ := fun y ↦ by
      unfold coinPred; rw [dite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
    rw [prEvent_congr _ _ _ hP, prEvent_challengeOf]
    unfold coinMass; rw [ite_eq_left h3]
  have hM : coinMass n nq depth i = (chalCount n nq depth (i - n - 7) : ℝ≥0∞) * pmax := by
    unfold coinMass; rw [ite_eq_right h3]
  rw [hM]
  have hP : ∀ y, coinPred n nq depth c i y ↔ ∀ cc < 192 / depth, ∀ h : (i - n - 7) * (192 / depth) + cc < nq,
      chunk depth cc (Verifier.eToNat (challengeOf y)) % 2 ^ (n - 5) = (c.Q ⟨_, h⟩).val := fun y ↦ by
    unfold coinPred; rw [dite_eq_right h1, ite_eq_right h2, dite_eq_right h3]
  rw [prEvent_congr _ _ _ hP]
  set b := i - n - 7
  set per := 192 / depth
  let q : ℕ → ℕ := fun cc ↦ if h : b * per + cc < nq then (c.Q ⟨_, h⟩).val else 0
  have hq : ∀ cc, q cc < 2 ^ (n - 5) := fun cc ↦ by
    simp only [q]; split_ifs
    · exact (c.Q _).isLt
    · positivity
  rw [show Pr{let y ← uState}[∀ cc < per, ∀ h : b * per + cc < nq,
      chunk depth cc (Verifier.eToNat (challengeOf y)) % 2 ^ (n - 5) = (c.Q ⟨_, h⟩).val] =
      Pr{let y ← uState}[(fun v ↦ ∀ cc < per, b * per + cc < nq → v / 2 ^ (cc * depth) % 2 ^ (n - 5) = q cc)
        (Verifier.eToNat (challengeOf y))] from
    prEvent_congr_of_support _ _ _ fun y _ ↦ by
      simp only [chunk_mod hd, q]
      constructor
      · intro h cc hcc hlt; rw [h cc hcc hlt, dite_eq_left hlt]
      · intro h cc hcc hlt; rw [h cc hcc hlt, dite_eq_left hlt]]
  rw [prEvent_eToNat_pred (fun v ↦ ∀ cc < per, b * per + cc < nq → v / 2 ^ (cc * depth) % 2 ^ (n - 5) = q cc)]
  have hle : depth * per ≤ 192 := Nat.mul_div_le 192 depth
  have hcount : ((Finset.range (2 ^ 192)).filter
      (fun v ↦ ∀ cc < per, b * per + cc < nq → v / 2 ^ (cc * depth) % 2 ^ (n - 5) = q cc)).card =
      chalCount n nq depth b := by
    have h := card_chunks depth (n - 5) hd per (2 ^ (192 - depth * per)) (fun cc ↦ b * per + cc < nq) q hq
    rw [← pow_add, Nat.add_sub_cancel' hle] at h
    unfold chalCount
    convert h using 3 with x _
    split_ifs <;> rfl
  rw [hcount]

/-- **Every coins have the same probability** under a uniform stream. -/
theorem prEvent_coinsOfStream_eq (n nq depth k : ℕ) (hd : n - 5 ≤ depth) (hper : 0 < 192 / depth)
    (hk : nq ≤ k * (192 / depth)) (c : V5zCore.OpenCoins n 1 nq) :
    Pr{let ys ← iidS (n + 7 + k)}[coinsOfStream n nq depth ys = c] =
      ∏ i ∈ Finset.range (n + 7 + k), coinMass n nq depth i := by
  rw [← Finset.prod_congr rfl fun i _ ↦ prEvent_coinPred n nq depth hd c i, ← prEvent_iidS_forall]
  exact prEvent_congr_of_support _ _ _ fun ys _ ↦ coinsOfStream_eq_iff n nq depth k hper hk ys c

/-- **The opening's coins read off a uniform stream are uniform**: every set of coins has its share. -/
theorem prEvent_coinsOfStream (n nq depth k : ℕ) (hd : n - 5 ≤ depth) (hper : 0 < 192 / depth)
    (hk : nq ≤ k * (192 / depth)) (B : V5zCore.OpenCoins n 1 nq → Prop) [DecidablePred B] :
    Pr{let ys ← iidS (n + 7 + k)}[B (coinsOfStream n nq depth ys)] =
      (Finset.univ.filter B).card / Fintype.card (V5zCore.OpenCoins n 1 nq) := by
  set W := ∏ i ∈ Finset.range (n + 7 + k), coinMass n nq depth i
  have hpt : ∀ c, Pr{let x ← coinsOfStream n nq depth <$> iidS (n + 7 + k)}[x = c] = W := fun c ↦ by
    rw [prEvent_map]; exact prEvent_coinsOfStream_eq n nq depth k hd hper hk c
  have h1 : (Fintype.card (V5zCore.OpenCoins n 1 nq) : ℝ≥0∞) * W = 1 := by
    rw [← tsum_prEvent_eq_one (coinsOfStream n nq depth <$> iidS (n + 7 + k)), tsum_fintype]
    simp only [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : W = (Fintype.card (V5zCore.OpenCoins n 1 nq) : ℝ≥0∞)⁻¹ :=
    (ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1))
  rw [← prEvent_map (iidS (n + 7 + k)) (coinsOfStream n nq depth) B, prEvent_eq_tsum_ite, tsum_fintype]
  simp only [hpt]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hW, div_eq_mul_inv]

end Zk5FS.OpeningAlt

/-- info: 'Zk5FS.OpeningAlt.prEvent_coinsOfStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zk5FS.OpeningAlt.prEvent_coinsOfStream

/-- info: 'Zk5FS.OpeningAlt.streamC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zk5FS.OpeningAlt.streamC
