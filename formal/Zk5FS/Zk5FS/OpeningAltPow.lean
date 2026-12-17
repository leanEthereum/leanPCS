-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the proof-of-work search). The search is leanerVM
-- `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/Prover/Run.lean`'s `searchM`, `findNonceM`, `powStepM`; the
-- sponge `Statement/LeanVmVerifier.lean`'s `duplexInput`, `powOk`).
import Zk5FS.Openings

/-!
# The proof-of-work search with tracked queries

WHIR's prover grinds before it squeezes the query positions (`findNonceM`, `queryGrindingBits = 17` bits): it tries
the nonces `0, 1, …`, each absorbed into the same sponge and squeezed (`powStepM`: one permutation call, the sponge's
queue being short), until the squeezed challenge's first limb has `bits` low zero bits; then it recomputes the
accepted step (a replay) and continues from its state.

* **Uniform states, lane by lane** (`prEvent_uState_lanes`): a uniform state's lanes are independent uniform words.
  So the accepted trial's capacity (lanes `16 … 24`, all the next squeeze's input carries) is uniform given the
  test, which reads lane `0` only (`prEvent_ok_cap`), and a trial passes with probability `2^-bits` (`prEvent_ok`).
* **The search with tracked queries** (`searchF`): each trial a tracked query, its continuation on success fed the
  trial's answer; **`interpR_searchF`**: run for real, it is `searchM` followed by the replayed `powStepM` and the
  continuation.
* **Its cost** (`badB_searchF`, `badB_searchF_chain`): the trials' inputs carry the previous answer's capacity and
  distinct nonces, so after a tracked answer `y₀` the expected cost of the whole search is at most
  `2^bits · ((|s| + 1) 2^-576 + L 2^-1600)` (the expected number of trials is at most `2^bits`, each fresh but for a
  capacity collision), plus the continuation's, the variable number of trials notwithstanding.
-/

namespace Zk5FS.OpeningAlt

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Prover
open PcsQuotient PcsQuotient.EndToEnd
open scoped ENNReal
open FProg

variable {A α β : Type}

set_option linter.constructorNameAsVariable false

theorem lane_eq' (s : KeccakState) (i : ℕ) (hi : i < 25) : Keccak.lane s i = s[i] := by
  simp [Keccak.lane, Array.getD, hi]

/-- `2^a · 2^-(a+b) = 2^-b`. -/
theorem two_pow_mul_inv (a b : ℕ) : (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ (a + b))⁻¹ = ((2 : ℝ≥0∞) ^ b)⁻¹ := by
  rw [pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
    one_mul]

/-! ## Uniform states, lane by lane -/

theorem card_filter_lanes (T : Fin 25 → Finset UInt64) :
    (Finset.univ.filter fun y : KeccakState ↦ ∀ j : Fin 25, y[j] ∈ T j).card = ∏ j, (T j).card := by
  classical
  rw [← Fintype.card_piFinset T]
  refine Finset.card_bij' (fun y _ ↦ vecEquiv 25 y) (fun f _ ↦ (vecEquiv 25).symm f) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simpa [Fintype.mem_piFinset, vecEquiv] using hy
  · intro f hf
    simp only [Fintype.mem_piFinset] at hf
    simpa [vecEquiv] using hf
  · intro y _; exact (vecEquiv 25).left_inv y
  · intro f _; exact (vecEquiv 25).right_inv f

/-- **A uniform state's lanes are independent uniform words.** -/
theorem prEvent_uState_lanes (T : Fin 25 → Finset UInt64) :
    Pr{let y ← uState}[∀ j : Fin 25, y[j] ∈ T j] = (∏ j, ((T j).card : ℝ≥0∞)) * nInv := by
  classical
  rw [prEvent_eq_tsum_ite, tsum_fintype]
  simp_rw [prEvent_uState]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, card_filter_lanes]
  push_cast
  rfl

theorem card_univ_u64 : (((Finset.univ : Finset UInt64).card : ℕ) : ℝ≥0∞) = 2 ^ 64 := by
  rw [Finset.card_univ, card_uint64, Nat.cast_pow, Nat.cast_ofNat]

/-- The lane sets of an event on lanes `0` and `16 … 24`. -/
def capSets (T0 : Finset UInt64) (g : KeccakState) (j : Fin 25) : Finset UInt64 :=
  if j.val = 0 then T0 else if 16 ≤ j.val then {g[j]} else Finset.univ

/-- The capacity's mass: `2^-576`. -/
noncomputable def pcap : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 576)⁻¹

theorem prod_capSets (T0 : Finset UInt64) (g : KeccakState) :
    (∏ j, ((capSets T0 g j).card : ℝ≥0∞)) * nInv = (T0.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ * pcap := by
  have h : (∏ j, ((capSets T0 g j).card : ℝ≥0∞)) = (T0.card : ℝ≥0∞) * 2 ^ 960 := by
    have hc : ∀ j : Fin 25, ((capSets T0 g j).card : ℝ≥0∞) =
        if j.val = 0 then (T0.card : ℝ≥0∞) else if 16 ≤ j.val then 1 else 2 ^ 64 := fun j ↦ by
      unfold capSets
      split_ifs
      · rfl
      · rw [Finset.card_singleton, Nat.cast_one]
      · exact card_univ_u64
    simp only [hc]
    rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow,
      Finset.prod_const]
    have h1 : (Finset.univ.filter fun j : Fin 25 ↦ j.val = 0).card = 1 := by decide
    have h2 : ((Finset.univ.filter fun j : Fin 25 ↦ ¬ j.val = 0).filter fun j ↦ ¬ 16 ≤ j.val).card = 15 := by
      decide
    rw [h1, h2, pow_one, one_mul, ← pow_mul]
  rw [h, nInv_eq, pcap, show (1600 : ℕ) = 960 + (64 + 576) by norm_num, mul_assoc, two_pow_mul_inv, pow_add,
    ENNReal.mul_inv (by simp) (by simp), mul_assoc]

/-- **Lane `0` in a set, the capacity fixed**: `|T0| 2^-64 · 2^-576`. -/
theorem prEvent_lane0_cap (T0 : Finset UInt64) (g : KeccakState) :
    Pr{let y ← uState}[y[0] ∈ T0 ∧ ∀ j : Fin 25, 16 ≤ j.val → y[j] = g[j]] =
      (T0.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ * pcap := by
  rw [← prod_capSets, ← prEvent_uState_lanes]
  refine prEvent_congr_of_support _ _ _ fun y _ ↦ ?_
  constructor
  · rintro ⟨h0, hc⟩ j
    unfold capSets
    split_ifs with h1 h2
    · have : j = 0 := Fin.ext h1
      subst this; exact h0
    · exact Finset.mem_singleton.2 (hc j h2)
    · exact Finset.mem_univ _
  · intro h
    refine ⟨by simpa [capSets] using h 0, fun j hj ↦ ?_⟩
    have := h j
    simp only [capSets, show j.val ≠ 0 by omega, ite_false, hj, ite_true, Finset.mem_singleton] at this
    exact this

/-- **The capacity's mass**: a uniform state has a given capacity with probability `2^-576`. -/
theorem prEvent_cap (g : KeccakState) :
    Pr{let y ← uState}[∀ j : Fin 25, 16 ≤ j.val → y[j] = g[j]] = pcap := by
  have h := prEvent_lane0_cap Finset.univ g
  rw [card_univ_u64, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul] at h
  rw [← h]
  refine prEvent_congr_of_support _ _ _ fun y _ ↦ ?_
  simp

/-! ## The proof-of-work test -/

/-- The multiples of `2^b` below `2^64`, as words. -/
def lowZero (b : ℕ) : Finset UInt64 := Finset.univ.filter fun u ↦ u.toNat % 2 ^ b = 0

theorem card_lowZero {b : ℕ} (hb : b ≤ 64) : (lowZero b).card = 2 ^ (64 - b) := by
  have himg : lowZero b = (Finset.range (2 ^ (64 - b))).image fun k ↦ UInt64.ofNat (k * 2 ^ b) := by
    ext u
    simp only [lowZero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hu
      refine ⟨u.toNat / 2 ^ b, ?_, ?_⟩
      · have h1 := u.toNat_lt
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hb]
        exact h1
      · rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hu)]
        exact UInt64.ofNat_toNat
    · rintro ⟨k, hk, rfl⟩
      have hlt : k * 2 ^ b < 2 ^ 64 := by
        calc k * 2 ^ b < 2 ^ (64 - b) * 2 ^ b := Nat.mul_lt_mul_of_pos_right hk (by positivity)
          _ = 2 ^ 64 := by rw [← pow_add, Nat.sub_add_cancel hb]
      rw [UInt64.toNat_ofNat_of_lt' hlt]
      simp
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro k hk k' hk' h
  simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
  have hlt : ∀ m, m < 2 ^ (64 - b) → m * 2 ^ b < 2 ^ 64 := fun m hm ↦
    calc m * 2 ^ b < 2 ^ (64 - b) * 2 ^ b := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 64 := by rw [← pow_add, Nat.sub_add_cancel hb]
  have := congrArg UInt64.toNat h
  simp only at this
  rw [UInt64.toNat_ofNat_of_lt' (hlt k hk), UInt64.toNat_ofNat_of_lt' (hlt k' hk')] at this
  exact Nat.eq_of_mul_eq_mul_right (by positivity) this

/-- The test reads lane `0`: `powOk` at `bits ≠ 0` is lane `0`'s low `bits` bits zero. -/
theorem powOk_iff {bits : ℕ} (hb : bits ≠ 0) (nonce : E) (y : KeccakState) :
    powOk bits nonce (challengeOf y) = true ↔ y[0] ∈ lowZero bits := by
  simp only [powOk, hb, ite_false, decide_eq_true_eq, lowZero, Finset.mem_filter, Finset.mem_univ, true_and,
    challengeOf, limb_ofLimbs, Matrix.cons_val_zero, K.lane_ofLane, lane_eq' y 0 (by norm_num)]

/-- The pass probability `2^-bits`. -/
noncomputable def qOk (bits : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ bits)⁻¹

theorem lowZero_mass {b : ℕ} (hb : b ≤ 64) :
    ((lowZero b).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ = qOk b := by
  rw [card_lowZero hb, qOk]
  push_cast
  rw [show (2 : ℝ≥0∞) ^ 64 = 2 ^ (64 - b) * 2 ^ b by rw [← pow_add, Nat.sub_add_cancel hb],
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- **Lane `0` in a set**: `|T0| 2^-64`. -/
theorem prEvent_lane0 (T0 : Finset UInt64) :
    Pr{let y ← uState}[y[0] ∈ T0] = (T0.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
  classical
  have h := prEvent_uState_lanes fun j ↦ if j.val = 0 then T0 else Finset.univ
  have hp : (∏ j : Fin 25, (((if j.val = 0 then T0 else Finset.univ) : Finset UInt64).card : ℝ≥0∞)) =
      (T0.card : ℝ≥0∞) * 2 ^ 1536 := by
    have hc : ∀ j : Fin 25, (((if j.val = 0 then T0 else Finset.univ) : Finset UInt64).card : ℝ≥0∞) =
        if j.val = 0 then (T0.card : ℝ≥0∞) else 2 ^ 64 := fun j ↦ by
      split_ifs
      · rfl
      · exact card_univ_u64
    simp only [hc]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter fun j : Fin 25 ↦ j.val = 0).card = 1 := by decide
    have h2 : (Finset.univ.filter fun j : Fin 25 ↦ ¬ j.val = 0).card = 24 := by decide
    rw [h1, h2, pow_one, ← pow_mul]
  rw [hp, nInv_eq, show (1600 : ℕ) = 1536 + 64 by norm_num, mul_assoc, two_pow_mul_inv] at h
  rw [← h]
  exact prEvent_congr_of_support _ _ _ fun y _ ↦ ⟨fun h0 j ↦ by
      split_ifs with hj
      · have : j = 0 := Fin.ext hj
        subst this; exact h0
      · exact Finset.mem_univ _, fun h ↦ by simpa using h 0⟩

/-- **A trial passes with probability `2^-bits`.** -/
theorem prEvent_ok {bits : ℕ} (hb : bits ≠ 0) (hb' : bits ≤ 64) (nonce : E) :
    Pr{let y ← uState}[powOk bits nonce (challengeOf y) = true] = qOk bits := by
  rw [← lowZero_mass hb', ← prEvent_lane0]
  exact prEvent_congr_of_support _ _ _ fun y _ ↦ powOk_iff hb nonce y

/-- **A trial passes and its capacity is given**: `2^-bits · 2^-576`. -/
theorem prEvent_ok_cap {bits : ℕ} (hb : bits ≠ 0) (hb' : bits ≤ 64) (nonce : E) (g : KeccakState) :
    Pr{let y ← uState}[powOk bits nonce (challengeOf y) = true ∧ ∀ j : Fin 25, 16 ≤ j.val → y[j] = g[j]] =
      qOk bits * pcap := by
  rw [← lowZero_mass hb', ← prEvent_lane0_cap]
  exact prEvent_congr_of_support _ _ _ fun y _ ↦ by rw [powOk_iff hb]

/-! ## The search -/

/-- **The input of the trial of nonce `n`**: the nonce appended to the sponge's queue, the sponge's capacity. -/
def trialIn (sp : Sponge) (n : ℕ) : KeccakState :=
  duplexInput { sp with pending := sp.pending ++ [(LeanVM.Prover.nonceOf n, dsPowNonce)] }

/-- A trial is one permutation call when the queue is not full. -/
theorem powStepM_eq {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState) (sp : Sponge)
    (h : sp.pending.length ≠ rateScalars) (n : ℕ) :
    powStepM F sp (LeanVM.Prover.nonceOf n) = (fun st ↦ (challengeOf st, (⟨st, []⟩ : Sponge))) <$> F (trialIn sp n) := by
  simp [powStepM, Compile.absorb, Compile.squeeze, Compile.duplex, h, trialIn]

/-- **The search with tracked queries**: each trial a tracked query; on success the continuation `Ks` gets the
nonce and the trial's answer, when the nonces run out `Kn`. -/
def searchF (bits : ℕ) (sp : Sponge) (Kn : FProg A α) (Ks : E → KeccakState → FProg A α) : ℕ → ℕ → FProg A α
  | _, 0 => Kn
  | n, c + 1 => .q (trialIn sp n) fun y ↦
      if powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then Ks (LeanVM.Prover.nonceOf n) y
      else searchF bits sp Kn Ks (n + 1) c

theorem interpR_step_ret {γ : Type} (m : StateT (Edges × A) ProbComp γ) :
    interpR (FProg.step (A := A) m FProg.ret) = m := by
  simp [FProg.interpWith]

/-- **The search run for real** is `searchM`, then (on success) the accepted step replayed and the continuation. -/
theorem interpR_searchF (bits : ℕ) (sp : Sponge) (h : sp.pending.length ≠ rateScalars)
    (kn : StateT (Edges × A) ProbComp β) (ks : E → Sponge → StateT (Edges × A) ProbComp β) :
    ∀ (c n : ℕ) (s : Edges × A),
      (searchM edgePerm bits sp n c >>= fun o ↦ match o with
        | none => kn
        | some nn => powStepM edgePerm sp nn >>= fun r ↦ ks nn r.2).run s =
      (interpR (searchF bits sp (.step kn .ret) (fun nn y ↦ .step (ks nn ⟨y, []⟩) .ret) n c)).run s := by
  intro c
  induction c with
  | zero =>
    intro n s
    simp only [searchM, pure_bind, searchF, interpR_step_ret]
  | succ c ih =>
    intro n s
    simp only [searchM, powStepM_eq _ sp h, searchF, FProg.interpWith, bind_map_left]
    simp only [StateT.run_bind, LawfulMonad.bind_assoc]
    refine bind_congr_of_forall_mem_support _ fun p hp ↦ ?_
    by_cases hok : powOk bits (LeanVM.Prover.nonceOf n) (challengeOf p.1) = true
    · have hl := (forwardLookup_of_mem_edgePerm hp).1
      simp only [hok, ite_true, StateT.run_pure, pure_bind, powStepM_eq _ sp h, bind_map_left,
        StateT.run_bind, edgePerm_run, lazy_run_some hl, interpR_step_ret]
    · simp only [hok, Bool.false_eq_true, ite_false]
      exact ih (n + 1) p.2

/-! ## The search's cost -/

/-- The trials' costs weighted by the chance to reach them: `Σ_{i<c} r^i f(n + i)`. -/
noncomputable def geomSum (r : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (n c : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range c, r ^ i * f (n + i)

theorem geomSum_succ (r : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (n c : ℕ) :
    geomSum r f n (c + 1) = f n + r * geomSum r f (n + 1) c := by
  unfold geomSum
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ, show n + (i + 1) = n + 1 + i by omega]
    ring

theorem inDom_append (ts E : Edges) (a : A) (x : KeccakState) :
    inDom (ts ++ E, a) x ↔ (∃ e ∈ ts, e.1 = x) ∨ inDom (E, a) x := by
  induction ts with
  | nil => simp
  | cons e ts ih =>
    rcases e with ⟨u, v⟩
    rw [List.cons_append, inDom_cons, ih]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_assoc.symm

theorem prEvent_not_ok {bits : ℕ} (hb : bits ≠ 0) (hb' : bits ≤ 64) (nonce : E) :
    Pr{let y ← uState}[¬ powOk bits nonce (challengeOf y) = true] = 1 - qOk bits := by
  rw [← prEvent_ok hb hb' nonce]
  exact prEvent_not_eq_one_sub _ _

open Classical in
/-- **The search's cost**, at a sponge `sp`, from a state of trial edges `ts` (each a trial before `n`) over `s0`:
the trials' costs (`[the input is among s0's] + L/N`), each weighted by the chance to reach it, plus the
continuations'. -/
theorem badB_searchF {bits : ℕ} (hb : bits ≠ 0) (hb' : bits ≤ 64) (sp : Sponge) (N L : ℕ)
    (hdist : ∀ j j', j < N → j' < N → trialIn sp j = trialIn sp j' → j = j')
    (Kn : FProg A α) (Ks : E → KeccakState → FProg A α) (B : ℝ≥0∞)
    (hKn : ∀ s', badB Kn s' ≤ B)
    (hKs : ∀ j (s' : Edges × A), s'.1.length ≤ L →
      ∑' y, Pr{let z ← uState}[z = y] * (if powOk bits (LeanVM.Prover.nonceOf j) (challengeOf y) = true then
        badB (Ks (LeanVM.Prover.nonceOf j) y) ((trialIn sp j, y) :: s'.1, s'.2) else 0) ≤ qOk bits * B) :
    ∀ (c n : ℕ) (ts : Edges) (s0 : Edges × A), (∀ e ∈ ts, ∃ j, j < n ∧ e.1 = trialIn sp j) → n + c ≤ N →
      ts.length + s0.1.length + c ≤ L →
      badB (searchF bits sp Kn Ks n c) (ts ++ s0.1, s0.2) ≤
        geomSum (1 - qOk bits) (fun j ↦ (if inDom s0 (trialIn sp j) then 1 else 0) + L * nInv) n c + B := by
  classical
  intro c
  induction c with
  | zero =>
    intro n ts s0 _ _ _
    simp only [searchF, geomSum, Finset.range_zero, Finset.sum_empty, zero_add]
    exact hKn _
  | succ c ih =>
    intro n ts s0 hts hN hL
    have hq1 : qOk bits ≤ 1 := ENNReal.inv_le_one.2 (one_le_pow₀ (by norm_num))
    simp only [searchF]
    rw [badB_q, geomSum_succ]
    -- the trial's own cost
    have hεq : εq (ts ++ s0.1, s0.2) (trialIn sp n) ≤
        (if inDom s0 (trialIn sp n) then 1 else 0) + L * nInv := by
      refine (εq_le _ _).trans (add_le_add ?_ ?_)
      · by_cases h : inDom (ts ++ s0.1, s0.2) (trialIn sp n)
        · rcases (inDom_append ts s0.1 s0.2 _).1 h with ⟨e, he, hx⟩ | h'
          · obtain ⟨j, hj, hje⟩ := hts e he
            exact absurd (hdist j n (by omega) (by omega) (hje.symm.trans hx)) (by omega)
          · rw [ite_eq_left h, ite_eq_left (by simpa using h')]
        · rw [ite_eq_right h]; exact zero_le
      · gcongr
        simp only [List.length_append]
        exact_mod_cast (by omega : ts.length + s0.1.length ≤ L)
    -- the continuations
    set S' := geomSum (1 - qOk bits) (fun j ↦ (if inDom s0 (trialIn sp j) then 1 else 0) + L * nInv) (n + 1) c
    have hsplit : ∀ y, badB (if powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then Ks (LeanVM.Prover.nonceOf n) y
          else searchF bits sp Kn Ks (n + 1) c) ((trialIn sp n, y) :: (ts ++ s0.1), s0.2) ≤
        (if powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then
          badB (Ks (LeanVM.Prover.nonceOf n) y) ((trialIn sp n, y) :: (ts ++ s0.1), s0.2) else 0) +
        (if powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then 0 else S' + B) := by
      intro y
      split_ifs with hok
      · simp
      · rw [zero_add]
        have := ih (n + 1) ((trialIn sp n, y) :: ts) s0
          (fun e he ↦ by
            rcases List.mem_cons.1 he with rfl | he
            · exact ⟨n, by omega, rfl⟩
            · obtain ⟨j, hj, hje⟩ := hts e he
              exact ⟨j, by omega, hje⟩) (by omega) (by simp only [List.length_cons]; omega)
        simpa only [List.cons_append] using this
    calc εq (ts ++ s0.1, s0.2) (trialIn sp n) + ∑' y, Pr{let z ← uState}[z = y] *
          badB (if powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then Ks (LeanVM.Prover.nonceOf n) y
            else searchF bits sp Kn Ks (n + 1) c) ((trialIn sp n, y) :: (ts ++ s0.1), s0.2)
        ≤ ((if inDom s0 (trialIn sp n) then 1 else 0) + L * nInv) +
          (qOk bits * B + (1 - qOk bits) * (S' + B)) := by
          refine add_le_add hεq ?_
          calc _ ≤ ∑' y, Pr{let z ← uState}[z = y] *
                ((if powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then
                  badB (Ks (LeanVM.Prover.nonceOf n) y) ((trialIn sp n, y) :: (ts ++ s0.1), s0.2) else 0) +
                (if powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then 0 else S' + B)) :=
                ENNReal.tsum_le_tsum fun y ↦ by gcongr; exact hsplit y
            _ ≤ _ := by
                rw [tsum_add_le]
                refine add_le_add (hKs n (ts ++ s0.1, s0.2) (by simp only [List.length_append]; omega)) ?_
                have : ∀ y, Pr{let z ← uState}[z = y] *
                    (if powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then 0 else S' + B) =
                    Pr{let z ← uState}[z = y] *
                      (if ¬ powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then 1 else 0) * (S' + B) :=
                  fun y ↦ by split_ifs <;> simp
                simp only [this]
                rw [ENNReal.tsum_mul_right, tsum_ind, prEvent_not_ok hb hb']
      _ ≤ _ := by
          have hqB : qOk bits * B + (1 - qOk bits) * (S' + B) = (1 - qOk bits) * S' + B := by
            rw [mul_add, ← add_assoc, add_comm (qOk bits * B), add_assoc, ← add_mul,
              add_tsub_cancel_of_le hq1, one_mul]
          rw [hqB, ← add_assoc]

/-! ## After a tracked answer -/

theorem pendingLanes_length (l : List (E × ℕ)) : (pendingLanes l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : pendingLanes (a :: l) =
        [(a.1.limb 0).lane, (a.1.limb 1).lane, (a.1.limb 2).lane, a.2.toUInt64] ++ pendingLanes l := rfl
    rw [this, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    ring

theorem pendingLanes_append_getD (l : List (E × ℕ)) (x : E) (t : ℕ) :
    (pendingLanes (l ++ [(x, t)])).getD (4 * l.length) 0 = (x.limb 0).lane := by
  have h : pendingLanes (l ++ [(x, t)]) = pendingLanes l ++ [(x.limb 0).lane, (x.limb 1).lane, (x.limb 2).lane,
      t.toUInt64] := by
    simp [pendingLanes, List.flatMap_append]
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [pendingLanes_length])]
  simp [pendingLanes_length]

theorem lane_ofBits (j : ℕ) (hj : j < 2 ^ 64) : (K.ofBits j).lane.toNat = j := by
  show (BitVec.ofNat 64 j).toNat = j
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

/-- The trials' inputs are distinct: the nonce sits in lane `4 |queue|`. -/
theorem trialIn_inj (sp : Sponge) (hsp : sp.pending.length ≤ 3) {j j' : ℕ} (hj : j < 2 ^ 64) (hj' : j' < 2 ^ 64)
    (h : trialIn sp j = trialIn sp j') : j = j' := by
  have hi : 4 * sp.pending.length < 16 := by omega
  have := congrArg (fun v : KeccakState ↦ v[4 * sp.pending.length]'(by omega)) h
  simp only [trialIn, duplexInput, Vector.getElem_ofFn, hi, ite_true, pendingLanes_append_getD,
    LeanVM.Prover.nonceOf, limb_ofLimbs, Matrix.cons_val_zero] at this
  have := congrArg UInt64.toNat this
  rwa [lane_ofBits j hj, lane_ofBits j' hj'] at this

/-- A trial's input carries the sponge's capacity. -/
theorem trialIn_cap (y : KeccakState) (pend : List (E × ℕ)) (n j : ℕ) (hj : 16 ≤ j) (hj' : j < 25) :
    (trialIn ⟨y, pend⟩ n)[j] = y[j] := by
  unfold trialIn duplexInput
  rw [Vector.getElem_ofFn]
  rw [ite_eq_right (show ¬ j < 16 by omega)]
  exact lane_eq' y j hj'

theorem prEvent_trialIn (pend : List (E × ℕ)) (n : ℕ) (z : KeccakState) :
    Pr{let y ← uState}[trialIn ⟨y, pend⟩ n = z] ≤ pcap := by
  rw [← prEvent_cap z]
  refine prEvent_mono _ _ (fun y ↦ ∀ j : Fin 25, 16 ≤ j.val → y[j] = z[j]) fun y h j hj ↦ ?_
  subst h
  rw [Fin.getElem_fin, Fin.getElem_fin]
  exact (trialIn_cap y pend n j.val hj j.isLt).symm

open Classical in
/-- **The search after a tracked answer `y`**: the trials carry `y`'s capacity, so the whole search costs at most
`2^bits ((|s| + 1) 2^-576 + L 2^-1600)` in expectation over `y`, plus the continuations'. -/
theorem badB_searchF_chain {bits : ℕ} (hb : bits ≠ 0) (hb' : bits ≤ 64) (pend : List (E × ℕ))
    (hpend : pend.length ≤ 3) (x₀ : KeccakState) (s : Edges × A) (c L : ℕ) (hc : c ≤ 2 ^ 64)
    (hL : s.1.length + 1 + c ≤ L)
    (Kn : KeccakState → FProg A α) (Ks : KeccakState → E → KeccakState → FProg A α) (B : ℝ≥0∞)
    (hKn : ∀ y s', badB (Kn y) s' ≤ B)
    (hKs : ∀ y j (s' : Edges × A), s'.1.length ≤ L →
      ∑' y', Pr{let z ← uState}[z = y'] * (if powOk bits (LeanVM.Prover.nonceOf j) (challengeOf y') = true then
        badB (Ks y (LeanVM.Prover.nonceOf j) y') ((trialIn ⟨y, pend⟩ j, y') :: s'.1, s'.2) else 0) ≤
          qOk bits * B) :
    ∑' y, Pr{let z ← uState}[z = y] * badB (searchF bits ⟨y, pend⟩ (Kn y) (Ks y) 0 c) ((x₀, y) :: s.1, s.2) ≤
      2 ^ bits * ((s.1.length + 1) * pcap + L * nInv) + B := by
  set r := 1 - qOk bits
  set δ : ℝ≥0∞ := (s.1.length + 1) * pcap + L * nInv
  have hq1 : qOk bits ≤ 1 := ENNReal.inv_le_one.2 (one_le_pow₀ (by norm_num))
  have hpt : ∀ y, badB (searchF bits ⟨y, pend⟩ (Kn y) (Ks y) 0 c) ((x₀, y) :: s.1, s.2) ≤
      geomSum r (fun j ↦ (if inDom ((x₀, y) :: s.1, s.2) (trialIn ⟨y, pend⟩ j) then 1 else 0) + L * nInv) 0 c + B :=
    fun y ↦ by
      have := badB_searchF hb hb' ⟨y, pend⟩ (2 ^ 64) L
        (fun j j' hj hj' h ↦ trialIn_inj ⟨y, pend⟩ hpend hj hj' h) (Kn y) (Ks y) B (hKn y)
        (fun j s' hs' ↦ hKs y j s' hs') c 0 [] ((x₀, y) :: s.1, s.2) (by simp) (by omega)
        (by simp only [List.length_nil, List.length_cons]; omega)
      simpa using this
  have hterm : ∀ j, ∑' y, Pr{let z ← uState}[z = y] *
      ((if inDom ((x₀, y) :: s.1, s.2) (trialIn ⟨y, pend⟩ j) then 1 else 0) + L * nInv) ≤ δ := fun j ↦ by
    rw [tsum_add_const, tsum_ind]
    refine add_le_add ?_ le_rfl
    calc Pr{let y ← uState}[inDom ((x₀, y) :: s.1, s.2) (trialIn ⟨y, pend⟩ j)]
        ≤ Pr{let y ← uState}[trialIn ⟨y, pend⟩ j ∈ x₀ :: s.1.map Prod.fst] := by
          refine prEvent_mono _ _ _ fun y h ↦ ?_
          have := mem_of_inDom h
          simpa using this
      _ ≤ ((x₀ :: s.1.map Prod.fst).length : ℝ≥0∞) * pcap :=
          prEvent_mem_le _ (fun y ↦ trialIn ⟨y, pend⟩ j) pcap (prEvent_trialIn pend j) _
      _ = (s.1.length + 1) * pcap := by simp [add_comm]
  calc ∑' y, Pr{let z ← uState}[z = y] * badB (searchF bits ⟨y, pend⟩ (Kn y) (Ks y) 0 c) ((x₀, y) :: s.1, s.2)
      ≤ ∑' y, Pr{let z ← uState}[z = y] *
          (geomSum r (fun j ↦ (if inDom ((x₀, y) :: s.1, s.2) (trialIn ⟨y, pend⟩ j) then 1 else 0) + L * nInv)
            0 c + B) := ENNReal.tsum_le_tsum fun y ↦ by gcongr; exact hpt y
    _ = ∑ i ∈ Finset.range c, r ^ i * ∑' y, Pr{let z ← uState}[z = y] *
          ((if inDom ((x₀, y) :: s.1, s.2) (trialIn ⟨y, pend⟩ i) then 1 else 0) + L * nInv) + B := by
        rw [tsum_add_const]
        congr 1
        unfold geomSum
        simp_rw [Finset.mul_sum, zero_add]
        rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun y ↦ by ring
    _ ≤ ∑ i ∈ Finset.range c, r ^ i * δ + B := by
        gcongr with i hi
        exact hterm i
    _ ≤ 2 ^ bits * δ + B := by
        gcongr
        rw [← Finset.sum_mul]
        gcongr
        calc ∑ i ∈ Finset.range c, r ^ i ≤ ∑' i, r ^ i := ENNReal.sum_le_tsum _
          _ = (1 - r)⁻¹ := ENNReal.tsum_geometric r
          _ = 2 ^ bits := by rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hq1, qOk, inv_inv]

end Zk5FS.OpeningAlt
